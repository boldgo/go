// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

import (
	"runtime"

	"golang.org/x/arch/x86/x86asm"
)

// What code can write of the globals it refers to. Code writes a global by
// storing to it, or through its address. An address computed with LEA and
// only loaded from before the code goes on to anything else, such as an
// array indexed, does not escape; one kept anywhere else, passed to a
// call, or still in a register at a branch does, and then any code can
// write the global through it.

type gwrites struct {
	addrs []uint64
	ok    bool
}

// globalWrites returns the starts of the writable globals the code of the
// function name may write: those it stores to and those whose address it
// lets escape. It reports false for code it cannot read.
func (c *conv) globalWrites(name string) ([]uint64, bool) {
	if w, ok := c.gwrites[name]; ok {
		return w.addrs, w.ok
	}
	var w gwrites
	if runtime.GOARCH == "amd64" {
		fns := c.textByName(name)
		w.ok = len(fns) > 0
		seen := map[uint64]bool{}
		add := func(a uint64) {
			if !seen[a] {
				seen[a] = true
				w.addrs = append(w.addrs, a)
			}
		}
		for _, f := range fns {
			if !c.codeWrites(f, add) {
				w.ok = false
			}
		}
	}
	if !w.ok {
		w.addrs = nil
	}
	c.gwrites[name] = w
	return w.addrs, w.ok
}

// codeWrites calls add for each writable global the code of f may write.
func (c *conv) codeWrites(f *symInfo, add func(uint64)) bool {
	code := make([]byte, f.size)
	if !c.in.text(f.addr, code) {
		return false
	}
	// trk holds, for each general register, the global whose address,
	// or one inside it, the register holds.
	var trk [16]uint64
	escape := func(r int) {
		if trk[r] != 0 {
			add(trk[r])
			trk[r] = 0
		}
	}
	global := func(a uint64) uint64 {
		if sec := c.in.section(a); sec == nil || !sec.write {
			return 0
		}
		if s, _ := c.in.symAt(a); s != nil {
			return s.addr
		}
		return 0
	}
	for pc := 0; pc < len(code); {
		inst, err := x86asm.Decode(code[pc:], 64)
		if err != nil {
			return false
		}
		next := pc + inst.Len
		pc = next
		op := inst.Op
		lock := false
		for _, p := range inst.Prefix {
			if p == 0 {
				break
			}
			if p&0xFF == x86asm.PrefixLOCK {
				lock = true
			}
		}
		flow := op == x86asm.CALL || op == x86asm.JMP || op == x86asm.RET || op == x86asm.LCALL ||
			op == x86asm.LJMP || op == x86asm.LRET || op == x86asm.SYSCALL || stringOp(op)
		// lea is the global whose address a LEA computes.
		var lea uint64
		for i, a := range inst.Args {
			if a == nil {
				break
			}
			switch a := a.(type) {
			case x86asm.Rel:
				flow = true
			case x86asm.Mem:
				w := lock || memWrites(op, i)
				if a.Base == x86asm.RIP {
					g := global(f.addr + uint64(next) + uint64(a.Disp))
					switch {
					case g == 0:
					case op == x86asm.LEA:
						lea = g
					case w:
						add(g)
					}
					continue
				}
				if r, ok := gpr(a.Index); ok {
					escape(r)
				}
				if r, ok := gpr(a.Base); ok && trk[r] != 0 {
					switch {
					case op == x86asm.LEA:
						lea = trk[r]
					case w:
						add(trk[r])
					}
				}
			}
		}
		if flow {
			for r := range trk {
				escape(r)
			}
			continue
		}
		c.regUses(&inst, &trk, lea, escape)
	}
	for r := range trk {
		escape(r)
	}
	return true
}

// regUses follows the addresses of globals in the registers inst uses.
func (c *conv) regUses(inst *x86asm.Inst, trk *[16]uint64, lea uint64, escape func(int)) {
	op := inst.Op
	dst, dok := inst.Args[0].(x86asm.Reg)
	d, dgpr := gpr(dst)
	full := dok && dst >= x86asm.EAX && dst <= x86asm.R15
	for i, a := range inst.Args {
		if a == nil {
			break
		}
		reg, ok := a.(x86asm.Reg)
		if !ok {
			continue
		}
		r, ok := gpr(reg)
		if !ok || trk[r] == 0 {
			continue
		}
		switch {
		case op == x86asm.CMP || op == x86asm.TEST || op == x86asm.BT:
			// Read.
		case i == 0 && (op == x86asm.ADD || op == x86asm.SUB || op == x86asm.INC || op == x86asm.DEC) &&
			reg >= x86asm.RAX && reg <= x86asm.R15 && !srcTracked(inst, trk):
			// An address inside the same global.
		case i == 0 && full && overwrites(inst):
			trk[r] = 0
		case i == 1 && op == x86asm.MOV && dgpr && dst >= x86asm.RAX && dst <= x86asm.R15:
			trk[d] = trk[r]
			return
		default:
			escape(r)
		}
	}
	if op == x86asm.LEA && dgpr {
		trk[d] = 0
		if lea != 0 {
			if dst >= x86asm.RAX && dst <= x86asm.R15 {
				trk[d] = lea
			} else {
				escape(d)
			}
		}
	} else if dgpr && full && overwrites(inst) {
		trk[d] = 0
	}
}

// srcTracked reports whether a source register of inst holds the address
// of a global.
func srcTracked(inst *x86asm.Inst, trk *[16]uint64) bool {
	for _, a := range inst.Args[1:] {
		if reg, ok := a.(x86asm.Reg); ok {
			if r, ok := gpr(reg); ok && trk[r] != 0 {
				return true
			}
		}
	}
	return false
}

// overwrites reports whether inst sets its first argument, a register,
// from its others alone.
func overwrites(inst *x86asm.Inst) bool {
	switch inst.Op {
	case x86asm.MOV, x86asm.MOVZX, x86asm.MOVSX, x86asm.MOVSXD, x86asm.LEA, x86asm.POP, x86asm.MOVQ, x86asm.MOVD:
		return true
	case x86asm.XOR, x86asm.SUB:
		// Of a register with itself: zero.
		return inst.Args[1] == inst.Args[0]
	}
	return false
}

// memWrites reports whether inst writes the memory of its argument i.
func memWrites(op x86asm.Op, i int) bool {
	switch op {
	case x86asm.XCHG, x86asm.XADD, x86asm.CMPXCHG, x86asm.CMPXCHG8B, x86asm.CMPXCHG16B:
		return true
	case x86asm.CMP, x86asm.TEST, x86asm.BT, x86asm.PUSH, x86asm.UCOMISS, x86asm.UCOMISD, x86asm.COMISS, x86asm.COMISD,
		x86asm.PREFETCHT0, x86asm.PREFETCHT1, x86asm.PREFETCHT2, x86asm.PREFETCHNTA, x86asm.PREFETCHW, x86asm.NOP,
		x86asm.LEA, x86asm.CALL, x86asm.JMP:
		return false
	}
	// Intel order: the first argument is the one written.
	return i == 0
}

func stringOp(op x86asm.Op) bool {
	switch op {
	case x86asm.MOVSB, x86asm.MOVSW, x86asm.MOVSD, x86asm.MOVSQ,
		x86asm.STOSB, x86asm.STOSW, x86asm.STOSD, x86asm.STOSQ,
		x86asm.LODSB, x86asm.LODSW, x86asm.LODSD, x86asm.LODSQ,
		x86asm.CMPSB, x86asm.CMPSW, x86asm.CMPSD, x86asm.CMPSQ,
		x86asm.SCASB, x86asm.SCASW, x86asm.SCASD, x86asm.SCASQ:
		return true
	}
	return false
}

// gpr returns the number of the general register r is a part of.
func gpr(r x86asm.Reg) (int, bool) {
	switch {
	case r >= x86asm.AL && r <= x86asm.BL:
		return int(r - x86asm.AL), true
	case r >= x86asm.AH && r <= x86asm.BH:
		return int(r - x86asm.AH), true
	case r >= x86asm.SPB && r <= x86asm.R15B:
		return int(r-x86asm.SPB) + 4, true
	case r >= x86asm.AX && r <= x86asm.R15W:
		return int(r - x86asm.AX), true
	case r >= x86asm.EAX && r <= x86asm.R15L:
		return int(r - x86asm.EAX), true
	case r >= x86asm.RAX && r <= x86asm.R15:
		return int(r - x86asm.RAX), true
	}
	return 0, false
}

// textByName returns the functions of a name; a content-addressed one may
// have several copies.
func (c *conv) textByName(name string) []*symInfo {
	if c.texts == nil {
		c.texts = map[string][]*symInfo{}
		for i := range c.in.syms {
			s := &c.in.syms[i]
			if sec := c.in.section(s.addr); sec != nil && sec.exec && s.size > 0 {
				c.texts[s.name] = append(c.texts[s.name], s)
			}
		}
	}
	return c.texts[name]
}
