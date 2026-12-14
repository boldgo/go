// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package wasm

import (
	"cmd/internal/obj"
	"cmd/internal/sys"
	"internal/abi"
	"internal/buildcfg"
	"math/bits"
)

// SPCallConv reports whether Go functions on arch take, as their Wasm
// parameter ENTRY, the return address of the call for them to push, and
// return SP, or zero to unwind (see preprocessSP and cmd/compile/internal/wasm).
// Otherwise, on wasm32 and under GOWASM=stackswitch, a caller pushes the
// return address, and a function takes PC_B and returns whether to unwind.
func SPCallConv(arch *sys.Arch) bool {
	return arch.Family == sys.Wasm && arch.PtrSize == 8 && !buildcfg.GOWASM.StackSwitch
}

var wasmPushRetAddr *obj.LSym

const (
	// ReturnAddress marks the I64Const of a return address that a call
	// passes for the callee to push: see preprocessSP.
	ReturnAddress = 1 << 1
	// LocalSP marks a Set of SP that sets only the local copy of SP, as
	// wasm_push_retaddr has set SP.
	LocalSP = 1 << 2
	// SlotBase marks a Get of SP that is the address of a store naming a
	// parameter or local, which adds the offset of that to SP.
	SlotBase = 1 << 3
	// BlockStart marks a resume point that only starts a basic block,
	// which only jumps to the block need: see preprocessSP.
	BlockStart = 1 << 4
	// NoReturn marks a call to a function that never returns, but may
	// unwind the WebAssembly stack. The call needs no resume point.
	NoReturn = 1 << 5
	// LoopBlock marks the Loop that preprocessSP puts around a loop that
	// no call resumes in, the Blocks in it, and its End.
	LoopBlock = 1 << 6
)

func preprocessSP(ctxt *obj.Link, s *obj.LSym, newprog obj.ProgAlloc) {
	appendp := func(p *obj.Prog, as obj.As, args ...obj.Addr) *obj.Prog {
		if p.As != obj.ANOP {
			p2 := obj.Appendp(p, newprog)
			p2.Pc = p.Pc
			p = p2
		}
		p.As = as
		switch len(args) {
		case 0:
			p.From = obj.Addr{}
			p.To = obj.Addr{}
		case 1:
			if unaryDst[as] {
				p.From = obj.Addr{}
				p.To = args[0]
			} else {
				p.From = args[0]
				p.To = obj.Addr{}
			}
		case 2:
			p.From = args[0]
			p.To = args[1]
		default:
			panic("bad args")
		}
		return p
	}

	// popRetAddr appends the parameter that enters a function with the
	// return address at off(SP): it pops the return address with what is
	// below it and passes it, for the function to push again.
	popRetAddr := func(p *obj.Prog, off int64) *obj.Prog {
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AI64Load, constAddr(off))
		p = appendp(p, AI64Const, constAddr(1))
		p = appendp(p, AI64Rotl)
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AI32Const, constAddr(off+8))
		p = appendp(p, AI32Add)
		return appendp(p, ASet, regAddr(REG_SP))
	}

	framesize := s.Func().Text.To.Offset
	if framesize < 0 {
		panic("bad framesize")
	}
	s.Func().Args = s.Func().Text.To.Val.(int32)
	s.Func().Locals = int32(framesize)

	// The parameters are above the frame and the return address, if the
	// function keeps one on the Go stack.
	retAddrSize := int64(8)
	noRetAddr := keepsNoRetAddr(s, framesize)
	if noRetAddr {
		retAddrSize = 0
	}

	// If the function exists just to call out to a wasmimport, then
	// generate the code to translate from our internal Go-stack
	// based call convention to the native webassembly call convention.
	if s.Func().WasmImport != nil {
		genWasmImportWrapper(ctxt, s, appendp)

		// It should be 0 already, but we'll set it to 0 anyway just to be sure
		// that the code below which adds frame expansion code to the function body
		// isn't run. We don't want the frame expansion code because our function
		// body is just the code to translate and call the imported function.
		framesize = 0
	} else if s.Func().WasmExport != nil {
		genWasmExportWrapperSP(s, appendp)
	}

	if framesize > 0 && s.Func().WasmExport == nil { // genWasmExportWrapper has its own prologue generation
		p := s.Func().Text
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AI32Const, constAddr(framesize))
		p = appendp(p, AI32Sub)
		p = appendp(p, ASet, regAddr(REG_SP))
		p.Spadj = int32(framesize)
	}

	// If the framesize is 0, then imply nosplit because it's a specially
	// generated function.
	needMoreStack := framesize > 0 && !s.Func().Text.From.Sym.NoSplit()

	// If the maymorestack debug option is enabled, insert the
	// call to maymorestack *before* processing resume points so
	// we can construct a resume point after maymorestack for
	// morestack to resume at.
	var pMorestack = s.Func().Text
	if needMoreStack && ctxt.Flag_maymorestack != "" {
		p := pMorestack

		// Save REGCTXT on the stack.
		const tempFrame = 8
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AI32Const, constAddr(tempFrame))
		p = appendp(p, AI32Sub)
		p = appendp(p, ASet, regAddr(REG_SP))
		p.Spadj = tempFrame
		ctxtp := obj.Addr{
			Type:   obj.TYPE_MEM,
			Reg:    REG_SP,
			Offset: 0,
		}
		p = appendp(p, AMOVD, regAddr(REGCTXT), ctxtp)

		// maymorestack must not itself preempt because we
		// don't have full stack information, so this can be
		// ACALLNORESUME.
		p = appendp(p, ACALLNORESUME, constAddr(0))
		// See ../x86/obj6.go
		sym := ctxt.LookupABI(ctxt.Flag_maymorestack, s.ABI())
		p.To = obj.Addr{Type: obj.TYPE_MEM, Name: obj.NAME_EXTERN, Sym: sym}

		// Restore REGCTXT.
		p = appendp(p, AMOVD, ctxtp, regAddr(REGCTXT))
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AI32Const, constAddr(tempFrame))
		p = appendp(p, AI32Add)
		p = appendp(p, ASet, regAddr(REG_SP))
		p.Spadj = -tempFrame

		// Add an explicit ARESUMEPOINT after maymorestack for
		// morestack to resume at.
		pMorestack = appendp(p, ARESUMEPOINT)
	}

	// A resume point that only starts a basic block is needed only by the
	// jumps to the block. A jump back enters the block through the
	// BrTable, so the resume point gets a PC and a table entry as others
	// do. A jump forward branches out of the Block that the resume point
	// ends, so if jumps only forward reach it, the resume point is just an
	// End. If none reach it, it goes.
	//
	// A loop that no call resumes in needs no table entry: a Loop around
	// it takes the jumps back to its header, and Blocks in the Loop take
	// the jumps forward to its other blocks, which only the loop jumps to.
	const jumpedForward, jumpedBack, resumed = 1, 2, 4
	jumped := make(map[*obj.Prog]uint8)
	index := make(map[*obj.Prog]int)
	startOf := make(map[*obj.Prog]*obj.Prog) // the resume point that starts the block of a jump target
	loops := make(map[*obj.Prog]*obj.Prog)   // the Loop after the resume point of a loop header
	inLoop := make(map[*obj.Prog]bool)       // resume points in Loops
	blockOf := make(map[*obj.Prog]*obj.Prog) // the Block that a resume point ends
	targets := make(map[*obj.Prog]bool)
	{
		var progs []*obj.Prog
		var depths []int // number of explicit blocks around each instruction
		jumps := make(map[*obj.Prog][]int)
		depth := 0
		for p := s.Func().Text; p != nil; p = p.Link {
			index[p] = len(progs)
			progs = append(progs, p)
			depths = append(depths, depth)
			switch p.As {
			case ABlock, ALoop, AIf, ATryTable:
				depth++
			case AEnd:
				depth--
			}
			if p.As == obj.AJMP && p.To.Type == obj.TYPE_BRANCH {
				t := p.To.Val.(*obj.Prog)
				jumps[t] = append(jumps[t], index[p])
				targets[t] = true
			}
		}
		sources := make(map[*obj.Prog][]int) // jumps to the block of a resume point
		var start *obj.Prog
		for i, p := range progs {
			if p.As == ARESUMEPOINT {
				start = p
			}
			if p.As == obj.ACALL && p.To.Sym == deferreturn && start != nil {
				// A recovered panic resumes at the call to deferreturn,
				// which may follow the resume point that ends the last block.
				jumped[start] |= resumed
			}
			if start != nil && len(jumps[p]) > 0 {
				startOf[p] = start
				sources[start] = append(sources[start], jumps[p]...)
				for _, j := range jumps[p] {
					if j >= i {
						jumped[start] |= jumpedBack
					} else {
						jumped[start] |= jumpedForward
					}
				}
			}
		}

		// A loop runs from its header up to the first instruction outside
		// explicit blocks after the last jump back to the header.
		type loop struct{ start, end int }
		cands := make(map[*obj.Prog]loop)
		for _, r := range progs {
			if r.As != ARESUMEPOINT || r.Mark&BlockStart == 0 || jumped[r]&jumpedBack == 0 || jumped[r]&resumed != 0 {
				continue
			}
			last := 0
			for _, j := range sources[r] {
				last = max(last, j)
			}
			end := last + 1
			for end < len(progs) && depths[end] != 0 {
				end++
			}
			cands[r] = loop{index[r], end}
		}
		within := func(l loop) bool {
			for _, p := range progs[l.start+1 : l.end] {
				switch {
				case p.As == obj.ACALL && p.Mark&NoReturn == 0,
					p.As == ARESUMEPOINT && (p.Mark&BlockStart == 0 || jumped[p]&resumed != 0):
					return false
				case p.As == ARESUMEPOINT:
					for _, j := range sources[p] {
						if j < l.start || j >= l.end {
							return false
						}
					}
					if jumped[p]&jumpedBack != 0 {
						if inner, ok := cands[p]; !ok || inner.end > l.end {
							return false
						}
					}
				}
			}
			return true
		}
		for changed := true; changed; {
			changed = false
			for _, r := range progs {
				if l, ok := cands[r]; ok && !within(l) {
					delete(cands, r)
					changed = true
				}
			}
		}

		var headers []*obj.Prog
		for _, r := range progs {
			if _, ok := cands[r]; ok {
				headers = append(headers, r)
				jumped[r] &^= jumpedBack
				lp := obj.Appendp(r, newprog)
				lp.As = ALoop
				lp.Mark = LoopBlock
				loops[r] = lp
			}
		}
		for _, p := range progs {
			if p.As != ARESUMEPOINT {
				continue
			}
			var in *obj.Prog // the innermost loop around p
			for _, r := range headers {
				if l := cands[r]; l.start < index[p] && index[p] < l.end && (in == nil || l.start > cands[in].start) {
					in = r
				}
			}
			if in == nil {
				continue
			}
			inLoop[p] = true
			if jumped[p] != 0 {
				// Inserted in order after the Loop, the Blocks of the
				// later resume points are around those of the earlier.
				b := obj.Appendp(loops[in], newprog)
				b.As = ABlock
				b.Mark = LoopBlock
				blockOf[p] = b
			}
		}
		for _, r := range headers {
			// Inserted in order after the same instruction, the End of an
			// inner loop comes before that of the loop around it.
			e := obj.Appendp(progs[cands[r].end-1], newprog)
			e.As = AEnd
			e.Mark = LoopBlock
		}
	}

	// Introduce resume points for CALL instructions
	// and collect other explicit resume points.
	numResumePoints := 0
	numEntries := 0                          // resume points that the BrTable enters
	var blocks []*obj.Prog                   // the Blocks of the resume points outside Loops
	segments := []int64{0}                   // the PCs that the BrTable enters
	var last *obj.Prog                       // the resume point before p
	segment := make(map[*obj.Prog]*obj.Prog) // last for jumps and their targets
	var opens []*obj.Prog                    // explicit Block, Loop, If, or TryTable; innermost last
	pc := int64(0)                           // pc is only incremented when necessary, this avoids bloat of the BrTable instruction
	var tableIdxs []uint64
	tablePC := int64(0)
	var prev *obj.Prog
	for p := s.Func().Text; p != nil; prev, p = p, p.Link {
		switch p.As {
		case ABlock, ALoop, AIf, ATryTable:
			if p.Mark&LoopBlock == 0 {
				opens = append(opens, p)
			}

		case AEnd:
			if p.Mark&LoopBlock != 0 {
				break
			}
			if len(opens) == 0 {
				ctxt.Diag("%v: End without block", p)
				continue
			}
			opens = opens[:len(opens)-1]

		case ARESUMEPOINT:
			if len(opens) != 0 {
				ctxt.Diag("%v: RESUMEPOINT can only be used on toplevel", p)
				// Drop it: assemble runs despite errors (see obj.Flushplist)
				// and cannot encode RESUMEPOINT.
				p.As = obj.ANOP
				continue
			}
			if p.Mark&NoReturn != 0 {
				// The return address of the call before.
				p.As = obj.ANOP
				pc++
				break
			}
			if p.Mark&BlockStart != 0 && jumped[p] == 0 {
				prev.Link = p.Link
				p = prev
				continue
			}
			p.As = AEnd
			last = p
			if inLoop[p] {
				break // the End of its Block in the Loop
			}
			b := newprog()
			b.As = ABlock
			b.Pos = s.Func().Text.Pos
			blockOf[p] = b
			blocks = append(blocks, b)
			for tablePC <= pc {
				tableIdxs = append(tableIdxs, uint64(numResumePoints))
				tablePC++
			}
			numResumePoints++
			if p.Mark&BlockStart == 0 || jumped[p]&(jumpedBack|resumed) != 0 {
				numEntries++
				pc++
				segments = append(segments, pc)
			}

		case obj.ACALL:
			if len(opens) != 0 {
				ctxt.Diag("%v: CALL can only be used on toplevel, try CALLNORESUME instead", p)
				// Drop it: lowering a CALL needs the resume point after it.
				p.As = obj.ANOP
				continue
			}
			appendp(p, ARESUMEPOINT).Mark = p.Mark & NoReturn
		}

		if pc == 0 && ctxt.PosTable.Pos(p.Pos).Base().InliningIndex() >= 0 {
			// The entry PC is the function's own, not that of a function
			// inlined into it, which its code there would make it be if
			// last (go.dev/issue/58300).
			pc++
		}
		p.Pc = pc
		if targets[p] || p.As == obj.AJMP && p.To.Type == obj.TYPE_BRANCH {
			segment[p] = last
		}

		// Increase pc whenever some pc-value table needs a new entry at a PC
		// that the runtime can see: that of a call, which is the last
		// instruction at its PC, and so gives it its line and inlining,
		// and of a Nop, an inline mark's, say. Don't increase it more
		// often to keep the pc-value tables small: nothing runs at a PC
		// but a resume point.
		if p.As == ACALLNORESUME || p.As == obj.ANOP && p.Mark&NoReturn == 0 || p.As == ANop || p.Spadj != 0 {
			pc++
			if p.To.Sym == sigpanic {
				// The panic stack trace expects the PC at the call of sigpanic,
				// not the next one. However, runtime.Caller subtracts 1 from the
				// PC. To make both PC and PC-1 work (have the same line number),
				// we advance the PC by 2 at sigpanic.
				pc++
			}
		}
	}
	if len(opens) != 0 {
		ctxt.Diag("%v: unclosed %v", opens[len(opens)-1], opens[len(opens)-1].As)
	}
	tableIdxs = append(tableIdxs, uint64(numResumePoints))
	s.Size = pc + 1
	if pc >= 1<<16 {
		ctxt.Diag("function too big: %s exceeds 65536 blocks", s)
	}

	// The PCs of a segment, from a PC that the BrTable enters to the
	// next, all go to the same resume point. Number them as the segment,
	// shifted left, plus the PC in the segment, and pass the BrTable the
	// segment, so that it needs an entry per segment instead of per PC.
	// The runtime computes PCs in assembly functions, which keep theirs.
	goABI := !notUsePC_B[s.Name] && !BoundsPanics[s.Name] && s.Func().WasmExport == nil && !noRetAddr
	segShift := 0
	if goABI && numEntries > 0 && !ctxt.IsAsm {
		var longest int64
		for i, start := range segments {
			end := pc + 1
			if i+1 < len(segments) {
				end = segments[i+1]
			}
			longest = max(longest, end-start)
		}
		segShift = bits.Len64(uint64(longest - 1))
		if segShift > 0 && len(segments)<<segShift <= 1<<16 {
			seg := 0
			for p := s.Func().Text; p != nil; p = p.Link {
				for seg+1 < len(segments) && p.Pc >= segments[seg+1] {
					seg++
				}
				p.Pc = int64(seg)<<segShift | (p.Pc - segments[seg])
			}
			idxs := make([]uint64, len(segments))
			for i, start := range segments {
				idxs[i] = tableIdxs[start]
			}
			tableIdxs = idxs
			s.Size = int64(len(segments)) << segShift
		} else {
			segShift = 0
		}
	}

	if needMoreStack {
		p := pMorestack

		if framesize <= abi.StackSmall {
			// small stack: SP <= stackguard
			// Get SP
			// Get g
			// I32WrapI64
			// I32Load $stackguard0
			// I32GtU

			p = appendp(p, AGet, regAddr(REG_SP))
			p = appendp(p, AGet, regAddr(REGG))
			p = appendp(p, AI32WrapI64)
			p = appendp(p, AI32Load, constAddr(2*int64(ctxt.Arch.PtrSize))) // G.stackguard0
			p = appendp(p, AI32LeU)
		} else {
			// large stack: SP-framesize <= stackguard-StackSmall
			//              SP <= stackguard+(framesize-StackSmall)
			// Get SP
			// Get g
			// I32WrapI64
			// I32Load $stackguard0
			// I32Const $(framesize-StackSmall)
			// I32Add
			// I32GtU

			p = appendp(p, AGet, regAddr(REG_SP))
			p = appendp(p, AGet, regAddr(REGG))
			p = appendp(p, AI32WrapI64)
			p = appendp(p, AI32Load, constAddr(2*int64(ctxt.Arch.PtrSize))) // G.stackguard0
			p = appendp(p, AI32Const, constAddr(framesize-abi.StackSmall))
			p = appendp(p, AI32Add)
			p = appendp(p, AI32LeU)
		}
		// TODO(neelance): handle wraparound case

		p = appendp(p, AIf)
		// This CALL does *not* have a resume point after it
		// (we already inserted all of the resume points). As
		// a result, morestack will resume at the *previous*
		// resume point (typically, the beginning of the
		// function) and perform the morestack check again.
		// This is why we don't need an explicit loop like
		// other architectures.
		p = appendp(p, obj.ACALL, constAddr(0))
		if s.Func().Text.From.Sym.NeedCtxt() {
			p.To = obj.Addr{Type: obj.TYPE_MEM, Name: obj.NAME_EXTERN, Sym: morestack}
		} else {
			p.To = obj.Addr{Type: obj.TYPE_MEM, Name: obj.NAME_EXTERN, Sym: morestackNoCtxt}
		}
		p.Mark = NoReturn // morestack unwinds the WebAssembly stack
		p = appendp(p, AEnd)
	}

	// record the branches targeting the entry loop and the unwind exit,
	// their targets will be filled in later
	var entryPointLoopBranches []*obj.Prog
	var unwindExitBranches []*obj.Prog
	for p := s.Func().Text; p != nil; p = p.Link {
		switch p.As {
		case obj.AJMP:
			jmp := *p
			p.As = obj.ANOP

			if jmp.To.Type == obj.TYPE_BRANCH {
				// jump to basic block
				target := jmp.To.Val.(*obj.Prog)
				r := startOf[target]
				if lp := loops[r]; lp != nil && index[p] >= index[r] {
					// A jump back in a Loop.
					p = appendp(p, ABr, obj.Addr{Type: obj.TYPE_BRANCH, Val: lp})
					break
				}
				if t := segment[target]; t != nil && t != segment[p] && index[target] > index[p] {
					// A jump forward branches out of the Block that the
					// resume point before the target ends.
					p = appendp(p, ABr, obj.Addr{Type: obj.TYPE_BRANCH, Val: blockOf[t]})
					break
				}
				p = appendp(p, AI32Const, constAddr(target.Pc>>segShift))
				p = appendp(p, ASet, regAddr(REG_PC_B)) // write next basic block to PC_B
				p = appendp(p, ABr)                     // jump to beginning of entryPointLoop
				entryPointLoopBranches = append(entryPointLoopBranches, p)
				break
			}

			// low-level WebAssembly call to function
			switch jmp.To.Type {
			case obj.TYPE_MEM:
				if !notUsePC_B[jmp.To.Sym.Name] {
					p = popRetAddr(p, 0)
				}
				p = appendp(p, ACall, jmp.To)

			case obj.TYPE_NONE:
				// (target PC is on stack)
				// Pass the return address before the target PC_F,
				// so temporarily pop the target PC, using our REG_ENTRY
				// as a scratch register, and push it back afterwards.
				p = appendp(p, ASet, regAddr(REG_ENTRY))
				p = popRetAddr(p, 0)
				p = appendp(p, AGet, regAddr(REG_ENTRY))

				p = appendp(p, AI64Const, constAddr(16)) // only needs PC_F bits (16-47), PC_B bits (0-15) are zero
				p = appendp(p, AI64ShrU)
				p = appendp(p, AI32WrapI64)

				p = appendp(p, ACallIndirect)

			default:
				panic("bad target for JMP")
			}

			p = appendp(p, AReturn)

		case obj.ACALL, ACALLNORESUME:
			call := *p
			p.As = obj.ANOP

			pcAfterCall := call.Link.Pc
			if call.To.Sym == sigpanic {
				pcAfterCall-- // sigpanic expects to be called without advancing the pc
			}

			retAddr := obj.Addr{
				Type:   obj.TYPE_ADDR,
				Name:   obj.NAME_EXTERN,
				Sym:    s,           // PC_F
				Offset: pcAfterCall, // PC_B
			}

			// low-level WebAssembly call to function
			switch call.To.Type {
			case obj.TYPE_MEM:
				if notUsePC_B[call.To.Sym.Name] {
					// SP -= 8
					p = appendp(p, AGet, regAddr(REG_SP))
					p = appendp(p, AI32Const, constAddr(8))
					p = appendp(p, AI32Sub)
					p = appendp(p, ASet, regAddr(REG_SP))

					// write return address to Go stack
					p = appendp(p, AGet, regAddr(REG_SP))
					p = appendp(p, AI64Const, retAddr)
					p = appendp(p, AI64Store, constAddr(0))
				} else {
					// The callee pushes the return address.
					p = appendp(p, AI64Const, retAddr)
					p.Mark = ReturnAddress
				}
				p = appendp(p, ACall, call.To)

			case obj.TYPE_NONE:
				// (target PC is on stack)
				// Pass the return address before the target PC_F,
				// so temporarily pop the target PC, using our REG_ENTRY
				// as a scratch register, and push it back afterwards.
				p = appendp(p, ASet, regAddr(REG_ENTRY))
				p = appendp(p, AI64Const, retAddr)
				p.Mark = ReturnAddress
				p = appendp(p, AGet, regAddr(REG_ENTRY))

				p = appendp(p, AI64Const, constAddr(16)) // only needs PC_F bits (16-47), PC_B bits (0-15) are zero
				p = appendp(p, AI64ShrU)
				p = appendp(p, AI32WrapI64)

				p = appendp(p, ACallIndirect)

			default:
				panic("bad target for CALL")
			}

			// The return value of the call is on the top of the stack: SP,
			// or zero to unwind the WebAssembly stack.
			if call.Mark&NoReturn != 0 || call.To.Sym == sigpanic {
				// The call can only unwind the WebAssembly stack: return 0 as it does.
				p = appendp(p, AReturn)
				break
			}
			p = appendp(p, ATee, regAddr(REG_SP))
			p = appendp(p, AI32Eqz)
			if call.As == ACALLNORESUME {
				// trying to unwind WebAssembly stack but call has no resume point, terminate with error
				p = appendp(p, AIf)
				p = appendp(p, obj.AUNDEF)
				p = appendp(p, AEnd)
			} else {
				// unwinding WebAssembly stack to switch goroutine, return 0
				p = appendp(p, ABrIf)
				unwindExitBranches = append(unwindExitBranches, p)
			}

		case obj.ARET, ARETUNWIND:
			ret := *p
			p.As = obj.ANOP

			if ret.To.Type == obj.TYPE_MEM {
				// Pop the frame and pass the return address.
				p = popRetAddr(p, framesize)

				// low-level WebAssembly call to function
				p = appendp(p, ACall, ret.To)
				p = appendp(p, AReturn)
				break
			}

			if pop := framesize + retAddrSize; pop > 0 {
				// SP += framesize, and the return address
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AI32Const, constAddr(pop))
				p = appendp(p, AI32Add)
				p = appendp(p, ASet, regAddr(REG_SP))
				// TODO(neelance): This should theoretically set Spadj, but it only works without.
				// p.Spadj = int32(-framesize)
			}

			if ret.As == ARETUNWIND {
				// function needs to unwind the WebAssembly stack, return 0
				p = appendp(p, AI32Const, constAddr(0))
				p = appendp(p, AReturn)
				break
			}

			// not unwinding the WebAssembly stack, return SP
			p = appendp(p, AGet, regAddr(REG_SP))
			p = appendp(p, AReturn)
		}
	}

	for p := s.Func().Text; p != nil; p = p.Link {
		switch p.From.Name {
		case obj.NAME_AUTO:
			p.From.Offset += framesize
		case obj.NAME_PARAM:
			p.From.Reg = REG_SP
			p.From.Offset += framesize + retAddrSize
		}

		switch p.To.Name {
		case obj.NAME_AUTO:
			p.To.Offset += framesize
		case obj.NAME_PARAM:
			p.To.Reg = REG_SP
			p.To.Offset += framesize + retAddrSize
		}

		switch p.As {
		case AGet:
			if p.From.Type == obj.TYPE_ADDR {
				get := *p
				p.As = obj.ANOP

				switch get.From.Name {
				case obj.NAME_EXTERN:
					p = appendp(p, AI64Const, get.From)
				case obj.NAME_AUTO, obj.NAME_PARAM:
					p = appendp(p, AGet, regAddr(get.From.Reg))
					if get.From.Reg == REG_SP {
						p = appendp(p, AI64ExtendI32U)
					}
					if get.From.Offset != 0 {
						p = appendp(p, AI64Const, constAddr(get.From.Offset))
						p = appendp(p, AI64Add)
					}
				default:
					panic("bad Get: invalid name")
				}
			}

		case AI32Load, AI64Load, AF32Load, AF64Load, AI32Load8S, AI32Load8U, AI32Load16S, AI32Load16U,
			AI64Load8S, AI64Load8U, AI64Load16S, AI64Load16U, AI64Load32S, AI64Load32U, AV128Load:
			if p.From.Type == obj.TYPE_MEM {
				as := p.As
				from := p.From

				p.As = AGet
				p.From = regAddr(from.Reg)

				if from.Reg != REG_SP {
					p = appendp(p, AI32WrapI64)
				}

				p = appendp(p, as, constAddr(from.Offset))
			}

		case AMOVB, AMOVH, AMOVW, AMOVD:
			mov := *p
			p.As = obj.ANOP

			var loadAs obj.As
			var storeAs obj.As
			switch mov.As {
			case AMOVB:
				loadAs = AI64Load8U
				storeAs = AI64Store8
			case AMOVH:
				loadAs = AI64Load16U
				storeAs = AI64Store16
			case AMOVW:
				loadAs = AI64Load32U
				storeAs = AI64Store32
			case AMOVD:
				loadAs = AI64Load
				storeAs = AI64Store
			}

			appendValue := func() {
				switch mov.From.Type {
				case obj.TYPE_CONST:
					p = appendp(p, AI64Const, constAddr(mov.From.Offset))

				case obj.TYPE_ADDR:
					switch mov.From.Name {
					case obj.NAME_NONE, obj.NAME_PARAM, obj.NAME_AUTO:
						p = appendp(p, AGet, regAddr(mov.From.Reg))
						if mov.From.Reg == REG_SP {
							p = appendp(p, AI64ExtendI32U)
						}
						p = appendp(p, AI64Const, constAddr(mov.From.Offset))
						p = appendp(p, AI64Add)
					case obj.NAME_EXTERN:
						p = appendp(p, AI64Const, mov.From)
					default:
						panic("bad name for MOV")
					}

				case obj.TYPE_REG:
					p = appendp(p, AGet, mov.From)
					if mov.From.Reg == REG_SP {
						p = appendp(p, AI64ExtendI32U)
					}

				case obj.TYPE_MEM:
					p = appendp(p, AGet, regAddr(mov.From.Reg))
					if mov.From.Reg != REG_SP {
						p = appendp(p, AI32WrapI64)
					}
					p = appendp(p, loadAs, constAddr(mov.From.Offset))

				default:
					panic("bad MOV type")
				}
			}

			switch mov.To.Type {
			case obj.TYPE_REG:
				appendValue()
				if mov.To.Reg == REG_SP {
					p = appendp(p, AI32WrapI64)
				}
				p = appendp(p, ASet, mov.To)

			case obj.TYPE_MEM:
				switch mov.To.Name {
				case obj.NAME_NONE, obj.NAME_PARAM:
					p = appendp(p, AGet, regAddr(mov.To.Reg))
					if mov.To.Reg != REG_SP {
						p = appendp(p, AI32WrapI64)
					}
				case obj.NAME_EXTERN:
					p = appendp(p, AI32Const, obj.Addr{Type: obj.TYPE_ADDR, Name: obj.NAME_EXTERN, Sym: mov.To.Sym})
				default:
					panic("bad MOV name")
				}
				appendValue()
				p = appendp(p, storeAs, constAddr(mov.To.Offset))

			default:
				panic("bad MOV type")
			}
		}
	}

	{
		p := s.Func().Text
		// An odd ENTRY parameter is the return address of a call,
		// rotated left by one bit, and the function's entry: push the
		// return address, as the call has not. An even one is a resume
		// point other than the entry shifted left by one bit, with the
		// return address on the stack already. What enters a function
		// with its return address on the stack already, as a tail call
		// does, pops it and passes it instead (see popRetAddr). Only the
		// runtime's entry code passes zero, the entry of a function with
		// resume points, to have the word at 0(SP) taken as the return
		// address where it need not be one.
		push := func(p *obj.Prog) *obj.Prog {
			p = appendp(p, AGet, regAddr(REG_ENTRY))
			p = appendp(p, ACall, obj.Addr{Type: obj.TYPE_MEM, Name: obj.NAME_EXTERN, Sym: wasmPushRetAddr})
			p = appendp(p, ASet, regAddr(REG_SP))
			p.Mark = LocalSP
			return p
		}
		if goABI {
			if numEntries == 0 && needMoreStack {
				// morestack enters the function again with a zero
				// ENTRY, the return address on the stack already.
				p = appendp(p, AGet, regAddr(REG_ENTRY))
				p = appendp(p, AI64Eqz)
				p = appendp(p, AI32Eqz)
				p = appendp(p, AIf)
				p = push(p)
				p = appendp(p, AEnd)
			} else if numEntries == 0 {
				p = push(p)
			} else {
				// Rotated right by one bit, the parameter is the resume
				// point, or, if odd, beyond the table below, even when
				// shifted to its segment.
				p = appendp(p, AGet, regAddr(REG_ENTRY))
				p = appendp(p, AI32WrapI64)
				p = appendp(p, AI32Const, constAddr(1))
				p = appendp(p, AI32Rotr)
				if segShift > 0 {
					p = appendp(p, AI32Const, constAddr(int64(segShift)))
					p = appendp(p, AI32ShrU)
				}
				p = appendp(p, ASet, regAddr(REG_PC_B))
			}
		}
		if len(unwindExitBranches) > 0 {
			p = appendp(p, ABlock) // unwindExit, used to return 0 when unwinding the stack
			for _, b := range unwindExitBranches {
				b.To = obj.Addr{Type: obj.TYPE_BRANCH, Val: p}
			}
		}
		if len(entryPointLoopBranches) > 0 {
			p = appendp(p, ALoop) // entryPointLoop, used to jump between basic blocks
			for _, b := range entryPointLoopBranches {
				b.To = obj.Addr{Type: obj.TYPE_BRANCH, Val: p}
			}
		}
		// Add Block instructions for resume points and BrTable to jump to selected resume point.
		for i := len(blocks) - 1; i >= 0; i-- {
			b := blocks[i]
			b.Link = p.Link
			p.Link = b
			p = b
		}
		if numEntries > 0 {
			p = appendp(p, ABlock)
			if goABI {
				// The default target, past the table, pushes the
				// return address and falls into the entry.
				idxs := make([]uint64, len(tableIdxs)+1)
				for i, idx := range tableIdxs {
					idxs[i] = idx + 1
				}
				p = appendp(p, ABlock)
				p = appendp(p, AGet, regAddr(REG_PC_B)) // read next basic block from PC_B
				p = appendp(p, ABrTable, obj.Addr{Val: idxs})
				p = appendp(p, AEnd)
				p = push(p)
			} else {
				p = appendp(p, AGet, regAddr(REG_PC_B)) // read next basic block from PC_B
				p = appendp(p, ABrTable, obj.Addr{Val: tableIdxs})
			}
			p = appendp(p, AEnd) // end of Block
		}
		for p.Link != nil {
			p = p.Link // function instructions
		}
		if len(entryPointLoopBranches) > 0 {
			p = appendp(p, AEnd) // end of entryPointLoop
		}
		p = appendp(p, obj.AUNDEF)
		if len(unwindExitBranches) > 0 {
			p = appendp(p, AEnd) // end of unwindExit
			p = appendp(p, AI32Const, constAddr(0))
		}
	}

	if noRetAddr {
		// The caller's SP, the SP delta plus the return address size
		// above SP, is SP itself.
		s.Func().Text.Spadj = -8
		// The linker shortens the calls to s: see R_CALL in assemble.
		s.Set(obj.AttrLeaf, true)
	}

	// An If around a Br to an enclosing block is a BrIf.
	for p := s.Func().Text; p != nil; p = p.Link {
		if p.As != AIf || p.From.Offset != 0 {
			continue
		}
		br := p.Link
		if br == nil || br.As != ABr || br.Link == nil || br.Link.As != AEnd {
			continue
		}
		switch {
		case br.To.Type == obj.TYPE_CONST && br.To.Offset >= 1:
			p.To = constAddr(br.To.Offset - 1)
		case br.To.Type == obj.TYPE_BRANCH:
			p.To = br.To
		default:
			continue
		}
		p.As = ABrIf
		p.Link = br.Link.Link
	}

	// An integer comparison followed by an I32Eqz is the opposite comparison,
	// and an I64 load or an I64Const followed by an I32WrapI64 is an I32 load
	// or an I32Const.
	for p := s.Func().Text; p != nil; p = p.Link {
		q := p.Link
		if q == nil {
			break
		}
		if as, ok := oppositeCmp[p.As]; ok && q.As == AI32Eqz {
			p.As = as
			p.Link = q.Link
		}
		if as, ok := narrowLoad[p.As]; ok && q.As == AI32WrapI64 {
			p.As = as
			p.Link = q.Link
		}
		if p.As == AI64Const && q.As == AI32WrapI64 && p.Mark&ReturnAddress == 0 {
			p.As = AI32Const
			if p.From.Name != obj.NAME_EXTERN {
				p.From.Offset = int64(int32(p.From.Offset))
			}
			p.Link = q.Link
		}
	}

	currentDepth := 0
	blockDepths := make(map[*obj.Prog]int)
	for p := s.Func().Text; p != nil; p = p.Link {
		switch p.As {
		case ABlock, ALoop, AIf, ATryTable:
			currentDepth++
			blockDepths[p] = currentDepth
		case AEnd:
			currentDepth--
		}

		switch p.As {
		case ABr, ABrIf:
			if p.To.Type == obj.TYPE_BRANCH {
				blockDepth, ok := blockDepths[p.To.Val.(*obj.Prog)]
				if !ok {
					panic("label not at block")
				}
				p.To = constAddr(int64(currentDepth - blockDepth))
			}
		}
	}
}

// BoundsPanics are the functions that code calls when a bounds check
// fails. They take the two values that failed it as Wasm parameters,
// then the return address, and so need no stores of them at each check:
// they store them as the arguments of the Go function that panics and
// call it with the return address, as if the code had.
var BoundsPanics = map[string]bool{
	"runtime.panicIndex":        true,
	"runtime.panicIndexU":       true,
	"runtime.panicSliceAlen":    true,
	"runtime.panicSliceAlenU":   true,
	"runtime.panicSliceAcap":    true,
	"runtime.panicSliceAcapU":   true,
	"runtime.panicSliceB":       true,
	"runtime.panicSliceBU":      true,
	"runtime.panicSlice3Alen":   true,
	"runtime.panicSlice3AlenU":  true,
	"runtime.panicSlice3Acap":   true,
	"runtime.panicSlice3AcapU":  true,
	"runtime.panicSlice3B":      true,
	"runtime.panicSlice3BU":     true,
	"runtime.panicSlice3C":      true,
	"runtime.panicSlice3CU":     true,
	"runtime.panicSliceConvert": true,
}

// stacklessHelpers are functions that a Call leaves the Go stack to.
var stacklessHelpers = map[string]bool{
	"runtime.wasmDiv":    true,
	"runtime.wasmTruncS": true,
	"runtime.wasmTruncU": true,
	"cmpbody":            true,
	"memeqbody":          true,
	"memcmp":             true,
	"memchr":             true,
}

// narrowLoad maps each integer load of an i64 to the load of the same
// bytes as an i32, which is the i64 wrapped to an i32.
var narrowLoad = map[obj.As]obj.As{
	AI64Load:    AI32Load,
	AI64Load32S: AI32Load,
	AI64Load32U: AI32Load,
	AI64Load16S: AI32Load16S,
	AI64Load16U: AI32Load16U,
	AI64Load8S:  AI32Load8S,
	AI64Load8U:  AI32Load8U,
}

// oppositeCmp maps each integer comparison to its opposite.
var oppositeCmp = map[obj.As]obj.As{
	AI32Eq: AI32Ne, AI32Ne: AI32Eq,
	AI32LtS: AI32GeS, AI32GeS: AI32LtS,
	AI32LtU: AI32GeU, AI32GeU: AI32LtU,
	AI32GtS: AI32LeS, AI32LeS: AI32GtS,
	AI32GtU: AI32LeU, AI32LeU: AI32GtU,
	AI64Eq: AI64Ne, AI64Ne: AI64Eq,
	AI64LtS: AI64GeS, AI64GeS: AI64LtS,
	AI64LtU: AI64GeU, AI64GeU: AI64LtU,
	AI64GtS: AI64LeS, AI64LeS: AI64GtS,
	AI64GtU: AI64LeU, AI64LeU: AI64GtU,
}

// keepsNoRetAddr reports whether s needs no return address on the Go stack.
// The runtime looks at a goroutine's stack only in calls, so a function that
// has no frame and calls nothing but stackless helpers is never looked at
// while it runs, and is never resumed. Without the return address, its
// parameters begin at 0(SP). It must not use SP otherwise, nor read its
// return address. The runtime's special functions are left out: it puts the
// PCs of some on stacks as return addresses (see systemstack).
func keepsNoRetAddr(s *obj.LSym, framesize int64) bool {
	if framesize != 0 || s.Func().FuncID != abi.FuncIDNormal || notUsePC_B[s.Name] || s.Func().WasmImport != nil || s.Func().WasmExport != nil {
		return false
	}
	for p := s.Func().Text.Link; p != nil; p = p.Link {
		switch p.As {
		case obj.ACALL, ACALLNORESUME, ACallIndirect, AReturn, ARETUNWIND:
			return false
		case ACall:
			if p.To.Sym == nil || !stacklessHelpers[p.To.Sym.Name] {
				return false
			}
		case obj.AJMP:
			if p.To.Type != obj.TYPE_BRANCH {
				return false
			}
		case obj.ARET:
			if p.To.Type != obj.TYPE_NONE {
				return false
			}
		}
		for _, a := range [...]*obj.Addr{&p.From, &p.To} {
			switch a.Name {
			case obj.NAME_PARAM:
				if a.Offset < 0 {
					return false
				}
			case obj.NAME_AUTO:
			default:
				if a.Reg == REG_SP && p.Mark&SlotBase == 0 {
					return false
				}
			}
		}
	}
	return true
}

// genWasmExportWrapperSP is genWasmExportWrapper for preprocessSP.
func genWasmExportWrapperSP(s *obj.LSym, appendp func(p *obj.Prog, as obj.As, args ...obj.Addr) *obj.Prog) {
	we := s.Func().WasmExport
	we.CreateAuxSym()
	p := s.Func().Text
	framesize := p.To.Offset
	for p.Link != nil && p.Link.As == obj.AFUNCDATA {
		p = p.Link
	}
	if p.Link != nil {
		panic("wrapper functions for WASM export should not have a body")
	}

	// Detect and error out if called before runtime initialization
	// SP is 0 if not initialized
	p = appendp(p, AGet, regAddr(REG_SP))
	p = appendp(p, AI32Eqz)
	p = appendp(p, AIf)
	p = appendp(p, ACall, obj.Addr{Type: obj.TYPE_MEM, Name: obj.NAME_EXTERN, Sym: runtimeNotInitialized})
	p = appendp(p, AEnd)

	// Now that we've checked the SP, generate the prologue
	if framesize > 0 {
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AI32Const, constAddr(framesize))
		p = appendp(p, AI32Sub)
		p = appendp(p, ASet, regAddr(REG_SP))
		p.Spadj = int32(framesize)
	}

	// Store args
	for i, f := range we.Params {
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AGet, regAddr(REG_R0+int16(i)))
		switch f.Type {
		case obj.WasmI32:
			p = appendp(p, AI32Store, constAddr(f.Offset))
		case obj.WasmI64:
			p = appendp(p, AI64Store, constAddr(f.Offset))
		case obj.WasmF32:
			p = appendp(p, AF32Store, constAddr(f.Offset))
		case obj.WasmF64:
			p = appendp(p, AF64Store, constAddr(f.Offset))
		case obj.WasmV128:
			p = appendp(p, AV128Store, constAddr(f.Offset))
		case obj.WasmPtr:
			p = appendp(p, AI64ExtendI32U)
			p = appendp(p, AI64Store, constAddr(f.Offset))
		case obj.WasmBool:
			p = appendp(p, AI32Store8, constAddr(f.Offset))
		default:
			panic("bad param type")
		}
	}

	// Call the Go function, passing the return address for it to push.
	retAddr := obj.Addr{
		Type:   obj.TYPE_ADDR,
		Name:   obj.NAME_EXTERN,
		Sym:    s, // PC_F
		Offset: 1, // PC_B=1, past the prologue, so we have the right SP delta
	}
	if framesize == 0 {
		// Frameless function, no prologue.
		retAddr.Offset = 0
	}
	p = appendp(p, AI64Const, retAddr)
	p.Mark = ReturnAddress
	p = appendp(p, ACall, obj.Addr{Type: obj.TYPE_MEM, Name: obj.NAME_EXTERN, Sym: we.WrappedSym})
	// Return value is on the top of the stack: SP, or zero to unwind the Wasm stack.
	// In the unwinding case, we call wasm_pc_f_loop_export to handle stack switch and rewinding,
	// until a normal return (non-unwinding) back to this function.
	p = appendp(p, AI32Eqz)
	p = appendp(p, AIf)
	p = appendp(p, AI64Const, retAddr)
	p = appendp(p, AI64Const, constAddr(16))
	p = appendp(p, AI64ShrU)
	p = appendp(p, AI32WrapI64)
	p = appendp(p, ACall, obj.Addr{Type: obj.TYPE_MEM, Name: obj.NAME_EXTERN, Sym: wasm_pc_f_loop_export})
	p = appendp(p, AEnd)

	// Load result
	if len(we.Results) > 1 {
		panic("invalid results type")
	} else if f := we.Results; len(f) == 1 && f[0].Reg != 0 {
		p = appendp(p, AGet, regAddr(f[0].Reg))
		switch f[0].Type {
		case obj.WasmI64:
		case obj.WasmI32, obj.WasmPtr, obj.WasmBool:
			p = appendp(p, AI32WrapI64)
		default:
			panic("bad result type")
		}
	} else if len(we.Results) == 1 {
		p = appendp(p, AGet, regAddr(REG_SP))
		f := we.Results[0]
		switch f.Type {
		case obj.WasmI32:
			p = appendp(p, AI32Load, constAddr(f.Offset))
		case obj.WasmI64:
			p = appendp(p, AI64Load, constAddr(f.Offset))
		case obj.WasmF32:
			p = appendp(p, AF32Load, constAddr(f.Offset))
		case obj.WasmF64:
			p = appendp(p, AF64Load, constAddr(f.Offset))
		case obj.WasmV128:
			p = appendp(p, AV128Load, constAddr(f.Offset))
		case obj.WasmPtr:
			p = appendp(p, AI32Load, constAddr(f.Offset))
		case obj.WasmBool:
			p = appendp(p, AI32Load8U, constAddr(f.Offset))
		default:
			panic("bad result type")
		}
	}

	// Epilogue. Cannot use ARET as we don't follow Go calling convention.
	if framesize > 0 {
		// SP += framesize
		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, AI32Const, constAddr(framesize))
		p = appendp(p, AI32Add)
		p = appendp(p, ASet, regAddr(REG_SP))
	}
	p = appendp(p, AReturn)
}

// returnsSP reports whether call is followed by the Tee of the SP it returns
// and the check for zero (see obj.ACALL in preprocessSP), or by a Return.
func returnsSP(call *obj.Prog) bool {
	q := call.Link
	if q != nil && q.As == AReturn {
		return true
	}
	return q != nil && q.As == ATee && q.To.Reg == REG_SP && q.Link != nil && q.Link.As == AI32Eqz && q.Link.Link != nil
}
