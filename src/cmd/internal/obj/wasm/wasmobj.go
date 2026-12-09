// Copyright 2018 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package wasm

import (
	"bytes"
	"cmd/internal/obj"
	"cmd/internal/objabi"
	"cmd/internal/sys"
	"encoding/binary"
	"fmt"
	"internal/abi"
	"io"
	"math"
	"math/bits"
)

var Register = map[string]int16{
	"SP":    REG_SP,
	"CTXT":  REG_CTXT,
	"g":     REG_g,
	"RET0":  REG_RET0,
	"RET1":  REG_RET1,
	"RET2":  REG_RET2,
	"RET3":  REG_RET3,
	"PAUSE": REG_PAUSE,

	"R0":  REG_R0,
	"R1":  REG_R1,
	"R2":  REG_R2,
	"R3":  REG_R3,
	"R4":  REG_R4,
	"R5":  REG_R5,
	"R6":  REG_R6,
	"R7":  REG_R7,
	"R8":  REG_R8,
	"R9":  REG_R9,
	"R10": REG_R10,
	"R11": REG_R11,
	"R12": REG_R12,
	"R13": REG_R13,
	"R14": REG_R14,
	"R15": REG_R15,

	"F0":  REG_F0,
	"F1":  REG_F1,
	"F2":  REG_F2,
	"F3":  REG_F3,
	"F4":  REG_F4,
	"F5":  REG_F5,
	"F6":  REG_F6,
	"F7":  REG_F7,
	"F8":  REG_F8,
	"F9":  REG_F9,
	"F10": REG_F10,
	"F11": REG_F11,
	"F12": REG_F12,
	"F13": REG_F13,
	"F14": REG_F14,
	"F15": REG_F15,

	"F16": REG_F16,
	"F17": REG_F17,
	"F18": REG_F18,
	"F19": REG_F19,
	"F20": REG_F20,
	"F21": REG_F21,
	"F22": REG_F22,
	"F23": REG_F23,
	"F24": REG_F24,
	"F25": REG_F25,
	"F26": REG_F26,
	"F27": REG_F27,
	"F28": REG_F28,
	"F29": REG_F29,
	"F30": REG_F30,
	"F31": REG_F31,

	"V0":  REG_V0,
	"V1":  REG_V1,
	"V2":  REG_V2,
	"V3":  REG_V3,
	"V4":  REG_V4,
	"V5":  REG_V5,
	"V6":  REG_V6,
	"V7":  REG_V7,
	"V8":  REG_V8,
	"V9":  REG_V9,
	"V10": REG_V10,
	"V11": REG_V11,
	"V12": REG_V12,
	"V13": REG_V13,
	"V14": REG_V14,
	"V15": REG_V15,

	"PC_B":  REG_PC_B,
	"ENTRY": REG_ENTRY,
}

// The index at which to insert special continuation and its block type, for WasmFX extension.
const ContinuationTypeIndex = 2

var registerNames []string

func init() {
	obj.RegisterRegister(MINREG, MAXREG, rconv)
	obj.RegisterOpcode(obj.ABaseWasm, Anames)

	registerNames = make([]string, MAXREG-MINREG)
	for name, reg := range Register {
		registerNames[reg-MINREG] = name
	}
}

func rconv(r int) string {
	return registerNames[r-MINREG]
}

var unaryDst = map[obj.As]bool{
	ASet:          true,
	ATee:          true,
	ACall:         true,
	ACallIndirect: true,
	ABr:           true,
	ABrIf:         true,
	ABrTable:      true,
	AI32Store:     true,
	AI64Store:     true,
	AF32Store:     true,
	AF64Store:     true,
	AI32Store8:    true,
	AI32Store16:   true,
	AI64Store8:    true,
	AI64Store16:   true,
	AI64Store32:   true,
	AV128Store:    true,
	ASuspend:      true,
	ACALLNORESUME: true,
}

var Linkwasm = obj.LinkArch{
	Arch:       sys.ArchWasm,
	Init:       instinit,
	Preprocess: preprocess,
	Assemble:   assemble,
	UnaryDst:   unaryDst,
}

var (
	morestack             *obj.LSym
	morestackNoCtxt       *obj.LSym
	sigpanic              *obj.LSym
	deferreturn           *obj.LSym
	wasm_pc_f_loop_export *obj.LSym
	runtimeNotInitialized *obj.LSym
	wasmPushRetAddr       *obj.LSym
)

const (
	/* mark flags */
	WasmImport = 1 << 0
	// ReturnAddress marks the I64Const of a return address that a call
	// passes for the callee to push: see preprocess.
	ReturnAddress = 1 << 1
	// LocalSP marks a Set of SP that sets only the local copy of SP, as
	// wasm_push_retaddr has set SP.
	LocalSP = 1 << 2
	// SlotBase marks a Get of SP that is the address of a store naming a
	// parameter or local, which adds the offset of that to SP.
	SlotBase = 1 << 3
	// BlockStart marks a resume point that only starts a basic block,
	// which only jumps to the block need: see preprocess.
	BlockStart = 1 << 4
	// NoReturn marks a call to a function that never returns, but may
	// unwind the WebAssembly stack. The call needs no resume point.
	NoReturn = 1 << 5
	// LoopBlock marks the Loop that preprocess puts around a loop that
	// no call resumes in, the Blocks in it, and its End.
	LoopBlock = 1 << 6
)

const (
	// This is a special wasm module name that when used as the module name
	// in //go:wasmimport will cause the generated code to pass the stack pointer
	// directly to the imported function. In other words, any function that
	// uses the gojs module understands the internal Go WASM ABI directly.
	GojsModule = "gojs"
)

func instinit(ctxt *obj.Link) {
	morestack = ctxt.Lookup("runtime.morestack")
	morestackNoCtxt = ctxt.Lookup("runtime.morestack_noctxt")
	sigpanic = ctxt.LookupABI("runtime.sigpanic", obj.ABIInternal)
	deferreturn = ctxt.LookupABI("runtime.deferreturn", obj.ABIInternal)
	wasm_pc_f_loop_export = ctxt.Lookup("wasm_pc_f_loop_export")
	runtimeNotInitialized = ctxt.Lookup("runtime.notInitialized")
	wasmPushRetAddr = ctxt.Lookup("wasm_push_retaddr")
}

func preprocess(ctxt *obj.Link, s *obj.LSym, newprog obj.ProgAlloc) {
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
		genWasmImportWrapper(s, appendp)

		// It should be 0 already, but we'll set it to 0 anyway just to be sure
		// that the code below which adds frame expansion code to the function body
		// isn't run. We don't want the frame expansion code because our function
		// body is just the code to translate and call the imported function.
		framesize = 0
	} else if s.Func().WasmExport != nil {
		genWasmExportWrapper(s, appendp)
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
			case ABlock, ALoop, AIf:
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
	explicitBlockDepth := 0
	pc := int64(0) // pc is only incremented when necessary, this avoids bloat of the BrTable instruction
	var tableIdxs []uint64
	tablePC := int64(0)
	var prev *obj.Prog
	for p := s.Func().Text; p != nil; prev, p = p, p.Link {
		switch p.As {
		case ABlock, ALoop, AIf:
			if p.Mark&LoopBlock == 0 {
				explicitBlockDepth++
			}

		case AEnd:
			if p.Mark&LoopBlock != 0 {
				break
			}
			if explicitBlockDepth == 0 {
				panic("End without block")
			}
			explicitBlockDepth--

		case ARESUMEPOINT:
			if explicitBlockDepth != 0 {
				panic("RESUME can only be used on toplevel")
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
			if explicitBlockDepth != 0 {
				panic("CALL can only be used on toplevel, try CALLNORESUME instead")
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
		case ABlock, ALoop, AIf:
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

// Generate function body for wasmimport wrapper function.
func genWasmImportWrapper(s *obj.LSym, appendp func(p *obj.Prog, as obj.As, args ...obj.Addr) *obj.Prog) {
	wi := s.Func().WasmImport
	wi.CreateAuxSym()
	p := s.Func().Text
	if p.Link != nil {
		panic("wrapper functions for WASM imports should not have a body")
	}
	to := obj.Addr{
		Type: obj.TYPE_MEM,
		Name: obj.NAME_EXTERN,
		Sym:  s,
	}

	// If the module that the import is for is our magic "gojs" module, then this
	// indicates that the called function understands the Go stack-based call convention
	// so we just pass the stack pointer to it, knowing it will read the params directly
	// off the stack and push the results into memory based on the stack pointer.
	if wi.Module == GojsModule {
		// The called function has a signature of 'func(sp int)'. It has access to the memory
		// value somewhere to be able to address the memory based on the "sp" value.

		p = appendp(p, AGet, regAddr(REG_SP))
		p = appendp(p, ACall, to)

		p.Mark = WasmImport
	} else {
		if len(wi.Results) > 1 {
			// TODO(evanphx) implement support for the multi-value proposal:
			// https://github.com/WebAssembly/multi-value/blob/master/proposals/multi-value/Overview.md
			panic("invalid results type") // impossible until multi-value proposal has landed
		}
		for _, f := range wi.Params {
			// Each load instructions will consume the value of sp on the stack, so
			// we need to read sp for each param. WASM appears to not have a stack dup instruction
			// (a strange omission for a stack-based VM), if it did, we'd be using the dup here.
			p = appendp(p, AGet, regAddr(REG_SP))

			// Offset is the location of the param on the Go stack (ie relative to sp).
			// Because of our call convention, the parameters are located an additional 8 bytes
			// from sp because we store the return address as an int64 at the bottom of the stack.
			// Ie the stack looks like [return_addr, param3, param2, param1, etc]

			// Ergo, we add 8 to the true byte offset of the param to skip the return address.
			loadOffset := f.Offset + 8

			// We're reading the value from the Go stack onto the WASM stack and leaving it there
			// for CALL to pick them up.
			switch f.Type {
			case obj.WasmI32:
				p = appendp(p, AI32Load, constAddr(loadOffset))
			case obj.WasmI64:
				p = appendp(p, AI64Load, constAddr(loadOffset))
			case obj.WasmF32:
				p = appendp(p, AF32Load, constAddr(loadOffset))
			case obj.WasmF64:
				p = appendp(p, AF64Load, constAddr(loadOffset))
			case obj.WasmV128:
				p = appendp(p, AV128Load, constAddr(loadOffset))
			case obj.WasmPtr:
				p = appendp(p, AI32Load, constAddr(loadOffset))
			case obj.WasmBool:
				p = appendp(p, AI32Load8U, constAddr(loadOffset))
			default:
				panic("bad param type")
			}
		}

		// The call instruction is marked as being for a wasm import so that a later phase
		// will generate relocation information that allows us to patch this with then
		// offset of the imported function in the wasm imports.
		p = appendp(p, ACall, to)
		p.Mark = WasmImport

		if len(wi.Results) == 1 {
			f := wi.Results[0]

			// Much like with the params, we need to adjust the offset we store the result value
			// to by 8 bytes to account for the return address on the Go stack.
			storeOffset := f.Offset + 8

			// We need to push SP on the Wasm stack for the Store instruction, which needs to
			// be pushed before the value (call result). So we pop the value into a register,
			// push SP, and push the value back.
			// We cannot get the SP onto the stack before the call, as if the host function
			// calls back into Go, the Go stack may have moved.
			switch f.Type {
			case obj.WasmI32:
				// Use the i32 local PC_B, which a function without
				// resume points does not use otherwise.
				p = appendp(p, ASet, regAddr(REG_PC_B))
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AGet, regAddr(REG_PC_B))
				p = appendp(p, AI32Store, constAddr(storeOffset))
			case obj.WasmI64:
				p = appendp(p, ASet, regAddr(REG_R0))
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AGet, regAddr(REG_R0))
				p = appendp(p, AI64Store, constAddr(storeOffset))
			case obj.WasmF32:
				p = appendp(p, ASet, regAddr(REG_F0))
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AGet, regAddr(REG_F0))
				p = appendp(p, AF32Store, constAddr(storeOffset))
			case obj.WasmF64:
				p = appendp(p, ASet, regAddr(REG_F16))
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AGet, regAddr(REG_F16))
				p = appendp(p, AF64Store, constAddr(storeOffset))
			case obj.WasmV128:
				p = appendp(p, ASet, regAddr(REG_V0))
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AGet, regAddr(REG_V0))
				p = appendp(p, AV128Store, constAddr(storeOffset))
			case obj.WasmPtr:
				p = appendp(p, AI64ExtendI32U)
				p = appendp(p, ASet, regAddr(REG_R0))
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AGet, regAddr(REG_R0))
				p = appendp(p, AI64Store, constAddr(storeOffset))
			case obj.WasmBool:
				p = appendp(p, ASet, regAddr(REG_PC_B))
				p = appendp(p, AGet, regAddr(REG_SP))
				p = appendp(p, AGet, regAddr(REG_PC_B))
				p = appendp(p, AI32Store8, constAddr(storeOffset))
			default:
				panic("bad result type")
			}
		}
	}

	p = appendp(p, obj.ARET)
}

// Generate function body for wasmexport wrapper function.
func genWasmExportWrapper(s *obj.LSym, appendp func(p *obj.Prog, as obj.As, args ...obj.Addr) *obj.Prog) {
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

func constAddr(value int64) obj.Addr {
	return obj.Addr{Type: obj.TYPE_CONST, Offset: value}
}

func regAddr(reg int16) obj.Addr {
	return obj.Addr{Type: obj.TYPE_REG, Reg: reg}
}

// Most of the Go functions have a single parameter (PC_B) in the
// Wasm ABI. This is a list of exceptions.
// Keep in sync with the special cases in assemble and with
// wasmFuncTypes in cmd/link/internal/wasm.
var notUsePC_B = map[string]bool{
	"_rt0_wasm_js":            true,
	"_rt0_wasm_wasip1":        true,
	"_rt0_wasm_wasip1_lib":    true,
	"wasm_export_run":         true,
	"wasm_export_resume":      true,
	"wasm_export_getsp":       true,
	"wasm_pc_f_loop":          true,
	"wasm_pc_f_loop_export":   true,
	"gcWriteBarrier":          true,
	"runtime.gcWriteBarrier1": true,
	"runtime.gcWriteBarrier2": true,
	"runtime.gcWriteBarrier3": true,
	"runtime.gcWriteBarrier4": true,
	"runtime.gcWriteBarrier5": true,
	"runtime.gcWriteBarrier6": true,
	"runtime.gcWriteBarrier7": true,
	"runtime.gcWriteBarrier8": true,
	"runtime.notInitialized":  true,
	"wasm_push_retaddr":       true,
	"runtime.wasmDiv":         true,
	"runtime.wasmTruncS":      true,
	"runtime.wasmTruncU":      true,
	"cmpbody":                 true,
	"memeqbody":               true,
	"memcmp":                  true,
	"memchr":                  true,
	"runtime.wasm_goentry":    true,
	"runtime.wasm_g0entry":    true,
	"wasm_scheduler_loop":     true,
	"wasm_resume":             true,
}

func assemble(ctxt *obj.Link, s *obj.LSym, newprog obj.ProgAlloc) {
	type regVar struct {
		global bool
		index  uint64
	}

	type varDecl struct {
		count uint64
		typ   valueType
	}

	hasLocalSP := false
	callRel := -1 // the R_CALL of a call whose BrIf is still to come
	regVars := [MAXREG - MINREG]*regVar{
		REG_SP - MINREG:    {true, 0},
		REG_CTXT - MINREG:  {true, 1},
		REG_g - MINREG:     {true, 2},
		REG_RET0 - MINREG:  {true, 3},
		REG_RET1 - MINREG:  {true, 4},
		REG_RET2 - MINREG:  {true, 5},
		REG_RET3 - MINREG:  {true, 6},
		REG_PAUSE - MINREG: {true, 7},
	}
	var varDecls []*varDecl
	useAssemblyRegMap := func() {
		for i := int16(0); i < 16; i++ {
			regVars[REG_R0+i-MINREG] = &regVar{false, uint64(i)}
		}
	}

	// Function starts with declaration of locals: numbers and types.
	// Some functions use a special calling convention.
	// Keep in sync with notUsePC_B and with wasmFuncTypes in cmd/link/internal/wasm.
	switch s.Name {
	case "_rt0_wasm_js", "_rt0_wasm_wasip1", "_rt0_wasm_wasip1_lib",
		"wasm_export_run", "wasm_export_resume", "wasm_export_getsp",
		"runtime.wasmDiv", "runtime.wasmTruncS", "runtime.wasmTruncU", "memeqbody", "wasm_push_retaddr",
		"runtime.wasm_goentry", "runtime.wasm_g0entry", "wasm_scheduler_loop", "wasm_resume":
		varDecls = []*varDecl{}
		useAssemblyRegMap()
	case "wasm_pc_f_loop":
		varDecls = []*varDecl{{count: 1, typ: i32}, {count: 1, typ: i64}}
		useAssemblyRegMap()
	case "wasm_pc_f_loop_export":
		varDecls = []*varDecl{{count: 2, typ: i32}, {count: 1, typ: i64}}
		useAssemblyRegMap()
	case "memchr", "memcmp":
		varDecls = []*varDecl{{count: 2, typ: i32}}
		useAssemblyRegMap()
	case "cmpbody":
		varDecls = []*varDecl{{count: 2, typ: i64}}
		useAssemblyRegMap()
	case "gcWriteBarrier":
		varDecls = []*varDecl{{count: 5, typ: i64}}
		useAssemblyRegMap()
	case "runtime.gcWriteBarrier1",
		"runtime.gcWriteBarrier2",
		"runtime.gcWriteBarrier3",
		"runtime.gcWriteBarrier4",
		"runtime.gcWriteBarrier5",
		"runtime.gcWriteBarrier6",
		"runtime.gcWriteBarrier7",
		"runtime.gcWriteBarrier8",
		"runtime.notInitialized":
		// no locals
		useAssemblyRegMap()
	default:
		if BoundsPanics[s.Name] {
			useAssemblyRegMap()
			break
		}
		if s.Func().WasmExport != nil {
			// no local SP, not following Go calling convention
			useAssemblyRegMap()
			break
		}

		// Normal calling convention: ENTRY as WebAssembly parameter (see preprocess). First local variable is local SP cache.
		regVars[REG_ENTRY-MINREG] = &regVar{false, 0}
		hasLocalSP = true

		var regUsed [MAXREG - MINREG]bool
		for p := s.Func().Text; p != nil; p = p.Link {
			if p.From.Reg != 0 {
				regUsed[p.From.Reg-MINREG] = true
			}
			if p.To.Reg != 0 {
				regUsed[p.To.Reg-MINREG] = true
			}
		}

		regs := []int16{REG_SP}
		if regUsed[REG_PC_B-MINREG] {
			regs = append(regs, REG_PC_B)
		}
		for reg := int16(REG_R0); reg <= REG_V15; reg++ {
			if regUsed[reg-MINREG] {
				regs = append(regs, reg)
			}
		}

		var lastDecl *varDecl
		for i, reg := range regs {
			t := regType(reg)
			if lastDecl == nil || lastDecl.typ != t {
				lastDecl = &varDecl{
					count: 0,
					typ:   t,
				}
				varDecls = append(varDecls, lastDecl)
			}
			lastDecl.count++
			if reg != REG_SP {
				regVars[reg-MINREG] = &regVar{false, 1 + uint64(i)}
			}
		}
	}

	w := new(bytes.Buffer)

	writeUleb128(w, uint64(len(varDecls)))
	for _, decl := range varDecls {
		writeUleb128(w, decl.count)
		w.WriteByte(byte(decl.typ))
	}

	if hasLocalSP {
		// Copy SP from its global variable into a local variable. Accessing a local variable is more efficient.
		// A function that begins by pushing its return address sets the
		// local variable as it pushes.
		if p := s.Func().Text.Link; p == nil || p.Link == nil || p.Link.As != ACall || p.Link.To.Sym != wasmPushRetAddr {
			updateLocalSP(w)
		}
	}

	for p := s.Func().Text; p != nil; p = p.Link {
		switch p.As {
		case AGet:
			if p.From.Type != obj.TYPE_REG {
				panic("bad Get: argument is not a register")
			}
			reg := p.From.Reg
			v := regVars[reg-MINREG]
			if v == nil {
				panic("bad Get: invalid register")
			}
			if reg == REG_SP && hasLocalSP && (p.Link == nil || p.Link.As != AReturn) {
				writeOpcode(w, ALocalGet)
				writeUleb128(w, 1) // local SP
				continue
			}
			if v.global {
				writeOpcode(w, AGlobalGet)
			} else {
				writeOpcode(w, ALocalGet)
			}
			writeUleb128(w, v.index)
			continue

		case ASet:
			if p.To.Type != obj.TYPE_REG {
				panic("bad Set: argument is not a register")
			}
			reg := p.To.Reg
			v := regVars[reg-MINREG]
			if v == nil {
				panic("bad Set: invalid register")
			}
			if reg == REG_SP && hasLocalSP {
				if p.Mark&LocalSP != 0 {
					writeOpcode(w, ALocalSet)
					writeUleb128(w, 1) // local SP
					continue
				}
				if q := p.Link; q == nil || q.As != AI32Const && (q.As != AGet || q.From.Reg != REG_SP) || q.Link == nil || q.Link.As != AReturn {
					writeOpcode(w, ALocalTee)
					writeUleb128(w, 1) // local SP
				}
			}
			if v.global {
				writeOpcode(w, AGlobalSet)
			} else {
				if p.Link.As == AGet && p.Link.From.Reg == reg {
					writeOpcode(w, ALocalTee)
					p = p.Link
				} else {
					writeOpcode(w, ALocalSet)
				}
			}
			writeUleb128(w, v.index)
			continue

		case ATee:
			if p.To.Type != obj.TYPE_REG {
				panic("bad Tee: argument is not a register")
			}
			reg := p.To.Reg
			v := regVars[reg-MINREG]
			if v == nil {
				panic("bad Tee: invalid register")
			}
			if reg == REG_SP {
				// The SP that a call returns: the stack may have moved.
				if hasLocalSP {
					writeOpcode(w, ALocalTee)
					writeUleb128(w, 1) // local SP
				}
				continue
			}
			writeOpcode(w, ALocalTee)
			writeUleb128(w, v.index)
			continue

		case ANot:
			writeOpcode(w, AI32Eqz)
			continue

		case obj.AUNDEF:
			writeOpcode(w, AUnreachable)
			continue

		case obj.ANOP, obj.ATEXT, obj.AFUNCDATA, obj.APCDATA:
			// ignore
			continue

		case ANop:
			// What a Nop is for is its PC, an inline mark's, say, which
			// needs no code, as nothing runs at a PC but a resume point.
			continue

		case AV128Const:
			writeOpcode(w, AV128Const)
			// Despite what the spec implies, this is the format of a 128-bit constant.
			writeLE64(w, p.From.Offset)
			writeLE64(w, p.To.Offset)
			continue
		}

		writeOpcode(w, p.As)

		switch p.As {
		case ABlock, ALoop, AIf:
			if p.From.Offset != 0 {
				// block type, rarely used, e.g. for code compiled with emscripten
				w.WriteByte(0x80 - byte(p.From.Offset))
				continue
			}
			w.WriteByte(0x40)

		case ABr, ABrIf:
			if p.To.Type != obj.TYPE_CONST {
				panic("bad Br/BrIf")
			}
			writeUleb128(w, uint64(p.To.Offset))
			if callRel >= 0 {
				r := &s.R[callRel]
				r.Add = int64(w.Len()) - int64(r.Off)
				callRel = -1
			}

		case ABrTable:
			idxs := p.To.Val.([]uint64)
			writeUleb128(w, uint64(len(idxs)-1))
			for _, idx := range idxs {
				writeUleb128(w, idx)
			}

		case ARefFunc:
			// This instruction looks like ACall but instead of jumping to the function,
			// it leaves a reference to it on the stack.
			if p.From.Name != obj.NAME_EXTERN && p.From.Name != obj.NAME_STATIC {
				panic("bad name for RefFunc")
			}
			typ := objabi.R_CALL
			if p.Mark&WasmImport != 0 {
				typ = objabi.R_WASMIMPORT
			}
			s.AddRel(ctxt, obj.Reloc{
				Type: typ,
				Off:  int32(w.Len()),
				Siz:  1, // actually variable sized
				Sym:  p.From.Sym,
			})

		case ACall:
			switch p.To.Type {
			case obj.TYPE_CONST:
				writeUleb128(w, uint64(p.To.Offset))

			case obj.TYPE_MEM:
				if p.To.Name != obj.NAME_EXTERN && p.To.Name != obj.NAME_STATIC {
					fmt.Println(p.To)
					panic("bad name for Call")
				}
				typ := objabi.R_CALL
				if p.Mark&WasmImport != 0 {
					typ = objabi.R_WASMIMPORT
				}
				s.AddRel(ctxt, obj.Reloc{
					Type: typ,
					Off:  int32(w.Len()),
					Siz:  1, // actually variable sized
					Sym:  p.To.Sym,
				})
				if hasLocalSP && p.To.Sym != wasmPushRetAddr && !stacklessHelpers[p.To.Sym.Name] && !returnsSP(p) {
					// The stack may have moved, which changes SP. Update the local SP variable.
					updateLocalSP(w)
				}
				if q := p.Link; typ == objabi.R_CALL && returnsSP(p) && q.As == ATee && q.Link.Link.As == ABrIf {
					// The Add of the R_CALL is the size of what follows the
					// call up to its BrIf to the unwind exit, for the linker
					// to replace with a Drop if the callee is a leaf, which
					// neither moves the stack nor unwinds.
					callRel = len(s.R) - 1
				}

			default:
				panic("bad type for Call")
			}

		case AI8x16ExtractLaneS,
			AI8x16ExtractLaneU,
			AI8x16ReplaceLane,
			AI16x8ExtractLaneS,
			AI16x8ExtractLaneU,
			AI16x8ReplaceLane,
			AI32x4ExtractLane,
			AI32x4ReplaceLane,
			AI64x2ExtractLane,
			AI64x2ReplaceLane,
			AF32x4ExtractLane,
			AF32x4ReplaceLane,
			AF64x2ExtractLane,
			AF64x2ReplaceLane:
			writeUleb128(w, uint64(p.To.Offset))

		case ACallIndirect:
			writeUleb128(w, uint64(p.To.Offset))
			w.WriteByte(0x00) // reserved value
			if hasLocalSP && !returnsSP(p) {
				// The stack may have moved, which changes SP. Update the local SP variable.
				updateLocalSP(w)
			}

		case AI32Const, AI64Const:
			if p.From.Name == obj.NAME_EXTERN {
				typ := objabi.R_ADDR
				if p.Mark&ReturnAddress != 0 {
					typ = objabi.R_WASMRETADDR
				}
				s.AddRel(ctxt, obj.Reloc{
					Type: typ,
					Off:  int32(w.Len()),
					Siz:  1, // actually variable sized
					Sym:  p.From.Sym,
					Add:  p.From.Offset,
				})
				break
			}
			writeSleb128(w, p.From.Offset)

		case AF32Const:
			b := make([]byte, 4)
			binary.LittleEndian.PutUint32(b, math.Float32bits(float32(p.From.Val.(float64))))
			w.Write(b)

		case AF64Const:
			b := make([]byte, 8)
			binary.LittleEndian.PutUint64(b, math.Float64bits(p.From.Val.(float64)))
			w.Write(b)

		case AI32Load, AI64Load, AF32Load, AF64Load, AI32Load8S, AI32Load8U, AI32Load16S, AI32Load16U,
			AI64Load8S, AI64Load8U, AI64Load16S, AI64Load16U, AI64Load32S, AI64Load32U, AV128Load:
			if p.From.Offset < 0 {
				panic("negative offset for *Load")
			}
			if p.From.Type != obj.TYPE_CONST {
				panic(fmt.Errorf("bad type for *Load, wanted TYPE_CONST, got %v", p.From.Type))
			}
			if p.From.Offset > math.MaxUint32 {
				ctxt.Diag("bad offset in %v", p)
			}
			writeUleb128(w, align(p.As))
			writeUleb128(w, uint64(p.From.Offset))

		case AI32Store, AI64Store, AF32Store, AF64Store, AI32Store8, AI32Store16, AI64Store8, AI64Store16, AI64Store32, AV128Store:
			if p.To.Offset < 0 {
				panic("negative offset")
			}
			if p.To.Offset > math.MaxUint32 {
				ctxt.Diag("bad offset in %v", p)
			}
			writeUleb128(w, align(p.As))
			writeUleb128(w, uint64(p.To.Offset))

		case ACurrentMemory, AGrowMemory, AMemoryFill:
			w.WriteByte(0x00)

		case ATableGet, ATableSet, ATableGrow, ATableSize:
			writeUleb128(w, uint64(p.From.Offset))

		case ARefNull:
			// Note this is the type index of the one type we use this
			// instruction for.
			w.WriteByte(ContinuationTypeIndex)

		case AContNew:
			// As with ARefNull, there is only one type at which we use this instruction.
			w.WriteByte(ContinuationTypeIndex)

		case ASuspend:
			// Hard coded tag index: We only need one tag, call it "yield" for
			// the WasmFX implementation of the goroutine scheduler.
			w.WriteByte(0x00)
			if hasLocalSP {
				// The stack may have moved while suspended.
				updateLocalSP(w)
			}

		case ASwitch:
			panic("Unimplemented: Wasm Switch instruction.")

		case AResume:
			// As with ARefNull, there is only one type at which we use this instruction.
			w.WriteByte(ContinuationTypeIndex) // Continuation type index.
			w.WriteByte(0x01)                  // size of handler table
			w.WriteByte(0x00)                  // "on" clause with handler, not switch
			w.WriteByte(0x00)                  // tag 0 ->
			w.WriteByte(0x00)                  //   label 0  (hard-coded for the implementation in asm_wasm.s)

		case AMemoryCopy:
			w.WriteByte(0x00)
			w.WriteByte(0x00)
		}
	}

	w.WriteByte(0x0b) // end

	s.P = w.Bytes()
}

// returnsSP reports whether call is followed by the Tee of the SP it returns
// and the check for zero (see obj.ACALL in preprocess), or by a Return.
func returnsSP(call *obj.Prog) bool {
	q := call.Link
	if q != nil && q.As == AReturn {
		return true
	}
	return q != nil && q.As == ATee && q.To.Reg == REG_SP && q.Link != nil && q.Link.As == AI32Eqz && q.Link.Link != nil
}

func updateLocalSP(w *bytes.Buffer) {
	writeOpcode(w, AGlobalGet)
	writeUleb128(w, 0) // global SP
	writeOpcode(w, ALocalSet)
	writeUleb128(w, 1) // local SP
}

func writeOpcode(w *bytes.Buffer, as obj.As) {
	switch {
	case as < AUnreachable:
		panic(fmt.Sprintf("unexpected assembler op: %s", as))
	case as < AEnd:
		w.WriteByte(byte(as - AUnreachable + 0x00))
	case as < ADrop:
		w.WriteByte(byte(as - AEnd + 0x0B))
	case as < ALocalGet:
		w.WriteByte(byte(as - ADrop + 0x1A))
	case as < AI32Load:
		w.WriteByte(byte(as - ALocalGet + 0x20))
	case as < ARefNull:
		w.WriteByte(byte(as - AI32Load + 0x28))
	case as < AContNew:
		w.WriteByte(byte(as - ARefNull + 0xD0))
	case as < AI32TruncSatF32S:
		w.WriteByte(byte(as - AContNew + 0xE0))
	case as < AV128Load:
		w.WriteByte(0xFC)
		w.WriteByte(byte(as - AI32TruncSatF32S + 0x00))
	case as <= AI32x4RelaxedDotI8x16I7x16AddS: // [AV128Load, AI32x4RelaxedDotI8x16I7x16AddS]
		// Vector instructions are the 0xFD prefix followed by a
		// ULEB128-encoded opcode index. The opcodes are declared in
		// index order, so one subtraction covers all of them.
		w.WriteByte(0xFD)
		writeUleb128(w, uint64(as-AV128Load))

	default:
		panic(fmt.Sprintf("unexpected assembler op: %s", as))
	}
}

type valueType byte

const (
	i32  valueType = 0x7F
	i64  valueType = 0x7E
	f32  valueType = 0x7D
	f64  valueType = 0x7C
	v128 valueType = 0x7b
)

func regType(reg int16) valueType {
	switch {
	case reg == REG_SP, reg == REG_PC_B:
		return i32
	case reg >= REG_R0 && reg <= REG_R15:
		return i64
	case reg >= REG_F0 && reg <= REG_F15:
		return f32
	case reg >= REG_F16 && reg <= REG_F31:
		return f64
	case reg >= REG_V0 && reg <= REG_V15:
		return v128
	default:
		panic("invalid register")
	}
}

func align(as obj.As) uint64 {
	switch as {
	case AI32Load8S, AI32Load8U, AI64Load8S, AI64Load8U, AI32Store8, AI64Store8:
		return 0
	case AI32Load16S, AI32Load16U, AI64Load16S, AI64Load16U, AI32Store16, AI64Store16:
		return 1
	case AI32Load, AF32Load, AI64Load32S, AI64Load32U, AI32Store, AF32Store, AI64Store32:
		return 2
	case AI64Load, AF64Load, AI64Store, AF64Store:
		return 3
	case AV128Load, AV128Store:
		return 0 // TODO do we want more alignment
	default:
		panic("align: bad op")
	}
}

func writeUleb128(w io.ByteWriter, v uint64) {
	if v < 128 {
		w.WriteByte(uint8(v))
		return
	}
	more := true
	for more {
		c := uint8(v & 0x7f)
		v >>= 7
		more = v != 0
		if more {
			c |= 0x80
		}
		w.WriteByte(c)
	}
}

func writeSleb128(w io.ByteWriter, v int64) {
	more := true
	for more {
		c := uint8(v & 0x7f)
		s := uint8(v & 0x40)
		v >>= 7
		more = !((v == 0 && s == 0) || (v == -1 && s != 0))
		if more {
			c |= 0x80
		}
		w.WriteByte(c)
	}
}

func writeLE64(w io.ByteWriter, v int64) {
	for i := 0; i < 8; i++ {
		w.WriteByte(uint8(v & 0xff))
		v >>= 8
	}
}
