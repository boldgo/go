// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
	"internal/abi"
)

// The solver does not analyze how fmt prints its args. It reads them
// through reflect.Values that every print shares, and gives them back to
// itself through Interface, which past ifaceSumAt makes all it prints R's.
// The solver models a print instead: the args of fmt's print funcs go to P
// (see printLabel), and fmt itself prints only what the model does not
// follow (Pf) and the errors Errorf wraps.
type printModel struct {
	P, Pf   int32
	pc      *valCall
	printed map[loader.Sym]bool // the types whose fields P has
	real    map[int32]bool      // the calls of fmt's print funcs the model leaves to fmt
	errs    int32               // the args Errorf is given, or -1
}

// printFuncs are fmt's print funcs, by the param of their args.
var printFuncs = map[string]int{
	"fmt.Print": 0, "fmt.Println": 0, "fmt.Printf": 1,
	"fmt.Sprint": 0, "fmt.Sprintln": 0, "fmt.Sprintf": 1,
	"fmt.Fprint": 1, "fmt.Fprintln": 1, "fmt.Fprintf": 2,
	"fmt.Append": 1, "fmt.Appendln": 1, "fmt.Appendf": 2,
	"fmt.Errorf": 1,
}

// printer returns the model, made the first time.
func (s *flowSolver) printer() *printModel {
	if s.pm != nil {
		return s.pm
	}
	pm := &printModel{P: s.newNode(), Pf: s.newNode(), printed: map[loader.Sym]bool{}, real: map[int32]bool{}, errs: -1}
	s.pm = pm
	ldr := s.ldr
	caller := ldr.Lookup("fmt.(*pp).handleMethods", abiInternalVer)
	// Format is given the printer.
	pp := s.newNode()
	if t := ldr.Lookup("type:*fmt.pp", 0); t != 0 {
		s.addLabel(pp, s.typeLabel(t))
	}
	pm.pc = &valCall{i: int32(len(s.valCalls)), c: s.site(nil, nil, -1, false, caller), in: pp, out: s.newNode(), ysite: -1, sites: map[[5]int32]int32{}}
	s.valCalls = append(s.valCalls, pm.pc)
	s.addCons(pm.P, fcons{kind: cPrint})
	if fprint := ldr.Lookup("fmt.Fprint", abiInternalVer); fprint != 0 {
		d := s.site([]int32{s.newNode(), s.anySlice(pm.Pf)}, []int32{-1, -1}, -1, false, caller)
		pm.real[d] = true
		s.call(d, fprint, -1)
	}
	return pm
}

// printArgs reports whether param p of fn, called at c, is the args of a
// print the model stands for.
func (s *flowSolver) printArgs(c int32, fn loader.Sym, p int) bool {
	if s.printFns == nil {
		s.printFns = map[loader.Sym]int{}
		for name, k := range printFuncs {
			if f := s.ldr.Lookup(name, abiInternalVer); f != 0 {
				s.printFns[f] = k
			}
		}
	}
	k, ok := s.printFns[fn]
	return ok && k == p && (s.pm == nil || !s.pm.real[c])
}

// printCall gives P the args at a of a call of fn, whose param of them is
// p. Errorf's p gets the errors among them, which it wraps.
func (s *flowSolver) printCall(fn loader.Sym, a, p int32) {
	pm := s.printer()
	s.addCons(a, fcons{kind: cLoad, a: pm.P, b: flowsum.PartElem, t: -1})
	if s.ldr.SymName(fn) != "fmt.Errorf" {
		return
	}
	if pm.errs < 0 {
		pm.errs = s.newNode()
		e := s.newNode()
		if s.errorT != 0 {
			s.addCons(pm.errs, fcons{kind: cAssert, a: e, b: int32(s.errorT)})
		} else {
			s.edge(pm.errs, e)
		}
		s.edge(s.anySlice(e), p)
	}
	s.addCons(a, fcons{kind: cLoad, a: pm.errs, b: flowsum.PartElem, t: -1})
}

// anySlice returns a node of a []any whose elements are what node of holds.
func (s *flowSolver) anySlice(of int32) int32 {
	n := s.newNode()
	o := s.label(flabel{kind: lObj, sym: s.ldr.Lookup("type:[]interface {}", 0), node: n})
	s.addLabel(n, o)
	s.edge(of, s.part(o, flowsum.PartElem))
	return n
}

// recvOf returns the node of what of node n a method of type t gets.
func (s *flowSolver) recvOf(n int32, t loader.Sym) int32 {
	k := [2]int32{n, int32(t)}
	if s.recvs == nil {
		s.recvs = map[[2]int32]int32{}
	}
	if r, ok := s.recvs[k]; ok {
		return r
	}
	r := s.newNode()
	s.recvs[k] = r
	s.addCons(n, fcons{kind: cAssert, a: r, b: int32(t)})
	return r
}

// printSigs are the methods fmt calls on what it prints, with their
// types.
var printSigs = map[string]string{
	"Error":    "type:func() string",
	"String":   "type:func() string",
	"GoString": "type:func() string",
	"Format":   "type:func(fmt.State, int32)",
}

// printLabel handles label l reaching P. fmt reads what it prints, and
// calls the methods of printSigs of what it reads, but for what it reads
// through an unexported field. What the model does not follow, fmt.Fprint
// prints.
func (s *flowSolver) printLabel(l int32) {
	pm := s.pm
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		for p := int32(0); p < 3; p++ {
			if s.partName(lab.sym, p) != noPart {
				s.edge(s.part(l, int(p)), pm.P)
			}
		}
		s.printType(lab.sym)
	case lType:
		s.printType(lab.sym)
	case lBox:
		s.edge(lab.node, pm.P)
	case lFunc, lMethod, lIMethod, lMade, lDict, lStr, lTopStr:
	default:
		s.addLabel(pm.Pf, l)
	}
}

// printType gives P what fmt reads in a value of type t: its exported
// fields, its elements and what it points to, and calls the methods of
// printSigs of t.
func (s *flowSolver) printType(t loader.Sym) {
	pm := s.pm
	if t == 0 || pm.printed[t] {
		return
	}
	pm.printed[t] = true
	if s.reflHandle(t) {
		s.addLabel(pm.Pf, s.typeLabel(t))
		return
	}
	for _, md := range s.methodsOf(t) {
		if sig, ok := printSigs[s.nameStr[md.name]]; ok && md.ifn != 0 && s.ldr.SymName(md.mtyp) == sig {
			s.valCallFn(pm.pc, md.ifn, s.recvOf(pm.P, t))
		}
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	switch s.kind(t) {
	case abi.Struct:
		key := s.typeKey(t)
		for i := range decodetypeStructFieldCount(ldr, arch, t) {
			if exported(decodetypeStructFieldName(ldr, arch, t, i)) {
				s.edge(s.field(key, int32(i)), pm.P)
				s.printVal(decodetypeStructFieldType(s.ctxt, arch, t, i))
			}
		}
	case abi.Slice, abi.Array, abi.Pointer:
		s.printVal(s.elemOf(t))
	case abi.Map:
		s.printVal(s.keyOf(t))
		s.printVal(s.elemOf(t))
	}
}

// printVal gives P a value of type t.
func (s *flowSolver) printVal(t loader.Sym) {
	if k := s.kind(t); k != abi.Invalid && k != abi.Interface {
		s.addLabel(s.pm.P, s.typeLabel(t))
	}
}
