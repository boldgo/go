// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
	"internal/abi"
	"slices"
	"strings"
)

// The solver does not analyze text/template's evaluator. Everything an
// execution is given meets in its reflect.Values, and from there in the
// helpers it shares with fmt, so that every template would seem to reach
// whatever any of them does. The solver models an execution instead.
//
// T holds the values templates can pass around: the data executions are
// given, what they read through it, what the funcs and methods they call
// give, and the strings of their texts. F holds what they can call: the
// funcs Funcs adds (html/template's escapers among them), the builtins
// that run code, and the funcs T holds. A call gets its args from T and
// gives T its results, but for the error of a (value, error) call, which
// stops the execution: that goes to E, and from there into the ExecError
// the execution returns, as the writer's errors go to W. What templates
// print, by the builtins or by the text, is P: see tmplPrint.
//
// The fields templates read and the methods they call are those of the
// names their texts look up, or for the sets whose texts are not known,
// the exported ones of the types those sets see: reflectNames and
// reflectTypes add them as the names and the closure grow.
type tmplModel struct {
	T, F, E, W int32
	P, Pf      int32 // what templates print, and of it what fmt.Fprint prints
	vc, pc     *valCall
	types      map[loader.Sym]bool // the types whose fields T has
	printed    map[loader.Sym]bool // the types whose fields P has
	recvs      map[[2]int32]int32  // by node and type, what of the node a method of the type gets
	why        string              // what the model cannot follow
}

// tmplEvalFuncs are the functions of text/template, besides the methods
// of state and execute, that only the evaluator calls.
var tmplEvalFuncs = map[string]bool{
	"isMissing": true, "errRecover": true, "isTrue": true, "canBeNil": true,
	"indirect": true, "indirectInterface": true, "printableValue": true,
	"findFunction": true, "prepareArg": true, "indexArg": true, "index": true,
	"slice": true, "length": true, "emptyCall": true, "call": true, "safeCall": true,
	"unwrapArg": true, "unwrapArgs": true, "truth": true, "and": true, "or": true,
	"not": true, "basicKind": true, "isNil": true, "canCompare": true,
	"eq": true, "ne": true, "lt": true, "le": true, "gt": true, "ge": true,
}

// tmplEval reports whether the function named name is text/template's
// evaluator, which the model stands for.
func tmplEval(name string) bool {
	rest, ok := strings.CutPrefix(name, "text/template.")
	if !ok {
		return false
	}
	return strings.HasPrefix(rest, "(*state).") || rest == "(*Template).execute" || tmplEvalFuncs[rest]
}

// tmplExecute models (*Template).execute, f, whose nodes node gives: its
// data reaches T, and it returns what an execution can.
func (s *flowSolver) tmplExecute(f *flowFunc, node func(int64) int32) {
	m := s.tmplModel(f.sym)
	if f.sum.NParam != 4 || f.sum.NResult != 1 {
		m.why = "an execute of an unknown shape"
		return
	}
	s.edge(node(2), m.T)
	res := node(3)
	s.edge(m.W, res)
	ldr := s.ldr
	anys := ldr.Lookup("type:[]interface {}", 0)
	slice := func(of int32) int32 {
		n := s.newNode()
		o := s.label(flabel{kind: lObj, sym: anys, node: n})
		s.addLabel(n, o)
		s.edge(of, s.part(o, flowsum.PartElem))
		return n
	}
	fprint := ldr.Lookup("fmt.Fprint", abiInternalVer)
	errorf := ldr.Lookup("fmt.Errorf", abiInternalVer)
	et := ldr.Lookup("type:text/template.ExecError", 0)
	if fprint == 0 || errorf == 0 || et == 0 {
		m.why = "no fmt.Fprint, fmt.Errorf or ExecError"
		return
	}
	d := s.site([]int32{node(1), slice(m.Pf)}, []int32{-1, m.W}, -1, false, f.sym)
	s.call(d, fprint, -1)

	// What fails is an ExecError, whose Err fmt.Errorf makes of the
	// errors of its calls.
	s.addLabel(res, s.typeLabel(et))
	format := s.newNode()
	s.addLabel(format, s.topStr)
	wrapped := s.newNode()
	d = s.site([]int32{format, slice(m.E)}, []int32{wrapped}, -1, false, f.sym)
	s.call(d, errorf, -1)
	for i := range decodetypeStructFieldCount(ldr, s.ctxt.Arch, et) {
		if decodetypeStructFieldName(ldr, s.ctxt.Arch, et, i) == "Err" {
			s.edge(wrapped, s.field(s.typeKey(et), int32(i)))
		}
	}
}

// tmplModel returns the model, made the first time with caller, the
// function of text/template that executes, as the caller of its calls.
func (s *flowSolver) tmplModel(caller loader.Sym) *tmplModel {
	if s.tm != nil {
		return s.tm
	}
	m := &tmplModel{T: s.newNode(), F: s.newNode(), E: s.newNode(), W: s.newNode(), P: s.newNode(), Pf: s.newNode(),
		types: map[loader.Sym]bool{}, printed: map[loader.Sym]bool{}, recvs: map[[2]int32]int32{}}
	s.tm = m
	m.vc = &valCall{i: int32(len(s.valCalls)), c: s.site(nil, nil, -1, false, caller), in: m.T, out: m.T, tmpl: true, ysite: -1, sites: map[[5]int32]int32{}}
	s.valCalls = append(s.valCalls, m.vc)
	// Format is given the printer.
	pp := s.newNode()
	if t := s.ldr.Lookup("type:*fmt.pp", 0); t != 0 {
		s.addLabel(pp, s.typeLabel(t))
	}
	m.pc = &valCall{i: int32(len(s.valCalls)), c: s.site(nil, nil, -1, false, caller), in: pp, out: s.newNode(), ysite: -1, sites: map[[5]int32]int32{}}
	s.valCalls = append(s.valCalls, m.pc)
	s.edge(m.T, m.P)
	s.addCons(m.P, fcons{kind: cPrint})
	s.addCons(m.F, fcons{kind: cValCall, a: m.vc.i, b: -1, t: -1})
	s.addLabel(m.T, s.topStr)
	s.addCons(m.T, fcons{kind: cTmpl})
	// A call that panics with an error fails with it.
	if s.errorT != 0 {
		s.addCons(s.panics, fcons{kind: cAssert, a: m.E, b: int32(s.errorT)})
	}
	// The funcs Funcs adds are Values in the maps of common's execFuncs.
	funcs := false
	if t := s.ldr.Lookup("type:text/template.common", 0); t != 0 {
		for i := range decodetypeStructFieldCount(s.ldr, s.ctxt.Arch, t) {
			if decodetypeStructFieldName(s.ldr, s.ctxt.Arch, t, i) == "execFuncs" {
				s.addCons(s.field(s.typeKey(t), int32(i)), fcons{kind: cLoad, a: m.F, b: flowsum.PartVal, t: -1})
				funcs = true
			}
		}
	}
	if !funcs {
		m.why = "no execFuncs in text/template.common"
	}
	// The builtins print, or give back what T holds, or call the funcs
	// it holds.
	return m
}

// tmplLabel handles label l reaching T.
func (s *flowSolver) tmplLabel(l int32) {
	m := s.tm
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		for p := int32(0); p < 3; p++ {
			if s.partName(lab.sym, p) != noPart {
				s.edge(s.part(l, int(p)), m.T)
			}
		}
		s.tmplType(lab.sym)
	case lType:
		s.tmplType(lab.sym)
	case lBox:
		s.edge(lab.node, m.T)
	case lFunc, lMethod, lIMethod, lMade:
		s.addLabel(m.F, l)
	}
}

// tmplType gives T what a template can read in a value of type t: its
// elements, and the fields and methods of the names the texts look up.
func (s *flowSolver) tmplType(t loader.Sym) {
	m := s.tm
	if t == 0 || m.types[t] {
		return
	}
	m.types[t] = true
	if s.reflNames != nil {
		s.tmplMethods(t, nil, false)
	}
	if s.reflHandle(t) {
		// Reflection's own: what its fields lead to is not code's.
		return
	}
	s.tmplFields(t, nil, false)
	switch s.kind(t) {
	case abi.Slice, abi.Array:
		s.tmplVal(s.elemOf(t), true)
	case abi.Chan, abi.Pointer:
		s.tmplVal(s.elemOf(t), false)
	case abi.Map:
		s.tmplVal(s.keyOf(t), false)
		s.tmplVal(s.elemOf(t), false)
	}
}

// tmplVal gives T a value of type t: one of an interface type is of the
// types its labels have. With addr, it is addressable, and its methods
// with a pointer receiver can be called too.
func (s *flowSolver) tmplVal(t loader.Sym, addr bool) {
	m := s.tm
	switch s.kind(t) {
	case abi.Invalid, abi.Interface:
	case abi.Pointer:
		s.addLabel(m.T, s.typeLabel(t))
	default:
		s.addLabel(m.T, s.typeLabel(t))
		if p := s.ptrTo(t); addr && p != 0 {
			s.addLabel(m.T, s.typeLabel(p))
		}
	}
}

// tmplFields gives T the fields of struct type t of the names in names,
// or in s.reflNames if names is nil, or with all, every exported one.
// What an embedded field promotes, templates read through its type.
func (s *flowSolver) tmplFields(t loader.Sym, names []int32, all bool) {
	if s.kind(t) != abi.Struct {
		return
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	key := s.typeKey(t)
	for i := range decodetypeStructFieldCount(ldr, arch, t) {
		ft := decodetypeStructFieldType(s.ctxt, arch, t, i)
		if decodetypeStructFieldEmbedded(ldr, arch, t, i) {
			s.tmplVal(ft, true)
		}
		name := decodetypeStructFieldName(ldr, arch, t, i)
		if !exported(name) {
			continue
		}
		id := s.intern(name)
		ok := all || s.reflNames[id]
		if names != nil {
			ok = slices.Contains(names, id)
		}
		if ok {
			s.edge(s.field(key, int32(i)), s.tm.T)
			s.tmplVal(ft, true)
		}
	}
}

// tmplMethods makes templates call the methods of t named in names, or in
// s.reflNames if names is nil, or with all, every exported one.
func (s *flowSolver) tmplMethods(t loader.Sym, names []int32, all bool) {
	for _, md := range s.methodsOf(t) {
		ok := all || s.reflNames[md.name]
		if names != nil {
			ok = slices.Contains(names, md.name)
		}
		if md.ifn != 0 && ok && exported(s.nameStr[md.name]) {
			s.valCallFn(s.tm.vc, md.ifn, s.tmplRecv(s.tm.T, t))
		}
	}
}

// tmplRecv returns the node of what of node n a method of type t gets.
func (s *flowSolver) tmplRecv(n int32, t loader.Sym) int32 {
	m := s.tm
	k := [2]int32{n, int32(t)}
	if r, ok := m.recvs[k]; ok {
		return r
	}
	r := s.newNode()
	m.recvs[k] = r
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

// tmplPrint handles label l reaching P. fmt reads what it prints, and
// calls the methods of printSigs of what it reads, but for what it reads
// through an unexported field. What the model does not follow, fmt.Fprint
// prints.
func (s *flowSolver) tmplPrint(l int32) {
	m := s.tm
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		for p := int32(0); p < 3; p++ {
			if s.partName(lab.sym, p) != noPart {
				s.edge(s.part(l, int(p)), m.P)
			}
		}
		s.printType(lab.sym)
	case lType:
		s.printType(lab.sym)
	case lBox:
		s.edge(lab.node, m.P)
	case lFunc, lMethod, lIMethod, lMade, lDict, lStr, lTopStr:
	default:
		s.addLabel(m.Pf, l)
	}
}

// printType gives P what fmt reads in a value of type t: its exported
// fields, its elements and what it points to, and calls the methods of
// printSigs of t.
func (s *flowSolver) printType(t loader.Sym) {
	m := s.tm
	if t == 0 || m.printed[t] {
		return
	}
	m.printed[t] = true
	if s.reflHandle(t) {
		s.addLabel(m.Pf, s.typeLabel(t))
		return
	}
	for _, md := range s.methodsOf(t) {
		if sig, ok := printSigs[s.nameStr[md.name]]; ok && md.ifn != 0 && s.ldr.SymName(md.mtyp) == sig {
			s.valCallFn(m.pc, md.ifn, s.tmplRecv(m.P, t))
		}
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	switch s.kind(t) {
	case abi.Struct:
		key := s.typeKey(t)
		for i := range decodetypeStructFieldCount(ldr, arch, t) {
			if exported(decodetypeStructFieldName(ldr, arch, t, i)) {
				s.edge(s.field(key, int32(i)), m.P)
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
		s.addLabel(s.tm.P, s.typeLabel(t))
	}
}
