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
// the execution returns, as the writer's errors go to W. Printing is a
// call of fmt.Fprint with the writer and what T holds.
//
// The fields templates read and the methods they call are those of the
// names their texts look up, or for the sets whose texts are not known,
// the exported ones of the types those sets see: reflectNames and
// reflectTypes add them as the names and the closure grow.
type tmplModel struct {
	T, F, E, W int32
	vc         *valCall
	types      map[loader.Sym]bool  // the types whose fields T has
	recvs      map[loader.Sym]int32 // by type, what of T a method of it gets
	why        string               // what the model cannot follow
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
	d := s.site([]int32{node(1), slice(m.T)}, []int32{-1, m.W}, -1, false, f.sym)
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
	m := &tmplModel{T: s.newNode(), F: s.newNode(), E: s.newNode(), W: s.newNode(), types: map[loader.Sym]bool{}, recvs: map[loader.Sym]int32{}}
	s.tm = m
	m.vc = &valCall{i: int32(len(s.valCalls)), c: s.site(nil, nil, -1, false, caller), in: m.T, out: m.T, tmpl: true, ysite: -1, sites: map[[4]int32]int32{}}
	s.valCalls = append(s.valCalls, m.vc)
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
	// The builtins that run code: printing, and the escapers, which
	// print too. The others give back what T holds, or call the funcs it
	// holds.
	for _, name := range []string{"fmt.Sprint", "fmt.Sprintf", "fmt.Sprintln", "text/template.HTMLEscaper", "text/template.JSEscaper", "text/template.URLQueryEscaper"} {
		if fn := s.ldr.Lookup(name, abiInternalVer); fn != 0 {
			s.addLabel(m.F, s.label(flabel{kind: lFunc, sym: fn}))
		}
	}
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
			s.valCallFn(s.tm.vc, md.ifn, s.tmplRecv(t))
		}
	}
}

// tmplRecv returns the node of what of T a method of type t gets.
func (s *flowSolver) tmplRecv(t loader.Sym) int32 {
	m := s.tm
	if r, ok := m.recvs[t]; ok {
		return r
	}
	r := s.newNode()
	m.recvs[t] = r
	s.addCons(m.T, fcons{kind: cAssert, a: r, b: int32(t)})
	return r
}
