// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
	"internal/abi"
	"maps"
	"slices"
	"strings"
)

// The solver does not analyze text/template's evaluator. Everything an
// execution is given meets in its reflect.Values, and from there in the
// helpers it shares with fmt, so that every template would seem to reach
// whatever any of them does. The solver models an execution instead.
//
// Each set of templates has a T and an F. T holds the values its
// templates can pass around: the data the calls that execute them give,
// what they read through it, what the funcs and methods they call give,
// and the strings of their texts. F holds what they can call: the funcs
// Funcs adds to the set (to one of html/template, its escapers too) and
// the funcs T holds. What a call gives a template of a set that is not
// known goes to every set. A call gets its args from T and gives T its
// results, but for the error of a (value, error) call, which stops the
// execution: that goes to E, and from there into the ExecError the
// execution returns, as the writer's errors go to W. What templates
// print, by the builtins or by the text, is P: see tmplPrint.
//
// The fields templates read and the methods they call are those of the
// names their texts look up, or for the sets whose texts are not known,
// the exported ones of the types those sets see: reflectNames and tmplAll
// add them as the names and the closure grow.
type tmplModel struct {
	E, W    int32
	P, Pf   int32 // what templates print, and of it what fmt.Fprint prints
	pc      *valCall
	caller  loader.Sym
	sets    []*tmplSet
	setOf   map[int32]*tmplSet  // by set label, with -1 for a set that is not known
	printed map[loader.Sym]bool // the types whose fields P has
	recvs   map[[2]int32]int32  // by node and type, what of the node a method of the type gets
	unset   map[int]bool        // the tmplCalls whose receivers tmplUnset found with no set
	why     string              // what the model cannot follow
}

type tmplSet struct {
	i     int32
	T, F  int32
	vc    *valCall
	types map[loader.Sym]bool // the types whose fields T has
	all   map[loader.Sym]bool // the types whose exported fields and methods T has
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

// tmplExecute models (*Template).execute, f, whose nodes node gives: it
// returns what an execution can.
func (s *flowSolver) tmplExecute(f *flowFunc, node func(int64) int32) {
	m := s.tmplModel(f.sym)
	if f.sum.NParam != 4 || f.sum.NResult != 1 {
		m.why = "an execute of an unknown shape"
		return
	}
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
	m := &tmplModel{E: s.newNode(), W: s.newNode(), P: s.newNode(), Pf: s.newNode(), caller: caller,
		setOf: map[int32]*tmplSet{}, printed: map[loader.Sym]bool{}, recvs: map[[2]int32]int32{}, unset: map[int]bool{}}
	s.tm = m
	// Format is given the printer.
	pp := s.newNode()
	if t := s.ldr.Lookup("type:*fmt.pp", 0); t != 0 {
		s.addLabel(pp, s.typeLabel(t))
	}
	m.pc = &valCall{i: int32(len(s.valCalls)), c: s.site(nil, nil, -1, false, caller), in: pp, out: s.newNode(), ysite: -1, sites: map[[5]int32]int32{}}
	s.valCalls = append(s.valCalls, m.pc)
	s.addCons(m.P, fcons{kind: cPrint})
	// A call that panics with an error fails with it.
	if s.errorT != 0 {
		s.addCons(s.panics, fcons{kind: cAssert, a: m.E, b: int32(s.errorT)})
	}
	s.tmplSet(-1)
	for _, tc := range s.tmplCalls {
		s.tmplCall(tc)
	}
	return m
}

// tmplSet returns the model of the set of label l, or with l -1, of a set
// that is not known.
func (s *flowSolver) tmplSet(l int32) *tmplSet {
	m := s.tm
	if st := m.setOf[l]; st != nil {
		return st
	}
	st := &tmplSet{i: int32(len(m.sets)), T: s.newNode(), F: s.newNode(), types: map[loader.Sym]bool{}, all: map[loader.Sym]bool{}}
	m.sets = append(m.sets, st)
	m.setOf[l] = st
	st.vc = &valCall{i: int32(len(s.valCalls)), c: s.site(nil, nil, -1, false, m.caller), in: st.T, out: st.T, tmpl: true, ysite: -1, sites: map[[5]int32]int32{}}
	s.valCalls = append(s.valCalls, st.vc)
	s.addCons(st.F, fcons{kind: cValCall, a: st.vc.i, b: -1, t: -1})
	s.addLabel(st.T, s.topStr)
	s.addCons(st.T, fcons{kind: cTmpl, a: st.i})
	s.edge(st.T, m.P)
	if l < 0 {
		return st
	}
	u := m.setOf[-1]
	s.edge(u.T, st.T)
	s.edge(u.F, st.F)
	if g := s.ldr.Lookup("html/template.funcMap", 0); g != 0 && s.tmplHTML[s.labels[l].node] {
		s.addCons(s.global(g), fcons{kind: cLoad, a: st.F, b: flowsum.PartVal, t: -1})
	}
	return st
}

// tmplCall models the call tc if it executes its receiver, a template,
// or adds funcs to its set.
func (s *flowSolver) tmplCall(tc tmplCall) {
	if c, ok := s.tmplSetCons(tc); ok {
		s.addCons(tc.args[0], c)
	}
}

// tmplSetCons returns the constraint on the receiver of tc if tc executes
// it or adds funcs to its set.
func (s *flowSolver) tmplSetCons(tc tmplCall) (fcons, bool) {
	if s.tm == nil || len(tc.args) == 0 || tc.args[0] < 0 {
		return fcons{}, false
	}
	a, funcs := int32(-1), int32(0)
	switch s.tmplAPIOf(tc.callee) {
	case "(*Template).Execute", "(*Template).ExecuteTemplate":
		a = tc.args[len(tc.args)-1]
	case "(*Template).Funcs":
		if len(tc.args) > 1 {
			a, funcs = tc.args[1], 1
		}
	}
	return fcons{kind: cTmplSet, a: a, b: funcs}, a >= 0
}

// tmplUnset gives the set that is not known what the calls on templates
// with no set label give, as templates counts those of that set. It
// reports whether that adds any.
func (s *flowSolver) tmplUnset() bool {
	added := false
	for i, tc := range s.tmplCalls {
		c, ok := s.tmplSetCons(tc)
		if !ok || s.tm.unset[i] || slices.ContainsFunc(s.labelsOf(s.find(tc.args[0])), func(l int32) bool { return s.labels[l].kind == lTmpl }) {
			continue
		}
		s.tm.unset[i] = true
		s.tmplSetLabel(c, s.top)
		added = true
	}
	return added
}

// tmplSetLabel handles label l reaching the receiver of a call that
// executes it with the data at c.a, or with c.b 1, adds the FuncMap at
// c.a to its set.
func (s *flowSolver) tmplSetLabel(c fcons, l int32) {
	k := int32(-1)
	switch lab := s.labels[l]; lab.kind {
	case lTmpl:
		k = l
	case lTop, lR, lRA:
	case lType:
		if n := typeName(s.ldr, lab.sym); n != "*text/template.Template" && n != "*html/template.Template" {
			return
		}
	default:
		return
	}
	st := s.tmplSet(k)
	if c.b == 0 {
		s.edge(c.a, st.T)
	} else {
		s.addCons(c.a, fcons{kind: cLoad, a: st.F, b: flowsum.PartVal, t: -1})
	}
}

// tmplLabel handles label l reaching the T of st.
func (s *flowSolver) tmplLabel(st *tmplSet, l int32) {
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		for p := int32(0); p < 3; p++ {
			if s.partName(lab.sym, p) != noPart {
				s.edge(s.part(l, int(p)), st.T)
			}
		}
		s.tmplType(st, lab.sym)
	case lType:
		s.tmplType(st, lab.sym)
	case lBox:
		s.edge(lab.node, st.T)
	case lFunc, lMethod, lIMethod, lMade:
		s.addLabel(st.F, l)
	}
}

// tmplType gives T what a template can read in a value of type t: its
// elements, and the fields and methods of the names the texts look up.
func (s *flowSolver) tmplType(st *tmplSet, t loader.Sym) {
	if t == 0 || st.types[t] {
		return
	}
	st.types[t] = true
	if s.reflNames != nil {
		s.tmplMethods(st, t, nil, false)
	}
	if s.reflHandle(t) {
		// Reflection's own: what its fields lead to is not code's.
		return
	}
	s.tmplFields(st, t, nil, false)
	switch s.kind(t) {
	case abi.Slice, abi.Array:
		s.tmplVal(st, s.elemOf(t), true)
	case abi.Chan, abi.Pointer:
		s.tmplVal(st, s.elemOf(t), false)
	case abi.Map:
		s.tmplVal(st, s.keyOf(t), false)
		s.tmplVal(st, s.elemOf(t), false)
	}
}

// tmplVal gives T a value of type t: one of an interface type is of the
// types its labels have. With addr, it is addressable, and its methods
// with a pointer receiver can be called too.
func (s *flowSolver) tmplVal(st *tmplSet, t loader.Sym, addr bool) {
	switch s.kind(t) {
	case abi.Invalid, abi.Interface:
	case abi.Pointer:
		s.addLabel(st.T, s.typeLabel(t))
	default:
		s.addLabel(st.T, s.typeLabel(t))
		if p := s.ptrTo(t); addr && p != 0 {
			s.addLabel(st.T, s.typeLabel(p))
		}
	}
}

// tmplFields gives T the fields of struct type t of the names in names,
// or in s.reflNames if names is nil, or with all, every exported one.
// What an embedded field promotes, templates read through its type.
func (s *flowSolver) tmplFields(st *tmplSet, t loader.Sym, names []int32, all bool) {
	if s.kind(t) != abi.Struct {
		return
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	key := s.typeKey(t)
	for i := range decodetypeStructFieldCount(ldr, arch, t) {
		ft := decodetypeStructFieldType(s.ctxt, arch, t, i)
		if decodetypeStructFieldEmbedded(ldr, arch, t, i) {
			s.tmplVal(st, ft, true)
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
			s.edge(s.field(key, int32(i)), st.T)
			s.tmplVal(st, ft, true)
		}
	}
}

// tmplMethods makes templates call the methods of t named in names, or in
// s.reflNames if names is nil, or with all, every exported one.
func (s *flowSolver) tmplMethods(st *tmplSet, t loader.Sym, names []int32, all bool) {
	for _, md := range s.methodsOf(t) {
		ok := all || s.reflNames[md.name]
		if names != nil {
			ok = slices.Contains(names, md.name)
		}
		if md.ifn != 0 && ok && exported(s.nameStr[md.name]) {
			s.valCallFn(st.vc, md.ifn, s.tmplRecv(st.T, t))
		}
	}
}

// tmplAll lets the templates of each set of types, whose texts are not
// known, call every exported method and read every exported field of the
// types it sees. It reports whether that adds any.
func (s *flowSolver) tmplAll(types map[int32][]loader.Sym) bool {
	if s.tm == nil {
		return false
	}
	added := false
	for _, l := range slices.Sorted(maps.Keys(types)) {
		st := s.tmplSet(l)
		for _, t := range types[l] {
			if st.all[t] {
				continue
			}
			st.all[t] = true
			added = true
			s.tmplMethods(st, t, nil, true)
			u := t
			if s.kind(u) == abi.Pointer {
				u = s.elemOf(u)
			}
			s.tmplFields(st, u, nil, true)
		}
	}
	return added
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
