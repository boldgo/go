// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"strings"

	"cmd/link/internal/loader"
)

// Reflection's API, as code outside the reflect packages calls it.
//
// Outside reflect and internal/reflectlite the summaries track a
// reflect.Value as a handle, and a call of reflect's API, inlined or not,
// as a call of that function. Inside them a Value is reflection's own
// memory, which the summaries do not follow, so such a call is not bound
// to the callee's summary: what its args refer to reaches R, and its
// results are R's.
//
// A Value holds the labels of what it refers to, or of what it was
// derived from: Field, Elem, Index and the like give the labels of their
// receiver, and New and the Make funcs none, as what they make is
// reflection's own. R holds what reflection reads, and only what a Value
// that reaches a call that writes through it refers to reaches W, which
// makes it R's both ways.

// reflOp is what a function of reflect does with its args.
type reflOp uint8

const (
	reflWrite  reflOp = iota // writes through its receiver or first arg
	reflRead                 // reads its args
	reflDerive               // gives a Value derived from its receiver or first arg
	reflNew                  // gives a Value of what it makes
	reflReset                // makes its receiver derived from its arg
	reflAppend               // writes through its first arg and gives a Value derived from it
)

// reflOps are the functions of reflect and internal/reflectlite by what
// they do, by name without the package. Any other writes.
var reflOps = map[string]reflOp{
	"ValueOf": reflDerive, "Indirect": reflDerive, "Append": reflAppend, "AppendSlice": reflAppend,
	"Value.Elem": reflDerive, "Value.Field": reflDerive, "Value.FieldByIndex": reflDerive,
	"Value.FieldByIndexErr": reflDerive, "Value.FieldByName": reflDerive, "Value.FieldByNameFunc": reflDerive,
	"Value.Index": reflDerive, "Value.MapIndex": reflDerive, "Value.Slice": reflDerive, "Value.Slice3": reflDerive,
	"Value.Addr": reflDerive, "Value.Method": reflDerive, "Value.MethodByName": reflDerive,
	"Value.Convert": reflDerive, "Value.MapRange": reflDerive, "Value.Recv": reflDerive, "Value.TryRecv": reflDerive,
	"(*MapIter).Key": reflDerive, "(*MapIter).Value": reflDerive, "(*MapIter).Reset": reflReset,

	"New": reflNew, "Zero": reflNew, "MakeSlice": reflNew, "MakeMap": reflNew, "MakeMapWithSize": reflNew,
	"MakeChan": reflNew, "MakeFunc": reflNew,

	"Value.Interface": reflRead, "Value.Bool": reflRead, "Value.Bytes": reflRead, "Value.Call": reflRead,
	"Value.CallSlice": reflRead, "Value.Cap": reflRead, "Value.Close": reflRead, "Value.Complex": reflRead,
	"Value.Float": reflRead, "Value.Int": reflRead, "Value.Uint": reflRead, "Value.String": reflRead,
	"Value.Len": reflRead, "Value.Kind": reflRead, "Value.Type": reflRead, "Value.IsNil": reflRead,
	"Value.IsValid": reflRead, "Value.IsZero": reflRead, "Value.CanAddr": reflRead, "Value.CanSet": reflRead,
	"Value.CanInterface": reflRead, "Value.CanConvert": reflRead, "Value.CanInt": reflRead,
	"Value.CanUint": reflRead, "Value.CanFloat": reflRead, "Value.CanComplex": reflRead,
	"Value.Comparable": reflRead, "Value.Equal": reflRead, "Value.NumField": reflRead, "Value.NumMethod": reflRead,
	"Value.MapKeys": reflRead, "Value.OverflowInt": reflRead, "Value.OverflowUint": reflRead,
	"Value.OverflowFloat": reflRead, "Value.OverflowComplex": reflRead, "Value.Seq": reflRead, "Value.Seq2": reflRead,
	"(*MapIter).Next": reflRead, "(*ValueError).Error": reflRead,
	"TypeOf": reflRead, "PtrTo": reflRead, "PointerTo": reflRead, "SliceOf": reflRead, "MapOf": reflRead,
	"ChanOf": reflRead, "FuncOf": reflRead, "StructOf": reflRead, "ArrayOf": reflRead, "DeepEqual": reflRead,
	"VisibleFields": reflRead, "Kind.String": reflRead, "ChanDir.String": reflRead,
	"StructTag.Get": reflRead, "StructTag.Lookup": reflRead, "Method.IsExported": reflRead,
	"StructField.IsExported": reflRead,
}

// reflOpOf returns what fn, a function of reflect, does.
func (s *flowSolver) reflOpOf(fn loader.Sym) reflOp {
	name := s.ldr.SymName(fn)
	name = name[len(symPkg(name))+1:]
	if op, ok := reflOps[name]; ok {
		return op
	}
	if strings.HasPrefix(name, "(*rtype).") || strings.HasPrefix(name, "rtype.") || strings.HasPrefix(name, "TypeFor[") {
		return reflRead
	}
	return reflWrite
}

// reflFn reports whether fn is a function of reflect or
// internal/reflectlite.
func (s *flowSolver) reflFn(fn loader.Sym) bool {
	p := symPkg(s.ldr.SymName(fn))
	return p == "reflect" || p == "internal/reflectlite"
}

// reflCall models the call at site c, from outside the reflect packages,
// of fn, a function of reflect. recv, if not -1, is the receiver of a
// method value or an interface call.
func (s *flowSolver) reflCall(c int32, fn loader.Sym, recv int32) {
	key := [3]int32{c, int32(fn), recv}
	if _, ok := s.bound[key]; ok {
		return
	}
	s.bound[key] = struct{}{}
	call := s.calls[c]
	args := call.args
	if recv >= 0 {
		args = append([]int32{recv}, args...)
	}
	for _, a := range args {
		if a >= 0 {
			s.edge(a, s.R)
		}
	}
	src := int32(-1)
	if len(args) > 0 {
		src = args[0]
	}
	op := s.reflOpOf(fn)
	switch {
	case src < 0:
	case op == reflWrite, op == reflAppend:
		s.edge(src, s.W)
	case op == reflReset && len(args) > 1 && args[1] >= 0:
		s.edge(args[1], src)
	}
	for j, r := range call.results {
		switch {
		case r < 0, op == reflNew && j == 0:
		case (op == reflDerive || op == reflAppend) && j == 0:
			if src >= 0 {
				s.edge(src, r)
			}
		default:
			s.addLabel(r, s.rl)
		}
	}
}

// reflKey reports whether the field key k is a struct type of the reflect
// packages: reflect's code fills its fields (a Method's Func, a
// StructField's Type) in ways the summaries do not follow, and reads them
// (a SelectCase's values), so they are R's both ways.
func (s *flowSolver) reflKey(k int32) bool {
	name := s.nameStr[k]
	return strings.HasPrefix(name, "reflect.") || strings.HasPrefix(name, "internal/reflectlite.")
}

// reflInit puts the types of reflect.Type's dynamic values in R: the
// Types reflect's API gives are R's, and their methods are called through
// the interface.
func (s *flowSolver) reflInit() {
	for _, name := range []string{"type:*reflect.rtype", "type:internal/reflectlite.rtype"} {
		if t := s.ldr.Lookup(name, 0); t != 0 {
			s.addLabel(s.R, s.label(flabel{kind: lType, sym: t}))
		}
	}
}
