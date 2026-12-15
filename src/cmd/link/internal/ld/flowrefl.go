// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"internal/abi"
	"slices"
	"strings"
	"unicode"

	"cmd/internal/flowsum"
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
// Call and CallSlice call the funcs the Value holds with what the Values
// they are given hold, and give their results. Method and MethodByName
// give the method values of the types of what the Value holds, and Type
// their descriptors. The funcs reflection is given otherwise, by MakeFunc
// and a func's iterator, it calls with args of its own, R's.
//
// A Value holds the labels of what it refers to, or of what it was
// derived from: Field, Elem, Index and the like give the labels of their
// receiver, with lDerived, and lDeref if they go through a pointer, lDeep
// if through more than one. New and the Make funcs give a label of what
// they make, with lNew. R holds what reflection reads. Interface gives
// what a Value holds: its labels, and once one is derived what can be read
// through them, or R's label for those of a type not known (lNew,
// lOpaque).
//
// The calls that write in a function are a wset: what the Values they
// write through refer to, and what that points to, is writable and holds
// what the calls are given; a derived Value given stands for what can be
// read through it. A Value derived through more than one pointer writes
// what the writable memory points to as well. Writing through R or what
// reflection makes, whose type is not known, writes all R holds: those
// wsets give what they are given to wR.

// reflOp is what a function of reflect does with its args.
type reflOp uint8

const (
	reflWrite   reflOp = iota // writes its other args through its receiver or first arg
	reflRead                  // reads its args
	reflOf                    // gives a Value of its arg
	reflDerive                // gives a Value derived from its receiver or first arg
	reflDeref                 // the same, through a pointer
	reflNew                   // gives a Value of what it makes
	reflZero                  // gives a Value of nothing that can be written
	reflReset                 // makes its receiver derived from its arg
	reflAppend                // writes through its first arg and gives a Value derived from it
	reflSetStr                // writes a string through its receiver
	reflSetNum                // writes no pointers through its receiver
	reflSetKey                // writes the key its arg, a MapIter, is at through its receiver
	reflSetElem               // the same, the value
	reflIface                 // gives what its receiver holds
	reflMethod                // gives a method value of what its receiver holds
	reflConv                  // gives a Value derived from its receiver, of what it does not hold
)

// contWrites are the functions of reflect that write into the container
// their first arg refers to, not where it is.
var contWrites = map[string]bool{"Value.SetMapIndex": true, "Value.Send": true, "Value.TrySend": true, "Copy": true}

// reflOps are the functions of reflect and internal/reflectlite by what
// they do, by name without the package. Any other writes. The raw
// pointers a Value gives are read: code that writes through one converts
// it to a typed pointer, which makes its memory unsafe's.
var reflOps = map[string]reflOp{
	"ValueOf": reflOf, "Indirect": reflDeref, "Append": reflAppend, "AppendSlice": reflAppend,
	"Value.Elem": reflDeref, "Value.Field": reflDerive, "Value.FieldByIndex": reflDerive,
	"Value.FieldByIndexErr": reflDerive, "Value.FieldByName": reflDerive, "Value.FieldByNameFunc": reflDerive,
	"Value.Index": reflDeref, "Value.MapIndex": reflDeref, "Value.Slice": reflDeref, "Value.Slice3": reflDeref,
	"Value.Addr": reflDerive, "Value.Method": reflMethod, "Value.MethodByName": reflMethod,
	"Value.Convert": reflConv, "Value.MapRange": reflDerive, "Value.Recv": reflDeref, "Value.TryRecv": reflDeref,
	"(*MapIter).Key": reflDeref, "(*MapIter).Value": reflDeref, "(*MapIter).Reset": reflReset,

	"New": reflNew, "Zero": reflZero, "MakeSlice": reflNew, "MakeMap": reflNew, "MakeMapWithSize": reflNew,
	"MakeChan": reflNew, "MakeFunc": reflZero,

	"Value.SetString": reflSetStr, "Value.SetInt": reflSetNum, "Value.SetUint": reflSetNum,
	"Value.SetFloat": reflSetNum, "Value.SetComplex": reflSetNum, "Value.SetBool": reflSetNum,
	"Value.SetLen": reflSetNum, "Value.SetCap": reflSetNum, "Value.SetZero": reflSetNum,
	"Value.Clear": reflSetNum, "Value.Grow": reflSetNum,
	"Value.SetIterKey": reflSetKey, "Value.SetIterValue": reflSetElem,

	"Value.Interface": reflIface, "Value.Bool": reflRead, "Value.Bytes": reflRead, "Value.Call": reflRead,
	"Value.CallSlice": reflRead, "Value.Cap": reflRead, "Value.Close": reflRead, "Value.Complex": reflRead,
	"Value.Float": reflRead, "Value.Int": reflRead, "Value.Uint": reflRead, "Value.String": reflRead,
	"Value.Len": reflRead, "Value.Kind": reflRead, "Value.Type": reflRead, "Value.IsNil": reflRead,
	"Value.IsValid": reflRead, "Value.IsZero": reflRead, "Value.CanAddr": reflRead, "Value.CanSet": reflRead,
	"Value.CanInterface": reflRead, "Value.CanConvert": reflRead, "Value.CanInt": reflRead,
	"Value.CanUint": reflRead, "Value.CanFloat": reflRead, "Value.CanComplex": reflRead,
	"Value.Comparable": reflRead, "Value.Equal": reflRead, "Value.NumField": reflRead, "Value.NumMethod": reflRead,
	"Value.MapKeys": reflRead, "Value.OverflowInt": reflRead, "Value.OverflowUint": reflRead,
	"Value.OverflowFloat": reflRead, "Value.OverflowComplex": reflRead, "Value.Seq": reflRead, "Value.Seq2": reflRead,
	"Value.Fields": reflRead, "Value.Methods": reflRead,
	"(*MapIter).Next": reflRead, "(*ValueError).Error": reflRead,
	"Value.Pointer": reflRead, "Value.UnsafePointer": reflRead, "Value.UnsafeAddr": reflRead,
	"Value.InterfaceData": reflRead,
	"TypeOf":              reflRead, "PtrTo": reflRead, "PointerTo": reflRead, "SliceOf": reflRead, "MapOf": reflRead,
	"ChanOf": reflRead, "FuncOf": reflRead, "StructOf": reflRead, "ArrayOf": reflRead, "DeepEqual": reflRead,
	"VisibleFields": reflRead, "Kind.String": reflRead, "ChanDir.String": reflRead,
	"StructTag.Get": reflRead, "StructTag.Lookup": reflRead, "Method.IsExported": reflRead,
	"StructField.IsExported": reflRead,
}

// reflName returns the name of fn, a function of reflect, without the
// package.
func (s *flowSolver) reflName(fn loader.Sym) string {
	name := s.ldr.SymName(fn)
	name = name[len(symPkg(name))+1:]
	// The wrapper of a method promoted from an embedded field of reflect's
	// type: reflect..embed.1.0.reflect.Value.String.
	for _, p := range []string{"reflect.", "internal/reflectlite."} {
		if i := strings.LastIndex(name, p); i >= 0 {
			name = name[i+len(p):]
		}
	}
	return name
}

// reflOpOf returns what fn, a function of reflect, does.
func (s *flowSolver) reflOpOf(fn loader.Sym) reflOp {
	name := s.reflName(fn)
	if op, ok := reflOps[name]; ok {
		return op
	}
	// The wrapper of a method of a value through a pointer.
	if r, ok := strings.CutPrefix(name, "(*"); ok {
		if t, m, ok := strings.Cut(r, ")."); ok {
			if op, ok := reflOps[t+"."+m]; ok {
				return op
			}
		}
	}
	if strings.HasPrefix(name, "TypeFor[") || strings.HasPrefix(name, "TypeAssert[") {
		return reflRead
	}
	// The methods of reflect's own types, those of Types among them,
	// read.
	if r := strings.TrimPrefix(name, "(*"); r != "" && unicode.IsLower(rune(r[0])) && strings.Contains(r, ".") {
		return reflRead
	}
	// reflect's closures, the hash and equal funcs of the types it makes
	// and its iterators, read their args; Swapper's writes what Swapper
	// was given.
	if strings.Contains(name, ".func") {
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
	if recv >= 0 {
		// The receivers of a site are one: the model of a call of
		// Method gives method values with a receiver of their own, and
		// one for each would make calls without end.
		k := [2]int32{c, int32(fn)}
		r, ok := s.reflRecv[k]
		if !ok {
			if s.reflRecv == nil {
				s.reflRecv = map[[2]int32]int32{}
			}
			r = s.newNode()
			s.reflRecv[k] = r
		}
		s.edge(recv, r)
		recv = r
	}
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
	vop := s.valCallOp(fn)
	for i, a := range args {
		// Call and CallSlice keep none of what they are given: they
		// pass the Values on.
		if a >= 0 && vop != vcCall && vop != vcCallSlice && !s.typeArg(fn, i) {
			s.edge(a, s.O)
		}
	}
	src := int32(-1)
	if len(args) > 0 {
		src = args[0]
	}
	if src >= 0 && s.isCallSlice(fn) {
		s.addCons(src, fcons{kind: cCallSlice})
	}
	op := s.reflOpOf(fn)
	switch op {
	case reflWrite, reflAppend, reflSetStr, reflSetNum, reflSetKey, reflSetElem:
		if src < 0 {
			break
		}
		w := s.wsetFor(call.caller)
		s.edge(src, w.w)
		if op == reflAppend || contWrites[s.reflName(fn)] {
			// It writes into the container the Value refers to: of a
			// pointer that stands for what it points to, what that holds.
			s.addCons(src, fcons{kind: cUnbox, a: w.w})
		}
		s.writers = append(s.writers, [2]int32{src, int32(fn)})
		switch op {
		case reflSetStr:
			s.addLabel(w.c, s.topStr)
		case reflSetNum:
		case reflSetKey, reflSetElem:
			p := int32(flowsum.PartKey)
			if op == reflSetElem {
				p = flowsum.PartVal
			}
			if len(args) > 1 && args[1] >= 0 {
				s.addCons(args[1], fcons{kind: cLoad, a: w.c, b: p, t: -1})
			}
		default:
			for _, a := range args[1:] {
				if a >= 0 {
					s.edge(a, s.vals(w))
				}
			}
		}
	case reflReset:
		if src >= 0 && len(args) > 1 && args[1] >= 0 {
			s.edge(args[1], src)
		}
	}
	assert := strings.Contains(s.ldr.SymName(fn), ".TypeAssert[") && len(args) > 1 && args[0] >= 0 && args[1] >= 0
	called := s.callVal(c, fn, vop, args, call.results)
	keys := strings.HasSuffix(s.ldr.SymName(fn), "Value.MapKeys")
	for j, r := range call.results {
		if j == 0 && !called && r < 0 {
			// Of what does not give its result: a hub's descriptors,
			// admitted types.
			s.descCall(c, fn, args, r)
		}
		if r < 0 || j == 0 && (called || s.descCall(c, fn, args, r)) {
			continue
		}
		switch iters := s.iterClosures(fn); {
		case j == 0 && len(iters) > 0:
			// An iterator is one of reflection's closures, which calls
			// the funcs it is given.
			for _, it := range iters {
				s.addLabel(r, s.label(flabel{kind: lFunc, sym: it}))
			}
		case j == 0 && keys && src >= 0:
			// Values of the keys of the map the Value refers to.
			o, e := s.valueSlice(c)
			s.addLabel(r, o)
			s.edge(src, e)
			s.addLabel(e, s.derivedL)
			s.addLabel(e, s.derefL)
			s.addCons(src, fcons{kind: cDeref, a: e})
		case j == 0 && assert:
			// What the Value holds that passes an assertion to the type
			// the dictionary gives.
			v := s.newNode()
			if t := s.ldr.SymName(fn); strings.Contains(t, ".TypeAssert[func(") || strings.Contains(t, ".TypeAssert[go.shape.func(") {
				s.ifaceReadFn(args[1], v)
			} else {
				s.ifaceRead(args[1], v)
			}
			s.addCons(args[0], fcons{kind: cReflAssert, a: r, b: v})
		case j > 0 || op == reflRead || op == reflWrite || op == reflSetStr || op == reflSetNum || op == reflSetKey || op == reflSetElem || op == reflReset:
			s.reflResult(fn, j, r, args)
		case op == reflZero && s.reflName(fn) == "Zero" && len(args) > 0 && args[0] >= 0 && s.rtypes[0] != 0:
			// Of the type its Type describes.
			s.addCons(args[0], fcons{kind: cDesc, a: r, b: dZero})
		case op == reflZero:
			s.addLabel(r, s.opaqueL)
		case op == reflIface && src >= 0:
			s.ifaceRead(src, r)
		case op == reflIface:
			s.addLabel(r, s.rl)
		case op == reflNew:
			s.addLabel(r, s.newL)
			s.addLabel(r, s.freshLabel(c, fn))
		case src < 0:
		case op == reflOf:
			s.edge(src, r)
		case op == reflMethod:
			name := int32(-1)
			if strings.HasSuffix(s.ldr.SymName(fn), "MethodByName") {
				name = s.newNode()
				if len(args) > 1 && args[1] >= 0 {
					name = args[1]
				}
			}
			s.methodCall(src, name, r)
		case op == reflDeref:
			s.edge(src, r)
			s.addLabel(r, s.derivedL)
			s.addLabel(r, s.derefL)
			s.addCons(src, fcons{kind: cDeref, a: r})
		default:
			s.edge(src, r)
			s.addLabel(r, s.derivedL)
		}
		if op == reflConv {
			// What it holds is of the type its Type describes, as
			// Zero's is.
			if j == 0 && len(args) > 1 && args[1] >= 0 && s.rtypes[0] != 0 {
				s.addCons(args[1], fcons{kind: cDesc, a: r, b: dZero})
			} else {
				s.addLabel(r, s.opaqueL)
			}
		}
	}
}

// typeArgs gives, of the functions of reflect, the args that are Types,
// counting a receiver: descriptors, which the model of the call reads,
// as TypeOf reads only the type of its arg. Reflection does not hand
// them to code, so they are not R's.
var typeArgs = map[string][]int{
	"TypeOf":              {0},
	"New":                 {0},
	"NewAt":               {0},
	"Zero":                {0},
	"PtrTo":               {0},
	"PointerTo":           {0},
	"SliceOf":             {0},
	"MapOf":               {0, 1},
	"ArrayOf":             {1},
	"ChanOf":              {1},
	"MakeSlice":           {0},
	"MakeMap":             {0},
	"MakeMapWithSize":     {0},
	"MakeChan":            {0},
	"MakeFunc":            {0},
	"Value.Convert":       {1},
	"Value.CanConvert":    {1},
	"rtype.AssignableTo":  {0, 1},
	"rtype.Implements":    {0, 1},
	"rtype.ConvertibleTo": {0, 1},
}

// typeArg reports whether arg i of fn, a function of reflect, counting a
// receiver, is a Type: one of typeArgs, or the receiver of a method of a
// descriptor type.
func (s *flowSolver) typeArg(fn loader.Sym, i int) bool {
	name := s.reflName(fn)
	if m, ok := strings.CutPrefix(name, "(*"); ok {
		name = strings.Replace(m, ").", ".", 1)
	}
	if slices.Contains(typeArgs[name], i) {
		return true
	}
	return i == 0 && strings.HasPrefix(name, "rtype.")
}

// madeErrs gives, of the functions of reflect that return an error, the
// result that is: errors.New's, of no value they are given.
var madeErrs = map[string]int{"Value.FieldByIndexErr": 1}

// reflResult gives r, result j of fn, a function of reflect given args,
// what of R its type can hold: any string for a string, nothing for a
// value without pointers, for a Type the type of reflection's
// descriptors, the only one that implements it, and else R's label, which
// what it is given is then in unless it only reads that.
func (s *flowSolver) reflResult(fn loader.Sym, j int, r int32, args []int32) {
	name := s.reflName(fn)
	if m, ok := strings.CutPrefix(name, "(*"); ok {
		name = strings.Replace(m, ").", ".", 1)
	}
	if e, ok := madeErrs[name]; ok && j == e {
		if t := s.ldr.Lookup("type:*errors.errorString", 0); t != 0 {
			s.addLabel(r, s.label(flabel{kind: lType, sym: t}))
			return
		}
	}
	cl := uint8(flowsum.ResAny)
	if f := s.fn(fn); f != nil && j < len(f.sum.Results) {
		cl = f.sum.Results[j]
	} else if strings.HasPrefix(name, "TypeFor[") {
		// An instance inlined everywhere has no summary.
		cl = flowsum.ResReflType
	}
	switch cl {
	case flowsum.ResString:
		s.addLabel(r, s.topStr)
	case flowsum.ResNone:
	case flowsum.ResReflType:
		name := "type:*reflect.rtype"
		if symPkg(s.ldr.SymName(fn)) == "internal/reflectlite" {
			name = "type:internal/reflectlite.rtype"
		}
		if t := s.ldr.Lookup(name, 0); t != 0 {
			s.addLabel(r, s.label(flabel{kind: lType, sym: t}))
		} else {
			s.addLabel(r, s.rl)
		}
	default:
		// What only reads its args gives what describes types or what
		// it made.
		to := s.R
		if s.reflOpOf(fn) == reflRead {
			to = s.O
		}
		for _, a := range args {
			if a >= 0 {
				s.edge(a, to)
			}
		}
		if l := s.typedRl(s.resultType(fn, j)); l >= 0 {
			s.addLabel(r, l)
		}
	}
}

// resultType returns the type of result j of fn, or 0 if it is not known.
func (s *flowSolver) resultType(fn loader.Sym, j int) loader.Sym {
	t, ok := s.funcType[fn]
	if !ok {
		t = s.mtypOf[fn]
	}
	if t == 0 || s.kind(t) != abi.Func {
		return 0
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	if j >= decodetypeFuncOutCount(arch, ldr.Data(t)) {
		return 0
	}
	relocs := ldr.Relocs(t)
	return decodetypeFuncOutType(ldr, arch, t, &relocs, j)
}

// freshLabel returns the label of what the New or Make call at site c
// makes: a box for New, a container of a type that is not known for the
// others.
func (s *flowSolver) freshLabel(c int32, fn loader.Sym) int32 {
	return s.freshAt(c, strings.HasSuffix(s.ldr.SymName(fn), ".New"))
}

// freshAt returns the label of what the call at site c makes: a box if
// box, else a container of a type that is not known.
func (s *flowSolver) freshAt(c int32, box bool) int32 {
	if l, ok := s.fresh[c]; ok {
		return l
	}
	n := s.freshNode(c)
	l := s.label(flabel{kind: lObj, node: n})
	if box {
		l = s.label(flabel{kind: lBox, node: n})
	}
	s.fresh[c] = l
	return l
}

// A valCall is a call of reflection's that calls the funcs it is given:
// Value.Call or CallSlice, which passes what the Values in its arg slice
// hold, in, and gives the results in a slice whose elements are out; or,
// with any, a call whose funcs reflection calls with args it makes, which
// are R's.
//
// With made, it is MakeFunc, which gives a func, lMade, whose calls give
// the func it is given Values of what they pass, in, and give what the
// Values it returns hold, out. With iter, it is Value.Seq or Seq2, which
// gives an iterator, lIter, that calls the yield func it is given with
// Values derived from the Value, in, or with what the funcs that Value
// holds yield to the func lMade of the valCall yield they are given.
type valCall struct {
	i, c    int32
	in, out int32
	slice   bool // CallSlice: the last arg is the variadic slice
	any     bool
	made    bool
	iter    bool
	ik      uint8      // with iter, what it yields
	sig     loader.Sym // if not 0, the type of the funcs it calls
	tmpl    bool       // the template model's: a second result is an error, which stops the execution

	yield int32              // with iter, the valCall of the yield func
	ysite int32              // with iter, the site that calls the yield func an lIter is given, or -1
	sites map[[5]int32]int32 // by args, results, variadic type and what the args and results hold, the site that calls a func
}

// The functions of reflect that call the funcs they are given.
const (
	vcNone      = iota
	vcCall      // Value.Call
	vcCallSlice // Value.CallSlice
	vcIter      // Value.Seq: a func's iterator calls it with a yield func of its own
	vcIter2     // Value.Seq2
	vcIterOf    // the other iterators of Values and Types, of iterKinds
	vcMakeFunc  // MakeFunc: what it makes calls the func with what it is given
	vcArgs      // FieldByNameFunc and reflection's closures, its iterators, call the funcs they are given
)

// valCallOp returns which of those fn, a function of reflect, is.
func (s *flowSolver) valCallOp(fn loader.Sym) int {
	name := s.ldr.SymName(fn)
	method := func(m string) bool {
		return strings.HasSuffix(name, "Value."+m) || strings.HasSuffix(name, "Value)."+m)
	}
	switch {
	case method("Call"):
		return vcCall
	case method("CallSlice"):
		return vcCallSlice
	case method("Seq"):
		return vcIter
	case method("Seq2"):
		return vcIter2
	case strings.HasSuffix(name, ".MakeFunc"):
		return vcMakeFunc
	case strings.HasSuffix(name, ".FieldByNameFunc"):
		return vcArgs
	}
	if _, ok := iterKinds[strings.TrimPrefix(strings.Replace(name, "(*Value).", "Value.", 1), "reflect.")]; ok {
		return vcIterOf
	}
	if iterClosure(name) {
		return vcArgs
	}
	return vcNone
}

// The iterators of Values and Types other than Seq and Seq2, by what
// they yield.
const (
	ikSeq      = iota
	ikSeq2     // Values derived from the Value, twice
	ikVFields  // a StructField and a Value derived from the Value
	ikVMethods // a Method and a Value of a method value of the Value's
	ikTFields  // a StructField
	ikTMethods // a Method
	ikTIns     // the Types of params
	ikTOuts    // the Types of results
)

var iterKinds = map[string]uint8{
	"Value.Fields": ikVFields, "Value.Methods": ikVMethods,
	"(*rtype).Fields": ikTFields, "(*rtype).Methods": ikTMethods, "(*rtype).Ins": ikTIns, "(*rtype).Outs": ikTOuts,
}

// iterFuncs are reflect's functions that give iterators, closures of
// theirs.
var iterFuncs = map[string]bool{
	"reflect.Value.Seq": true, "reflect.Value.Seq2": true, "reflect.Value.Fields": true, "reflect.Value.Methods": true,
	"reflect.(*rtype).Fields": true, "reflect.(*rtype).Methods": true, "reflect.(*rtype).Ins": true, "reflect.(*rtype).Outs": true,
	"reflect.rangeNum": true,
}

// iterClosure reports whether name is a closure of reflect's that is an
// iterator, which calls the yield func it is given. Its other closures,
// such as the hash and equal funcs of the types it makes, call none.
func iterClosure(name string) bool {
	p, ok := closureOf(name)
	if !ok || strings.Contains(name[len(p)+len(".func"):], ".") {
		return false
	}
	if strings.HasPrefix(p, "reflect.rangeNum[") {
		p = "reflect.rangeNum"
	}
	return iterFuncs[strings.Replace(p, "(*Value).", "Value.", 1)]
}

// closureOf returns the name of the function the closure name is in, and
// whether it is a closure.
func closureOf(name string) (string, bool) {
	for i := 0; ; {
		j := strings.Index(name[i:], ".func")
		if j < 0 {
			return "", false
		}
		i += j + len(".func")
		if i < len(name) && '0' <= name[i] && name[i] <= '9' {
			return name[:i-len(".func")], true
		}
	}
}

// callVal models the call at site c of fn, a function of reflect that
// calls a func it is given or gives an iterator, op, and reports whether
// it gave its first result.
func (s *flowSolver) callVal(c int32, fn loader.Sym, op int, args, results []int32) bool {
	vc := &valCall{i: int32(len(s.valCalls)), c: c, ysite: -1, sites: map[[5]int32]int32{}}
	var fv int32
	switch op {
	case vcCall, vcCallSlice:
		if len(args) == 0 || args[0] < 0 {
			return false
		}
		vc.slice = op == vcCallSlice
		vc.in, vc.out = s.newNode(), s.newNode()
		if len(args) > 1 && args[1] >= 0 {
			v := s.newNode()
			s.addCons(args[1], fcons{kind: cLoad, a: v, b: flowsum.PartElem, t: -1})
			s.ifaceRead(v, vc.in)
		}
		fv = s.newNode()
		s.ifaceReadFn(args[0], fv)
	case vcIter, vcIter2, vcIterOf:
		if len(args) == 0 || args[0] < 0 || len(results) == 0 || results[0] < 0 {
			return false
		}
		vc.iter = true
		switch op {
		case vcIter2:
			vc.ik = ikSeq2
		case vcIterOf:
			vc.ik = iterKinds[strings.TrimPrefix(strings.Replace(s.ldr.SymName(fn), "(*Value).", "Value.", 1), "reflect.")]
		}
		vc.in, vc.out = s.newNode(), s.newNode()
		s.edge(args[0], vc.in)
		y := &valCall{i: vc.i + 1, c: c, made: true, in: s.newNode(), out: s.newNode(), ysite: -1, sites: map[[5]int32]int32{}}
		vc.yield = y.i
		s.valCalls = append(s.valCalls, vc, y)
		s.addLabel(results[0], s.label(flabel{kind: lIter, node: vc.i}))
		if op != vcIterOf {
			fv = s.newNode()
			s.ifaceReadFn(args[0], fv)
			s.addCons(fv, fcons{kind: cValCall, a: vc.i, b: -1, t: -1})
			return true
		}
		s.iterOf(vc, args[0])
		return true
	case vcMakeFunc:
		if len(args) < 2 || args[1] < 0 || len(results) == 0 || results[0] < 0 {
			return false
		}
		vc.made = true
		vc.in, vc.out = s.newNode(), s.newNode()
		s.valCalls = append(s.valCalls, vc)
		s.addCons(args[1], fcons{kind: cValCall, a: vc.i, b: -1, t: -1})
		s.addLabel(results[0], s.label(flabel{kind: lMade, node: vc.i}))
		return true
	case vcArgs:
		// Each func param calls the funcs of its signature it is
		// given; the receiver and the params of other types call none.
		var all *valCall
		for i, a := range args {
			if a < 0 {
				continue
			}
			pt, recv := s.paramType(fn, int32(len(args)), int32(i))
			switch {
			case recv || pt != 0 && !s.funcKind(pt):
				continue
			case pt != 0:
				pv := &valCall{i: int32(len(s.valCalls)), c: c, any: true, sig: pt, ysite: -1, sites: map[[5]int32]int32{}}
				s.valCalls = append(s.valCalls, pv)
				s.addCons(a, fcons{kind: cValCall, a: pv.i, b: -1, t: -1})
				continue
			}
			if all == nil {
				all = vc
				all.i, all.any = int32(len(s.valCalls)), true
				s.valCalls = append(s.valCalls, all)
			}
			s.addCons(a, fcons{kind: cValCall, a: all.i, b: -1, t: -1})
		}
		return false
	default:
		return false
	}
	s.valCalls = append(s.valCalls, vc)
	s.addCons(fv, fcons{kind: cValCall, a: vc.i, b: -1, t: -1})
	if vc.any || len(results) == 0 || results[0] < 0 {
		return false
	}
	o, e := s.valueSlice(c)
	s.addLabel(results[0], o)
	s.edge(vc.out, e)
	return true
}

// valueSlice returns the label of the []Value the call at site c makes,
// and the node of its elements.
func (s *flowSolver) valueSlice(c int32) (int32, int32) {
	o := s.label(flabel{kind: lObj, sym: s.ldr.Lookup("type:[]reflect.Value", 0), node: s.freshNode(c)})
	return o, s.part(o, flowsum.PartElem)
}

// iterClosures returns the closures of reflect an iterator fn, a function
// of reflect, gives: those of fn, and for Value.Seq, of rangeNum.
func (s *flowSolver) iterClosures(fn loader.Sym) []loader.Sym {
	if s.reflClos == nil {
		s.reflClos = map[string][]loader.Sym{}
		for c := loader.Sym(1); c < loader.Sym(s.ldr.NSym()); c++ {
			name := s.ldr.SymName(c)
			if !strings.HasPrefix(name, "reflect.") || !s.ldr.SymType(c).IsText() {
				continue
			}
			if p, ok := closureOf(name); ok {
				if strings.Contains(name[len(p)+len(".func"):], ".") {
					// A closure within one, such as the func MakeFunc
					// wraps to yield, is reflection's own.
					continue
				}
				if strings.HasPrefix(p, "reflect.rangeNum[") {
					p = "reflect.rangeNum"
				}
				s.reflClos[p] = append(s.reflClos[p], c)
			}
		}
	}
	name := strings.Replace(s.ldr.SymName(fn), "(*Value).", "Value.", 1)
	switch name {
	case "reflect.Value.Seq":
		return append(slices.Clip(s.reflClos[name]), s.reflClos["reflect.rangeNum"]...)
	case "reflect.Value.Seq2", "reflect.Value.Fields", "reflect.Value.Methods",
		"reflect.(*rtype).Fields", "reflect.(*rtype).Methods", "reflect.(*rtype).Ins", "reflect.(*rtype).Outs":
		return s.reflClos[name]
	}
	return nil
}

// valCallLabel handles label l reaching what vc calls, by constraint c.
func (s *flowSolver) valCallLabel(vc *valCall, c fcons, l int32) {
	lab := s.labels[l]
	if c.b >= 0 {
		switch lab.kind {
		case lType:
			recv := c.t
			if lab.sym != s.rtypes[0] && lab.sym != s.rtypes[1] {
				recv = s.dataOf(c.t)
			}
			for _, m := range s.methodsOf(lab.sym) {
				if m.name == c.b && m.ifn != 0 {
					s.valCallFn(vc, m.ifn, recv)
				}
			}
		case lTop:
			// The methods of that name of any value, which bindTop
			// gives R's args.
			s.bindTop(topName{c.b, -1, 0})
			if !vc.any {
				s.edge(vc.in, s.R)
				s.addLabel(vc.out, l)
			}
		}
		return
	}
	if vc.sig != 0 && (lab.kind == lFunc || lab.kind == lMethod) && !s.sameSig(s.sigOf(l), vc.sig) {
		return
	}
	switch lab.kind {
	case lFunc:
		s.valCallFn(vc, lab.sym, -1)
	case lMethod:
		s.valCallFn(vc, lab.sym, lab.node)
	case lIMethod:
		s.addCons(lab.node, fcons{kind: cValCall, a: vc.i, b: lab.name, t: lab.node})
	case lMade:
		m := s.valCalls[lab.node]
		switch {
		case vc.any:
			s.addLabel(m.in, s.rl)
			s.edge(m.out, s.O)
		case vc.made:
			s.madeCall(s.madeSiteOf(vc), m)
		case vc.iter:
			s.madeCall(s.iterSiteOf(vc), m)
		default:
			s.edge(vc.in, m.in)
			s.edge(m.out, vc.out)
		}
	case lIter:
		it := s.valCalls[lab.node]
		switch {
		case vc.iter:
			d := s.iterSiteOf(vc)
			s.iterCall(s.calls[d].args[0], it)
		case vc.any || vc.made:
			s.edge(it.in, s.R)
			s.edge(s.valCalls[it.yield].in, s.R)
		default:
			s.iterCall(vc.in, it)
		}
	case lTop:
		// Code the model does not know gets the args.
		switch {
		case vc.iter:
			s.addLabel(s.valCalls[vc.yield].in, s.rl)
		case vc.made:
			s.edge(vc.in, s.R)
			s.addLabel(vc.out, s.rl)
		case !vc.any:
			s.edge(vc.in, s.R)
			s.addLabel(vc.out, l)
		}
	}
}

// valCallFn makes vc call fn, with recv, if not -1, as its receiver.
func (s *flowSolver) valCallFn(vc *valCall, fn loader.Sym, recv int32) {
	if vc.any {
		s.bindR(fn, recv, true)
		return
	}
	if !s.ldr.AttrReachable(fn) {
		s.wait(flowLater{c: -1, fn: fn, recv: recv, vc: vc.i + 1})
		return
	}
	if s.reflFn(fn) && !vc.made && !vc.iter {
		s.reflValCall(vc, fn, recv)
		return
	}
	switch {
	case vc.made:
		s.madeSite(vc, fn, recv)
	case vc.iter:
		s.iterSite(vc, fn, recv)
	default:
		s.valCallSite(vc, fn, recv)
	}
}

// madeSite makes fn, with recv, the func of what MakeFunc made at vc: it
// gets a slice of Values of what that is called with, and what the Values
// it returns hold are what calls of that give.
func (s *flowSolver) madeSite(vc *valCall, fn loader.Sym, recv int32) {
	d := s.madeSiteOf(vc)
	if f := s.fn(fn); f == nil || fits(&s.calls[d], f, recv) {
		s.call(d, fn, recv)
	}
}

// madeSiteOf returns the site that calls the func of what MakeFunc made
// at vc.
func (s *flowSolver) madeSiteOf(vc *valCall) int32 {
	key := [5]int32{-1}
	d, ok := vc.sites[key]
	if !ok {
		in := s.newNode()
		o, e := s.valueSlice(vc.c)
		s.addLabel(in, o)
		s.edge(vc.in, e)
		out, v := s.newNode(), s.newNode()
		s.addCons(out, fcons{kind: cLoad, a: v, b: flowsum.PartElem, t: -1})
		s.ifaceRead(v, vc.out)
		call := s.calls[vc.c]
		d = s.site([]int32{in}, []int32{out}, -1, call.refl, call.caller)
		vc.sites[key] = d
	}
	return d
}

// iterSite makes Value.Seq or Seq2 at vc call fn, with recv, a func the
// Value holds, as an iterator: with the yield func of vc.yield.
func (s *flowSolver) iterSite(vc *valCall, fn loader.Sym, recv int32) {
	d := s.iterSiteOf(vc)
	if f := s.fn(fn); f == nil || fits(&s.calls[d], f, recv) {
		s.call(d, fn, recv)
	}
}

// iterSiteOf returns the site that calls the funcs of the Value of
// Value.Seq or Seq2 at vc as iterators.
func (s *flowSolver) iterSiteOf(vc *valCall) int32 {
	key := [5]int32{-2}
	d, ok := vc.sites[key]
	if !ok {
		y := s.newNode()
		s.addLabel(y, s.label(flabel{kind: lMade, node: vc.yield}))
		call := s.calls[vc.c]
		d = s.site([]int32{y}, nil, -1, call.refl, call.caller)
		vc.sites[key] = d
	}
	return d
}

// madeCall makes call site d call what MakeFunc made at vc.
func (s *flowSolver) madeCall(d int32, vc *valCall) {
	call := s.calls[d]
	for _, a := range call.args {
		if a >= 0 {
			s.edge(a, vc.in)
		}
	}
	for _, r := range call.results {
		if r >= 0 {
			s.edge(vc.out, r)
		}
	}
}

// iterOf models what the iterator of a Value or Type at vc, of src,
// yields, but for the Values derived from src that iterCall gives: out
// gets the Types or the method values, and the Types of StructFields and
// Methods those of its fields and methods.
func (s *flowSolver) iterOf(vc *valCall, src int32) {
	switch vc.ik {
	case ikVFields:
		v, d := s.newNode(), s.newNode()
		s.ifaceReadObs(src, v)
		s.typesOf(src, v, d)
		s.addCons(d, fcons{kind: cDesc, a: s.field(s.sfType[0], s.sfType[1]), b: dField})
		s.addCons(d, fcons{kind: cDesc, a: vc.out, b: dField})
	case ikVMethods:
		s.methodCall(src, -1, vc.out)
	case ikTFields:
		s.addCons(src, fcons{kind: cDesc, a: s.field(s.sfType[0], s.sfType[1]), b: dField})
		s.addCons(src, fcons{kind: cDesc, a: vc.out, b: dField})
	case ikTMethods:
		s.addLabel(s.field(s.methodType[0], s.methodType[1]), s.anyDesc[0])
	case ikTIns:
		s.addCons(src, fcons{kind: cDesc, a: vc.out, b: dIn})
	case ikTOuts:
		s.addCons(src, fcons{kind: cDesc, a: vc.out, b: dOut})
	}
}

// iterCall makes yield, a node of the funcs an iterator Value.Seq or
// Seq2 gave at vc is called with, called with what it yields: Values
// derived from its Value, and what the funcs that Value holds yield; or
// for the other iterators, what iterOf gives.
func (s *flowSolver) iterCall(yield int32, vc *valCall) {
	if s.yields == nil {
		s.yields = map[[2]int32]bool{}
		s.yieldN = map[int32]int32{}
		s.iterSums = map[[2]int32]*iterSum{}
	}
	k := [2]int32{yield, vc.i}
	if s.yields[k] {
		return
	}
	s.yields[k] = true
	if s.yieldN[yield]++; s.yieldN[yield] > iterSumAt {
		site := s.iterSumOf(vc)
		if k := [2]int32{yield, -1 - site}; !s.yields[k] {
			s.yields[k] = true
			s.addCons(yield, fcons{kind: cCallFunc, a: site})
		}
		return
	}
	if vc.ysite < 0 {
		v := s.newNode()
		s.edge(vc.in, v)
		s.addLabel(v, s.derivedL)
		s.edge(s.valCalls[vc.yield].in, v)
		call := s.calls[vc.c]
		vc.ysite = s.site(s.yieldArgs(vc.ik, v, vc.out), []int32{-1}, -1, call.refl, call.caller)
	}
	s.addCons(yield, fcons{kind: cCallFunc, a: vc.ysite})
}

// iterSumAt is how many iterators can call a yield func each through a
// site of its own; past it, the yield func gets what all iterators of a
// kind yield. Many call one where iterators reach a func value that many
// get, and a site for each would bind each yield func once per iterator.
const iterSumAt = 8

// An iterSum is the site that calls a yield func with what all iterators
// of a kind yield: the Values derived from what they are given, v, and
// what their funcs yield, out; fed by the valCalls in fed.
type iterSum struct {
	site, v, out int32
	fed          map[int32]bool
}

// iterSumOf returns the site that calls a yield func with what all the
// iterators of the kind of vc yield, which vc then feeds.
func (s *flowSolver) iterSumOf(vc *valCall) int32 {
	call := s.calls[vc.c]
	k := [2]int32{int32(vc.ik), 0}
	if call.refl {
		k[1] = 1
	}
	g, ok := s.iterSums[k]
	if !ok {
		g = &iterSum{v: s.newNode(), out: s.newNode(), fed: map[int32]bool{}}
		s.addLabel(g.v, s.derivedL)
		g.site = s.site(s.yieldArgs(vc.ik, g.v, g.out), []int32{-1}, -1, call.refl, call.caller)
		s.iterSums[k] = g
	}
	if !g.fed[vc.i] {
		g.fed[vc.i] = true
		s.edge(vc.in, g.v)
		s.edge(s.valCalls[vc.yield].in, g.v)
		s.edge(vc.out, g.out)
	}
	return g.site
}

// yieldArgs returns the args an iterator of kind ik calls its yield func
// with: v, the Values derived from what it is given, for each Value it
// yields, out, what the funcs it is given yield, and nothing known for
// the others.
func (s *flowSolver) yieldArgs(ik uint8, v, out int32) []int32 {
	switch ik {
	case ikSeq:
		return []int32{v}
	case ikSeq2:
		return []int32{v, v}
	case ikVFields:
		return []int32{out, v}
	case ikVMethods:
		return []int32{s.newNode(), out}
	case ikTFields:
		return []int32{out}
	case ikTMethods:
		return []int32{s.newNode()}
	}
	return []int32{out}
}

// A reflValKey is a function of reflect called through Values: with a
// receiver or not, and by CallSlice or not.
type reflValKey struct {
	fn          loader.Sym
	recv, slice bool
}

// reflValCall makes vc call fn, a function of reflect, through the one
// call all Values' calls of it share. The calls a Value's Call and
// Method model can be calls of them, and a site for each would make
// sites without end.
func (s *flowSolver) reflValCall(vc *valCall, fn loader.Sym, recv int32) {
	k := reflValKey{fn, recv >= 0, vc.slice}
	if s.reflVals == nil {
		s.reflVals = map[reflValKey]*reflVal{}
	}
	sv, ok := s.reflVals[k]
	if !ok {
		sv = &reflVal{valCall{i: -1, c: vc.c, in: s.newNode(), out: s.newNode(), slice: vc.slice, sites: map[[5]int32]int32{}}, -1}
		if recv >= 0 {
			sv.recv = s.newNode()
		}
		s.reflVals[k] = sv
		s.valCallSite(&sv.valCall, fn, sv.recv)
	}
	s.edge(vc.in, sv.in)
	s.edge(sv.out, vc.out)
	if recv >= 0 {
		s.edge(recv, sv.recv)
	}
}

type reflVal struct {
	valCall
	recv int32
}

// valCallSite makes vc call fn through the site of vc for fn's args and
// results.
func (s *flowSolver) valCallSite(vc *valCall, fn loader.Sym, recv int32) {
	nargs, nres := 1, 1
	var vt loader.Sym
	var holds []uint8
	if f := s.fn(fn); f != nil {
		nin := f.sum.NParam - f.sum.NResult
		nargs, nres = nin, f.sum.NResult
		if recv >= 0 {
			nargs--
		}
		if !vc.slice {
			vt = s.variadicType(fn, int32(nin))
		}
		for i := nin - nargs; i < nin; i++ {
			holds = append(holds, s.paramHolds(fn, int32(nin), int32(i)))
		}
	}
	if nargs < 0 {
		return
	}
	// Reflection's Call checks that each arg can be assigned to its
	// param, so an arg of a param of string or scalar type holds only
	// what one can.
	hk := int32(0)
	for i, h := range holds[:min(len(holds), 15)] {
		hk |= int32(h) << (2 * i)
	}
	// A result of its declared type holds only what one can, whatever
	// the callee's node of it is one with.
	rholds := s.resultHolds(fn, nres)
	rk := int32(0)
	for i, h := range rholds[:min(len(rholds), 10)] {
		rk |= int32(h) << (3 * i)
	}
	key := [5]int32{int32(nargs), int32(nres), int32(vt), hk, rk}
	d, ok := vc.sites[key]
	if !ok {
		// A node for each arg and result, as the callee's can be one
		// with it.
		args := make([]int32, nargs)
		for i := range args {
			args[i] = s.newNode()
			if i < 15 && i < len(holds) && holds[i] != holdAny {
				s.setHolds(args[i], holds[i], 0)
			}
			if i < nargs-1 || vt == 0 {
				// A param that stands for what it points to gets what
				// the box of the pointer it is given points to.
				s.edge(vc.in, args[i])
				s.addCons(args[i], fcons{kind: cUnbox, a: args[i]})
				continue
			}
			// Call makes the variadic slice.
			o := s.label(flabel{kind: lObj, sym: vt, node: args[i]})
			s.addLabel(args[i], o)
			s.edge(vc.in, s.part(o, flowsum.PartElem))
		}
		res := make([]int32, nres)
		for i := range res {
			res[i] = s.newNode()
			if i < 10 && i < len(rholds) && rholds[i] != holdAny {
				s.setHolds(res[i], rholds[i], 0)
			}
			if vc.tmpl && i == 1 {
				s.edge(res[i], s.tm.E)
				continue
			}
			s.edge(res[i], vc.out)
		}
		call := s.calls[vc.c]
		d = s.site(args, res, -1, call.refl, call.caller)
		vc.sites[key] = d
	}
	s.call(d, fn, recv)
	s.resultTypes(fn, vc.out, vc.tmpl)
}

// resultHolds returns what each of the nres results of fn can hold by its
// type: holdStr, holdNone or holdFunc, or else holdAny.
func (s *flowSolver) resultHolds(fn loader.Sym, nres int) []uint8 {
	t, ok := s.funcType[fn]
	if !ok {
		t = s.mtypOf[fn]
	}
	if t == 0 || s.kind(t) != abi.Func {
		return nil
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	if decodetypeFuncOutCount(arch, ldr.Data(t)) != nres {
		return nil
	}
	relocs := ldr.Relocs(t)
	hs := make([]uint8, nres)
	for i := range hs {
		switch h, _ := s.typeHolds(decodetypeFuncOutType(ldr, arch, t, &relocs, i)); h {
		case holdStr, holdNone, holdFunc:
			hs[i] = h
		}
	}
	return hs
}

// paramHolds returns what param i of fn, which has nin params, can hold
// by its type: holdStr or holdNone, or else holdAny.
func (s *flowSolver) paramHolds(fn loader.Sym, nin, i int32) uint8 {
	t, recv := s.paramType(fn, nin, i)
	if t == 0 || recv {
		return holdAny
	}
	switch h, _ := s.typeHolds(t); h {
	case holdStr, holdNone:
		return h
	}
	return holdAny
}

// paramType returns the type of param i of fn, which has nin params, or
// with recv that param i is fn's receiver, or 0 if neither is known.
func (s *flowSolver) paramType(fn loader.Sym, nin, i int32) (t loader.Sym, recv bool) {
	ft, ok := s.funcType[fn]
	if !ok {
		ft = s.mtypOf[fn]
	}
	if !s.funcKind(ft) {
		return 0, false
	}
	n := int32(decodetypeFuncInCount(s.ctxt.Arch, s.ldr.Data(ft)))
	j := i - (nin - n)
	if n != nin && n+1 != nin {
		return 0, false
	}
	if j < 0 {
		return 0, true
	}
	relocs := s.ldr.Relocs(ft)
	return decodetypeFuncInType(s.ldr, s.ctxt.Arch, ft, &relocs, int(j)), false
}

// resultTypes gives n the types of fn's results that are not interfaces:
// the Values of them reflection gives have them. With tmpl, those of the
// template evaluator's calls: it takes a Value result for what it holds,
// and does not get an error.
func (s *flowSolver) resultTypes(fn loader.Sym, n int32, tmpl bool) {
	t, ok := s.funcType[fn]
	if !ok {
		t = s.mtypOf[fn]
	}
	if t == 0 || s.kind(t) != abi.Func {
		return
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	relocs := ldr.Relocs(t)
	for i := 0; i < decodetypeFuncOutCount(arch, ldr.Data(t)); i++ {
		rt := decodetypeFuncOutType(ldr, arch, t, &relocs, i)
		if tmpl && (i == 1 || rt == s.valueT[0]) {
			continue
		}
		if rt != 0 && s.kind(rt) != abi.Interface {
			s.addLabel(n, s.typeLabel(rt))
		}
	}
}

// A methCall is a call of Value.Method or MethodByName: the descriptors of
// the types of what its Value holds reach a node whose constraint gives
// them to it, and so do the names it looks up; out gets the method values
// of those types of those names, or of any exported name, whose receiver
// is what the Value holds, recv. A Type that describes any type gives the
// method values of an interface of what recv holds by name, and with any
// name a Value of a func that is not known.
type methCall struct {
	recv, out        int32
	types            map[loader.Sym]bool
	names            []int32
	anyName, anyType bool
}

// methodCall models a call of Value.Method, or with name, the node of the
// name it looks up, not -1, of MethodByName, of the Values at src that
// gives r.
func (s *flowSolver) methodCall(src, name, r int32) {
	i := int32(len(s.methCalls))
	mc := &methCall{recv: s.newNode(), out: r, types: map[loader.Sym]bool{}, anyName: name < 0}
	s.methCalls = append(s.methCalls, mc)
	s.ifaceRead(src, mc.recv)
	ts := s.newNode()
	s.typesOf(src, mc.recv, ts)
	s.addCons(ts, fcons{kind: cMethOf, a: i})
	if name >= 0 {
		s.addCons(name, fcons{kind: cMethName, a: i})
	}
}

// methType handles label l, a Type, reaching the types of mc.
func (s *flowSolver) methType(mc *methCall, l int32) {
	_, t, ok := s.descOf(l)
	switch {
	case !ok || mc.types[t]:
	case t == 0:
		s.methAnyType(mc)
	case mc.anyName:
		mc.types[t] = true
		s.methValues(mc, t, -1)
	default:
		mc.types[t] = true
		for _, n := range mc.names {
			s.methValues(mc, t, n)
		}
	}
}

// methValues gives mc's out the method values of type t named n, or any
// exported one if n is -1.
func (s *flowSolver) methValues(mc *methCall, t loader.Sym, n int32) {
	for _, m := range s.methodsOf(t) {
		if m.ifn != 0 && exported(s.nameStr[m.name]) && (n < 0 || m.name == n) {
			s.addLabel(mc.out, s.label(flabel{kind: lMethod, sym: m.ifn, node: mc.recv}))
		}
	}
}

func (s *flowSolver) methAnyType(mc *methCall) {
	if mc.anyType {
		return
	}
	mc.anyType = true
	if mc.anyName {
		s.addLabel(mc.out, s.opaqueL)
	}
	for _, n := range mc.names {
		s.addLabel(mc.out, s.label(flabel{kind: lIMethod, name: n, node: mc.recv}))
	}
}

// methName handles mc looking up the method named n.
func (s *flowSolver) methName(mc *methCall, n int32) {
	if mc.anyName || slices.Contains(mc.names, n) {
		return
	}
	mc.names = append(mc.names, n)
	if mc.anyType {
		s.addLabel(mc.out, s.label(flabel{kind: lIMethod, name: n, node: mc.recv}))
	}
	for t := range mc.types {
		s.methValues(mc, t, n)
	}
}

// methAnyName handles mc looking up a name that is not known.
func (s *flowSolver) methAnyName(mc *methCall) {
	if mc.anyName {
		return
	}
	mc.anyName = true
	if mc.anyType {
		s.addLabel(mc.out, s.opaqueL)
	}
	for t := range mc.types {
		s.methValues(mc, t, -1)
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

// reflInit lets reflection use the types of reflect.Type's dynamic values,
// whose methods the Types reflect's API gives are called through. Their
// label is not put in R: it is also the Type that describes any type.
func (s *flowSolver) reflInit() {
	for _, t := range s.rtypes {
		s.reflType(t)
	}
}

// A wset is what the calls that write in a function can write. The
// Values they write through reach w; those derived through more than one
// pointer, and what the memory deep makes writable holds, reach deep. c
// is what they are given, and rv what a derived Value they are given can
// read.
type wset struct {
	i       int32
	fn      loader.Sym // 0 for wR
	w, deep int32
	reader       // rv is -1 until a call gives a Value
	all     bool // gives c to wR
	wT      map[loader.Sym]uint8
}

// A reader is what the Values rv holds can read: once one is derived,
// what can be read through them reaches rv, and the strings c.
type reader struct {
	rv, c   int32
	derived bool // rv got a derived Value
	fn      bool // only funcs are read: what is called or asserted to a func type
	rT      map[loader.Sym]bool
}

// An ifaceRead is what the Values an Interface call is given hold: rv
// holds them, and c, the result, what they hold.
type ifaceRead struct {
	reader
	sum bool // c has R's label instead
	obs bool // what c gets is only observed: summarized, it is O's and c any value
}

// ifaceSumAt is the size at which what an Interface call gives becomes
// R's label: all that can be read through the Values reflection is given
// is R's.
const ifaceSumAt = 1024

// ifaceRead makes out what the Values at src hold.
func (s *flowSolver) ifaceRead(src, out int32) {
	s.ifaceReadOf(src, out, false, false)
}

// ifaceReadFn makes out, a node of its own, the funcs the Values at src
// hold. They are few, so it is not summarized.
func (s *flowSolver) ifaceReadFn(src, out int32) {
	s.setHolds(out, holdFunc, 0)
	s.ifaceReadOf(src, out, true, false)
}

// ifaceReadObs makes out what the Values at src hold, for what only
// observes it, such as their types.
func (s *flowSolver) ifaceReadObs(src, out int32) {
	s.ifaceReadOf(src, out, false, true)
}

func (s *flowSolver) ifaceReadOf(src, out int32, fn, obs bool) {
	i := int32(len(s.ifaceReads))
	rd := &ifaceRead{reader: reader{rv: s.newNode(), c: out, fn: fn, rT: map[loader.Sym]bool{}}, obs: obs}
	s.ifaceReads = append(s.ifaceReads, rd)
	s.edge(src, rd.rv)
	s.addCons(rd.rv, fcons{kind: cIface, a: i})
}

// ifaceLabel handles label l reaching the Values rd's Interface call is
// given.
func (s *flowSolver) ifaceLabel(rd *ifaceRead, l int32) {
	if rd.sum {
		return
	}
	switch s.labels[l].kind {
	case lDeref, lDeep:
		return
	case lNew, lOpaque:
		// What reflection made of a type the model does not know.
		if rd.obs {
			s.addLabel(rd.c, l)
			return
		}
		s.addLabel(s.R, l)
		s.addLabel(rd.c, s.rl)
		return
	}
	if !rd.fn && s.cnt[s.find(rd.rv)] >= ifaceSumAt {
		rd.sum = true
		if rd.obs {
			s.edge(rd.rv, s.O)
			s.addLabel(rd.c, s.top)
			return
		}
		s.edge(rd.rv, s.R)
		s.addLabel(rd.c, s.rl)
		return
	}
	s.readLabel(&rd.reader, l)
	if l != s.derivedL {
		s.addLabel(rd.c, l)
	}
}

// The nodes of a wset whose labels its cWrite constraints handle.
const (
	wsW int32 = iota
	wsDeep
	wsRead
)

// The ways a wset writes a type.
const (
	wShallow uint8 = 1 << iota // what is there, but not what it points to
	wDeep                      // what is there and what it points to
	wCopy                      // what a copy points to
)

func (s *flowSolver) newWset(fn loader.Sym) *wset {
	w := &wset{i: int32(len(s.wsets)), fn: fn, w: s.newNode(), deep: s.newNode(), wT: map[loader.Sym]uint8{}}
	w.reader = reader{rv: -1, c: s.newNode(), rT: map[loader.Sym]bool{}}
	s.wsets = append(s.wsets, w)
	s.addCons(w.w, fcons{kind: cWrite, a: w.i, b: wsW})
	s.addCons(w.deep, fcons{kind: cWrite, a: w.i, b: wsDeep})
	return w
}

// wsetFor returns the wset of the calls that write in fn.
func (s *flowSolver) wsetFor(fn loader.Sym) *wset {
	w := s.wsetOf[fn]
	if w == nil {
		w = s.newWset(fn)
		s.wsetOf[fn] = w
	}
	return w
}

// vals returns the node of the Values w's calls are given.
func (s *flowSolver) vals(w *wset) int32 {
	if w.rv < 0 {
		w.rv = s.newNode()
		s.addCons(w.rv, fcons{kind: cWrite, a: w.i, b: wsRead})
	}
	return w.rv
}

// writeAll makes w write all R holds, as label l at its node n says.
func (s *flowSolver) writeAll(w *wset, n, l int32) {
	if w.all {
		return
	}
	w.all = true
	if s.wR == nil {
		s.wR = s.newWset(0)
		s.wR.all = true
		s.edge(s.R, s.wR.deep)
		// What wR writes, R then holds. Once wR is given any value R
		// holds, it writes only that label.
		s.edge(s.wR.c, s.R)
		s.wRout = s.newNode()
		s.holds[s.wRout] = holdR
		s.edge(s.wR.c, s.wRout)
	}
	s.wRwhy = append(s.wRwhy, [3]int32{w.i, n, l})
	s.edge(w.c, s.wR.c)
}

// writeLabel handles label l reaching w's node of the kind node.
func (s *flowSolver) writeLabel(w *wset, node, l int32) {
	if node == wsRead {
		// What is written is what the Values given hold: not how they
		// were derived; of what reflection made, what its fresh label
		// stands for; of a Value its labels do not say, any of R's.
		switch lab := s.labels[l]; lab.kind {
		case lDerived, lDeref, lDeep, lNew:
		case lOpaque:
			s.addLabel(w.c, s.rl)
		case lBox:
			// And where what it is written to stands for what it points
			// to, what it points to.
			s.addLabel(w.c, l)
			s.edge(lab.node, w.c)
		default:
			s.addLabel(w.c, l)
		}
	}
	if node == wsRead {
		s.readLabel(&w.reader, l)
		return
	}
	deep := node == wsDeep
	lab := s.labels[l]
	switch lab.kind {
	case lDeep:
		if !deep {
			s.edge(w.w, w.deep)
		}
	case lNew:
		// What reflection made is of a type it holds, whose fields code
		// reads once it has the value (Interface, or from where reflection
		// stored it): writing through it writes what R holds.
		n := w.w
		if deep {
			n = w.deep
		}
		s.writeAll(w, n, l)
	case lR, lTop, lRA:
		n := w.w
		if deep {
			n = w.deep
		}
		s.writeAll(w, n, l)
	case lObj:
		for p := int32(0); p < 3; p++ {
			if s.partName(lab.sym, p) != noPart {
				s.writeAt(w, s.part(l, int(p)), deep && s.refs(s.partType(lab.sym, p)))
			}
		}
		s.writeVal(w, lab.sym, l, deep)
	case lBox:
		s.writeAt(w, lab.node, deep)
	case lType:
		s.writeVal(w, lab.sym, l, deep)
	}
}

// writeAt makes node n writable by w.
func (s *flowSolver) writeAt(w *wset, n int32, deep bool) {
	s.edge(n, s.O)
	if w == s.wR {
		s.edge(s.wRout, n)
	} else {
		s.edge(w.c, n)
	}
	if deep {
		s.edge(n, w.deep)
	}
}

// writeVal handles a Value written through, of type t, that label l is.
// A Value derived through one pointer from a struct or an array writes
// what its fields point to, as deep does.
func (s *flowSolver) writeVal(w *wset, t loader.Sym, l int32, deep bool) {
	switch s.kind(t) {
	case abi.Pointer, abi.Slice:
		s.writeType(w, s.elemOf(t), deep)
	case abi.Struct, abi.Array:
		if !deep {
			s.addLabel(w.deep, l)
			break
		}
		s.writeCopy(w, t)
	case abi.Map, abi.Chan:
		if deep {
			s.writeCopy(w, t)
		}
	}
}

// writeType makes memory of type t writable by w: the exported fields of
// its structs, and if deep what it points to.
func (s *flowSolver) writeType(w *wset, t loader.Sym, deep bool) {
	bit := wShallow
	if deep {
		bit = wDeep
	}
	if t == 0 || w.wT[t]&(bit|wDeep) != 0 {
		return
	}
	w.wT[t] |= bit
	switch s.kind(t) {
	case abi.Struct:
		s.eachField(t, func(f int32, ft loader.Sym) {
			if f >= 0 {
				s.writeAt(w, f, deep && s.refs(ft))
			}
			if k := s.kind(ft); deep || k == abi.Struct || k == abi.Array {
				s.writeType(w, ft, deep)
			}
		})
	case abi.Array:
		if k := s.kind(s.elemOf(t)); deep || k == abi.Struct || k == abi.Array {
			s.writeType(w, s.elemOf(t), deep)
		}
	case abi.Pointer, abi.Slice:
		if deep {
			s.writeType(w, s.elemOf(t), true)
		}
	case abi.Map:
		if deep {
			s.writeCopy(w, s.keyOf(t))
			s.writeCopy(w, s.elemOf(t))
		}
	case abi.Chan:
		if deep {
			s.writeCopy(w, s.elemOf(t))
		}
	}
}

// writeCopy makes what a copy of a value of type t points to writable by
// w, and what its fields hold reach deep.
func (s *flowSolver) writeCopy(w *wset, t loader.Sym) {
	if t == 0 || w.wT[t]&(wCopy|wDeep) != 0 {
		return
	}
	w.wT[t] |= wCopy
	switch s.kind(t) {
	case abi.Pointer, abi.Slice:
		s.writeType(w, s.elemOf(t), true)
	case abi.Struct:
		s.eachField(t, func(f int32, ft loader.Sym) {
			if f >= 0 && s.refs(ft) {
				s.edge(f, w.deep)
			}
			s.writeCopy(w, ft)
		})
	case abi.Array, abi.Chan:
		s.writeCopy(w, s.elemOf(t))
	case abi.Map:
		s.writeCopy(w, s.keyOf(t))
		s.writeCopy(w, s.elemOf(t))
	}
}

// eachField calls fn with the node and the type of each field of the
// struct type t reflection can set or read through: the exported ones,
// and with node -1 the embedded ones that are not, whose own exported
// fields it can.
func (s *flowSolver) eachField(t loader.Sym, fn func(f int32, ft loader.Sym)) {
	ldr, arch := s.ldr, s.ctxt.Arch
	k := s.keyRoot(s.typeKey(t))
	for i, nf := 0, decodetypeStructFieldCount(ldr, arch, t); i < nf; i++ {
		f := int32(-1)
		switch {
		case exported(decodetypeStructFieldName(ldr, arch, t, i)):
			f = s.field(k, int32(i))
		case !decodetypeStructFieldEmbedded(ldr, arch, t, i):
			continue
		}
		fn(f, decodetypeStructFieldType(s.ctxt, arch, t, i))
	}
}

// readLabel handles label l reaching the Values w holds: once one is
// derived, what can be read through them reaches it too.
func (s *flowSolver) readLabel(w *reader, l int32) {
	if !w.derived {
		if l != s.derivedL {
			return
		}
		w.derived = true
		for _, m := range s.labelsOf(s.find(w.rv)) {
			s.readLabel(w, m)
		}
		return
	}
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		for p := int32(0); p < 3; p++ {
			if s.partName(lab.sym, p) != noPart {
				s.readAt(w, s.part(l, int(p)), s.partType(lab.sym, p))
			}
		}
		s.readType(w, lab.sym)
	case lBox:
		s.edge(lab.node, w.rv)
	case lType:
		s.readType(w, lab.sym)
	}
}

// readType gives w what can be read through a value of type t.
func (s *flowSolver) readType(w *reader, t loader.Sym) {
	// What reflection's own types hold is in unexported fields, which
	// reflection does not let code have.
	if t == 0 || w.rT[t] || s.reflHandle(t) {
		return
	}
	w.rT[t] = true
	switch s.kind(t) {
	case abi.Struct:
		s.eachField(t, func(f int32, ft loader.Sym) {
			if f >= 0 {
				s.readAt(w, f, ft)
			}
			s.readType(w, ft)
		})
	case abi.Pointer, abi.Slice, abi.Array, abi.Chan:
		s.readType(w, s.elemOf(t))
	case abi.Map:
		s.readType(w, s.keyOf(t))
		s.readType(w, s.elemOf(t))
	}
}

// readAt gives w what node n, of type t, holds. A string is any string.
func (s *flowSolver) readAt(w *reader, n int32, t loader.Sym) {
	switch {
	case w.fn:
		if s.holdsFunc(t) {
			s.edge(n, w.rv)
		}
	case s.refs(t):
		s.edge(n, w.rv)
	case s.kind(t) == abi.String:
		s.addLabel(w.c, s.topStr)
	}
}

// holdsFunc reports whether a value of type t, 0 if not known, can hold
// a func: one of func or interface type, or that has one.
func (s *flowSolver) holdsFunc(t loader.Sym) bool {
	if t == 0 {
		return true
	}
	if r, ok := s.fnTypes[t]; ok {
		return r
	}
	s.fnTypes[t] = false
	r := false
	switch s.kind(t) {
	case abi.Func, abi.Interface:
		r = true
	case abi.Pointer, abi.Slice, abi.Array, abi.Chan:
		r = s.holdsFunc(s.elemOf(t))
	case abi.Map:
		r = s.holdsFunc(s.keyOf(t)) || s.holdsFunc(s.elemOf(t))
	case abi.Struct:
		s.eachField(t, func(f int32, ft loader.Sym) {
			r = r || s.holdsFunc(ft)
		})
	}
	s.fnTypes[t] = r
	return r
}

// refs reports whether a value of type t, 0 if not known, can refer to
// anything: all but strings and numbers. The labels of a string are the
// strings it can be.
func (s *flowSolver) refs(t loader.Sym) bool {
	switch s.kind(t) {
	case abi.Bool, abi.Int, abi.Int8, abi.Int16, abi.Int32, abi.Int64,
		abi.Uint, abi.Uint8, abi.Uint16, abi.Uint32, abi.Uint64, abi.Uintptr,
		abi.Float32, abi.Float64, abi.Complex64, abi.Complex128, abi.String:
		return false
	}
	return true
}

// partType returns the type of part p of containers of type t, or 0.
func (s *flowSolver) partType(t loader.Sym, p int32) loader.Sym {
	switch k := s.kind(t); {
	case k == abi.Map && p == flowsum.PartKey:
		return s.keyOf(t)
	case k == abi.Map && p == flowsum.PartVal:
		return s.elemOf(t)
	case (k == abi.Slice || k == abi.Array || k == abi.Chan) && p == flowsum.PartElem:
		return s.elemOf(t)
	}
	return 0
}
