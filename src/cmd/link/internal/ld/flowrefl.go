// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"internal/abi"
	"strings"

	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
)

// Reflection's API, as code outside the reflect packages calls it.
//
// Outside reflect and internal/reflectlite the summaries track a
// reflect.Value as a handle, and a call of reflect's API, inlined or not,
// as a call of that function. Inside them a Value is reflection's own
// memory, which the summaries do not follow, so such a call is not bound
// to the callee's summary. The calls this file models act on what their
// Values refer to; any other call is reflection's: what its args refer to
// reaches R, and its results are R's.
//
// A Value is the label lVal: a value of the static type sym that the node
// holds. For a type whose values carry no labels (a struct, whose fields
// are their own nodes, or a number) the node is s.empty. A Value of a
// type that stands for what it points to refers to the pointee, as its
// copies do. In a Value's place, R stands for a Value of anything in R.
// A Type is the label lRType, with the dynamic type of reflect's Types so
// that its methods are found; reflect's other Types are R's.

const valPtr = 1 // lVal.name: a pointer to sym, whose type is not linked

// Models.
const (
	mNone uint8 = iota
	mNoop
	mValueOf
	mTypeOf
	mIndirect
	mElem
	mField
	mFieldAll
	mFieldFunc
	mIndex
	mMapIndex
	mMapKeys
	mMapRange
	mIterKey
	mIterValue
	mIterReset
	mSetIterKey
	mSetIterValue
	mInterface
	mSet
	mSetMapIndex
	mSend
	mRecv
	mCall
	mCallSlice
	mMethod
	mMethodByName
	mAddr
	mType
	mSlice
	mString
	mSetString
	mSetPointer
	mPointer
	mNew
	mZero
	mMake
	mPtrTo
	mAppend
	mAppendSlice
	mCopy
	mMakeFunc
	mTElem
	mTKey
	mTIn
	mTOut
	mTFieldFunc
)

var reflModels = map[string]uint8{
	"ValueOf":               mValueOf,
	"TypeOf":                mTypeOf,
	"Indirect":              mIndirect,
	"New":                   mNew,
	"Zero":                  mZero,
	"MakeSlice":             mMake,
	"MakeMap":               mMake,
	"MakeMapWithSize":       mMake,
	"MakeChan":              mMake,
	"PointerTo":             mPtrTo,
	"PtrTo":                 mPtrTo,
	"Append":                mAppend,
	"AppendSlice":           mAppendSlice,
	"Copy":                  mCopy,
	"MakeFunc":              mMakeFunc,
	"DeepEqual":             mNoop,
	"Swapper":               mNoop,
	"VisibleFields":         mNoop,
	"Value.Elem":            mElem,
	"Value.Field":           mField,
	"Value.FieldByIndex":    mFieldAll,
	"Value.FieldByIndexErr": mFieldAll,
	"Value.FieldByName":     mFieldAll,
	"Value.FieldByNameFunc": mFieldFunc,
	"Value.Index":           mIndex,
	"Value.MapIndex":        mMapIndex,
	"Value.MapKeys":         mMapKeys,
	"Value.MapRange":        mMapRange,
	"MapIter.Key":           mIterKey,
	"MapIter.Value":         mIterValue,
	"MapIter.Reset":         mIterReset,
	"MapIter.Next":          mNoop,
	"Value.SetIterKey":      mSetIterKey,
	"Value.SetIterValue":    mSetIterValue,
	"Value.Interface":       mInterface,
	"Value.Set":             mSet,
	"Value.SetMapIndex":     mSetMapIndex,
	"Value.Send":            mSend,
	"Value.TrySend":         mSend,
	"Value.Recv":            mRecv,
	"Value.TryRecv":         mRecv,
	"Value.Call":            mCall,
	"Value.CallSlice":       mCallSlice,
	"Value.Method":          mMethod,
	"Value.MethodByName":    mMethodByName,
	"Value.Addr":            mAddr,
	"Value.Type":            mType,
	"Value.Slice":           mSlice,
	"Value.Slice3":          mSlice,
	"Value.String":          mString,
	"Value.SetString":       mSetString,
	"Value.SetPointer":      mSetPointer,
	"Value.Pointer":         mPointer,
	"Value.UnsafeAddr":      mPointer,
	"Value.UnsafePointer":   mPointer,
	"Value.InterfaceData":   mPointer,
	"rtype.Elem":            mTElem,
	"rtype.Key":             mTKey,
	"rtype.In":              mTIn,
	"rtype.Out":             mTOut,
	"rtype.FieldByNameFunc": mTFieldFunc,
	"rtype.Field":           mNoop,
	"rtype.FieldByIndex":    mNoop,
	"rtype.FieldByName":     mNoop,
	"Value.Bool":            mNoop,
	"Value.Bytes":           mNoop,
	"Value.CanAddr":         mNoop,
	"Value.CanComplex":      mNoop,
	"Value.CanConvert":      mNoop,
	"Value.CanFloat":        mNoop,
	"Value.CanInt":          mNoop,
	"Value.CanInterface":    mNoop,
	"Value.CanSet":          mNoop,
	"Value.CanUint":         mNoop,
	"Value.Cap":             mNoop,
	"Value.Clear":           mNoop,
	"Value.Close":           mNoop,
	"Value.Comparable":      mNoop,
	"Value.Complex":         mNoop,
	"Value.Equal":           mNoop,
	"Value.Float":           mNoop,
	"Value.Grow":            mNoop,
	"Value.Int":             mNoop,
	"Value.IsNil":           mNoop,
	"Value.IsValid":         mNoop,
	"Value.IsZero":          mNoop,
	"Value.Kind":            mNoop,
	"Value.Len":             mNoop,
	"Value.NumField":        mNoop,
	"Value.NumMethod":       mNoop,
	"Value.OverflowComplex": mNoop,
	"Value.OverflowFloat":   mNoop,
	"Value.OverflowInt":     mNoop,
	"Value.OverflowUint":    mNoop,
	"Value.SetBool":         mNoop,
	"Value.SetBytes":        mNoop,
	"Value.SetCap":          mNoop,
	"Value.SetComplex":      mNoop,
	"Value.SetFloat":        mNoop,
	"Value.SetInt":          mNoop,
	"Value.SetLen":          mNoop,
	"Value.SetUint":         mNoop,
	"Value.SetZero":         mNoop,
	"Value.Uint":            mNoop,
	"rtype.Align":           mNoop,
	"rtype.AssignableTo":    mNoop,
	"rtype.Bits":            mNoop,
	"rtype.CanSeq":          mNoop,
	"rtype.CanSeq2":         mNoop,
	"rtype.ChanDir":         mNoop,
	"rtype.Comparable":      mNoop,
	"rtype.ConvertibleTo":   mNoop,
	"rtype.FieldAlign":      mNoop,
	"rtype.Implements":      mNoop,
	"rtype.IsVariadic":      mNoop,
	"rtype.Kind":            mNoop,
	"rtype.Len":             mNoop,
	"rtype.Name":            mNoop,
	"rtype.NumField":        mNoop,
	"rtype.NumIn":           mNoop,
	"rtype.NumMethod":       mNoop,
	"rtype.NumOut":          mNoop,
	"rtype.OverflowComplex": mNoop,
	"rtype.OverflowFloat":   mNoop,
	"rtype.OverflowInt":     mNoop,
	"rtype.OverflowUint":    mNoop,
	"rtype.PkgPath":         mNoop,
	"rtype.Size":            mNoop,
	"rtype.String":          mNoop,
}

// reflName returns the name of the reflect function fn without its
// package, with the methods of *Value, *rtype and *MapIter as those of
// the types.
func reflName(name string) string {
	for _, p := range []string{"reflect.", "internal/reflectlite."} {
		if strings.HasPrefix(name, p) {
			name = name[len(p):]
			break
		}
	}
	for _, t := range []string{"Value", "rtype", "MapIter"} {
		if strings.HasPrefix(name, "(*"+t+").") {
			return t + name[len(t)+3:]
		}
	}
	return name
}

// A reflCallSite is a call of reflect's API that a model handles.
type reflCallSite struct {
	model         uint8
	args, results []int32 // the receiver first
	caller        loader.Sym
	rtype         loader.Sym // the dynamic type of the callee package's Types

	// For calls of Values: the values passed, the nodes of the results,
	// and the slice of result Values.
	in    int32
	outs  []int32
	outs0 int32
	vs    int32
	bound map[[2]int32]bool

	// For Method and MethodByName: per receiver node and type, the node
	// of its method values, or for interfaces of its dynamic Values.
	mv map[[2]int32]int32
}

// A reflCon is the constraint cRefl.
type reflCon struct {
	op   uint8
	site *reflCallSite
	dst  int32
	n    int32
	t    loader.Sym
	part int32
	flag int32
}

type reflConKey struct {
	n  int32
	rc reflCon
}

// A boxJoin is what the constraint rValOf has met of the interface it is
// on: the types that stand for their pointees, and the pointees.
type boxJoin struct {
	types []loader.Sym
	boxes []int32
}

// Constraint ops.
const (
	rOp       uint8 = iota // the model of site on the Values the node holds
	rValOf                 // dst := Values of the dynamic values the interface holds
	rPart                  // dst := Values of type t of part of the containers the node holds
	rWrite                 // what the Values the node holds refer to is written to n, of type t
	rObjWrite              // the Values at site's args are written to the parts of the containers the node holds
	rRead                  // dst := what the Values the node holds refer to, as interface values
	rCall                  // site calls the funcs the node holds, of type t
	rTypeOf                // dst := Types of the dynamic types the interface holds
	rCopy                  // the elements of the containers the Values the node holds refer to are copied to n
)

// mbnSite is a MethodByName of the template evaluator, whose names are
// those the texts look up.
type mbnSite struct {
	site *reflCallSite
	m    int32
	n    int32
	t    loader.Sym
}

// reflInit puts the types of reflect.Type's dynamic values in R: the
// Types reflect's API gives are R's, and their methods are called through
// the interface.
func (s *flowSolver) reflInit() {
	s.empty = s.newNode()
	s.reflSites = map[int32]*reflCallSite{}
	s.reflNew = map[loader.Sym]int32{}
	s.kinds = map[loader.Sym]uint8{}
	s.ltrack = map[loader.Sym]bool{}
	s.locT = map[loader.Sym]bool{}
	s.reflDedup = map[reflConKey]bool{}
	s.boxJoins = map[int32]*boxJoin{}
	for _, name := range []string{"type:*reflect.rtype", "type:internal/reflectlite.rtype"} {
		if t := s.ldr.Lookup(name, 0); t != 0 {
			s.addTo(s.R, s.label(flabel{kind: lType, sym: t}))
		}
	}
}

// reflFn reports whether fn is a function of reflect or
// internal/reflectlite.
func (s *flowSolver) reflFn(fn loader.Sym) bool {
	p := symPkg(s.ldr.SymName(fn))
	return p == "reflect" || p == "internal/reflectlite"
}

// reflKey reports whether the field key k is a struct type of the reflect
// packages: reflect's code fills its fields (a Method's Func, a
// StructField's Type) in ways the summaries do not follow, and reads them
// (a SelectCase's values), so they are R's both ways.
func (s *flowSolver) reflKey(k int32) bool {
	name := s.nameStr[k]
	return strings.HasPrefix(name, "reflect.") || strings.HasPrefix(name, "internal/reflectlite.")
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
	name := s.ldr.SymName(fn)
	m := reflModels[reflName(name)]
	if m == mNone || len(args) == 0 && m != mNoop {
		s.reflEscape(args, call.results)
		return
	}
	site := &reflCallSite{model: m, args: args, results: call.results, caller: call.caller}
	rt := "type:*reflect.rtype"
	if strings.HasPrefix(name, "internal/reflectlite.") {
		rt = "type:internal/reflectlite.rtype"
	}
	site.rtype = s.ldr.Lookup(rt, 0)
	s.reflSetup(site)
}

// reflEscape models a call of reflect that does what reflection can.
func (s *flowSolver) reflEscape(args, results []int32) {
	for _, a := range args {
		if a >= 0 {
			s.edge(a, s.R)
		}
	}
	for _, r := range results {
		if r >= 0 {
			s.addTo(r, s.rl)
		}
	}
}

func (s *flowSolver) arg(site *reflCallSite, i int) int32 {
	if i < len(site.args) {
		return site.args[i]
	}
	return -1
}

func (s *flowSolver) res(site *reflCallSite, i int) int32 {
	if i < len(site.results) {
		return site.results[i]
	}
	return -1
}

func (s *flowSolver) reflCons1(n int32, rc reflCon) {
	if n < 0 {
		return
	}
	key := reflConKey{s.find(n), rc}
	if s.reflDedup[key] {
		return
	}
	s.reflDedup[key] = true
	ci := int32(len(s.reflCons))
	s.reflCons = append(s.reflCons, rc)
	s.addCons(n, fcons{kind: cRefl, a: ci})
}

// reflSetup attaches the model of site to its args.
func (s *flowSolver) reflSetup(site *reflCallSite) {
	a0, r0 := s.arg(site, 0), s.res(site, 0)
	switch site.model {
	case mNoop:
		// Strings reflection gives back, as type names, can be anything.
		for _, r := range site.results {
			if r >= 0 {
				s.strSeeds = append(s.strSeeds, [2]int32{r, s.topStr})
			}
		}
		return
	case mValueOf:
		s.reflCons1(a0, reflCon{op: rValOf, dst: r0})
		return
	case mTypeOf:
		s.typeResult(site, r0)
		s.reflCons1(a0, reflCon{op: rTypeOf, dst: r0})
		return
	case mMapRange:
		if a0 >= 0 && r0 >= 0 {
			s.edge(a0, r0)
		}
		return
	case mIterReset:
		if a1 := s.arg(site, 1); a1 >= 0 && a0 >= 0 {
			s.edge(a1, a0)
		}
		return
	case mFieldFunc, mTFieldFunc, mMakeFunc:
		if a1 := s.arg(site, 1); a1 >= 0 {
			s.edge(a1, s.R)
		}
	case mPointer:
		if s.all {
			s.reflEscape(site.args, nil)
		}
		return
	case mString:
		if r0 >= 0 {
			s.strSeeds = append(s.strSeeds, [2]int32{r0, s.topStr})
		}
	case mTElem, mTKey, mTIn, mTOut, mPtrTo:
		s.typeResult(site, r0)
	}
	s.reflCons1(a0, reflCon{op: rOp, site: site})
}

// typeResult gives r the dynamic type of the Types of site's package.
func (s *flowSolver) typeResult(site *reflCallSite, r int32) {
	if r >= 0 && site.rtype != 0 {
		s.addTo(r, s.label(flabel{kind: lType, sym: site.rtype}))
	}
}

// Types.

func (s *flowSolver) kind(t loader.Sym) abi.Kind {
	if t == 0 {
		return abi.Invalid
	}
	if k, ok := s.kinds[t]; ok {
		return abi.Kind(k)
	}
	k := abi.Invalid
	if p := s.ldr.Data(t); len(p) > 0 && s.ldr.IsGoType(t) {
		k = decodetypeKind(s.ctxt.Arch, p)
	}
	s.kinds[t] = uint8(k)
	return k
}

func (s *flowSolver) elemOf(t loader.Sym) loader.Sym {
	switch s.kind(t) {
	case abi.Pointer, abi.Slice, abi.Array, abi.Chan:
		return decodetypePtrElem(s.ldr, s.ctxt.Arch, t)
	case abi.Map:
		return decodetypeMapValue(s.ldr, s.ctxt.Arch, t)
	}
	return 0
}

func (s *flowSolver) keyOf(t loader.Sym) loader.Sym {
	if s.kind(t) == abi.Map {
		return decodetypeMapKey(s.ldr, s.ctxt.Arch, t)
	}
	return 0
}

// handle reports whether t is a type the summaries track as a handle.
func (s *flowSolver) handle(t loader.Sym) bool {
	switch s.ldr.SymName(t) {
	case "type:reflect.Value", "type:reflect.MapIter", "type:internal/reflectlite.Value":
		return true
	}
	return false
}

// tracked reports whether values of type t carry labels, as the compiler
// decides it; unknown types do.
func (s *flowSolver) tracked(t loader.Sym) bool {
	if t == 0 {
		return true
	}
	if r, ok := s.ltrack[t]; ok {
		return r
	}
	s.ltrack[t] = false
	r := false
	switch s.kind(t) {
	case abi.Interface, abi.Func, abi.String, abi.Invalid:
		r = true
	case abi.Pointer:
		e := s.elemOf(t)
		r = (s.kind(e) != abi.Struct || s.handle(e)) && s.tracked(e)
	case abi.Slice, abi.Array, abi.Chan:
		r = s.tracked(s.elemOf(t))
	case abi.Map:
		r = s.tracked(s.keyOf(t)) || s.tracked(s.elemOf(t))
	case abi.Struct:
		r = s.handle(t)
	}
	s.ltrack[t] = r
	return r
}

// byref reports whether a value of type t stands for what it points to.
func (s *flowSolver) byref(t loader.Sym) bool {
	switch s.kind(t) {
	case abi.Pointer:
		return s.tracked(t)
	case abi.Array:
		return s.byref(s.elemOf(t))
	}
	return false
}

// at returns the node a Value of type t refers to, if n holds the value.
func (s *flowSolver) at(n int32, t loader.Sym) int32 {
	if t != 0 && !s.tracked(t) {
		return s.empty
	}
	return n
}

// ptrTo returns the type *t, or 0 if it is not linked.
func (s *flowSolver) ptrTo(t loader.Sym) loader.Sym {
	name, ok := strings.CutPrefix(s.ldr.SymName(t), "type:")
	if !ok {
		return 0
	}
	return s.ldr.Lookup("type:*"+name, 0)
}

// val returns the Value of type t (*t with valPtr) that refers to n.
func (s *flowSolver) val(n int32, t loader.Sym, flag int32) int32 {
	if n != s.empty {
		n = s.find(n)
	}
	return s.label(flabel{kind: lVal, node: n, sym: t, name: flag})
}

// ptrVal returns the Value of type *t that refers to n.
func (s *flowSolver) ptrVal(n int32, t loader.Sym) int32 {
	if p := s.ptrTo(t); p != 0 {
		return s.val(n, p, 0)
	}
	return s.val(n, t, valPtr)
}

// valRef returns what the label l, in a Value's place, refers to.
func (s *flowSolver) valRef(l int32) (n int32, t loader.Sym, flag int32, ok bool) {
	switch lab := s.labels[l]; lab.kind {
	case lVal:
		return lab.node, lab.sym, lab.name, true
	case lR, lTop:
		return s.R, 0, 0, true
	}
	return 0, 0, 0, false
}

func (s *flowSolver) isR(n int32) bool { return n != s.empty && s.find(n) == s.find(s.R) }

// addTo adds the label l to n, unless n is -1, a value that carries none.
func (s *flowSolver) addTo(n, l int32) {
	if n >= 0 {
		s.addLabel(n, l)
	}
}

// readRef flows what m holds into dst.
func (s *flowSolver) readRef(m, dst int32) {
	switch {
	case m == s.empty || dst < 0:
	case s.isR(m):
		s.addTo(dst, s.rl)
	default:
		s.edge(m, dst)
	}
}

// write flows the value of type u (*u with valPtr uflag) at m into n, a
// location of type t, or of an interface type if t is 0.
func (s *flowSolver) write(n int32, t loader.Sym, m int32, u loader.Sym, uflag int32) {
	iface := t == 0 || s.kind(t) == abi.Interface
	switch {
	case n == s.empty:
		if t != u && s.kind(t) == abi.Struct && s.kind(u) == abi.Struct && s.sameStruct(t, u) {
			s.structConv(s.typeKey(u), s.typeKey(t))
		}
		return
	case s.isR(n):
		if m != s.empty && !s.isR(m) {
			if s.byref(u) || uflag != 0 {
				s.joinR(m)
			} else {
				s.edge(m, s.R)
			}
		}
		if u != 0 && uflag == 0 && s.kind(u) != abi.Interface {
			s.addTo(s.R, s.label(flabel{kind: lType, sym: u}))
		}
		return
	case s.isR(m):
		if s.byref(t) {
			s.joinR(n)
		} else {
			s.addTo(n, s.rl)
		}
		return
	}
	if iface && u != 0 && uflag == 0 && s.kind(u) != abi.Interface {
		s.addTo(n, s.label(flabel{kind: lType, sym: u}))
	}
	switch {
	case m == s.empty:
	case s.byref(t):
		s.union(n, m)
	case iface && (s.byref(u) || uflag != 0):
		s.addTo(n, s.label(flabel{kind: lBox, node: m}))
	default:
		s.edge(m, n)
	}
}

// sameStruct reports whether the struct types t and u have the same
// fields, as Set needs.
func (s *flowSolver) sameStruct(t, u loader.Sym) bool {
	ldr, arch := s.ldr, s.ctxt.Arch
	n := decodetypeStructFieldCount(ldr, arch, t)
	if n != decodetypeStructFieldCount(ldr, arch, u) {
		return false
	}
	for i := 0; i < n; i++ {
		if decodetypeStructFieldName(ldr, arch, t, i) != decodetypeStructFieldName(ldr, arch, u, i) ||
			decodetypeStructFieldType(s.ctxt, arch, t, i) != decodetypeStructFieldType(s.ctxt, arch, u, i) ||
			decodetypeStructFieldEmbedded(ldr, arch, t, i) != decodetypeStructFieldEmbedded(ldr, arch, u, i) {
			return false
		}
	}
	return true
}

func (s *flowSolver) boxJoin(ci int32) *boxJoin {
	j := s.boxJoins[ci]
	if j == nil {
		j = &boxJoin{}
		s.boxJoins[ci] = j
	}
	return j
}

// reflApply applies the cRefl constraint ci of node n to its label l.
func (s *flowSolver) reflApply(n, ci, l int32) {
	rc := s.reflCons[ci]
	lab := s.labels[l]
	switch rc.op {
	case rOp:
		if m, t, flag, ok := s.valRef(l); ok {
			s.valueOp(rc.site, l, m, t, flag)
		} else if lab.kind == lRType {
			s.typeOp(rc.site, lab.sym)
		}
	case rValOf:
		// A pointer that stands for its pointee is in the interface as
		// its type and a box of the pointee.
		switch lab.kind {
		case lType:
			t := lab.sym
			if s.kind(t) != abi.Pointer || !s.byref(t) {
				s.addTo(rc.dst, s.val(s.at(n, t), t, 0))
				break
			}
			j := s.boxJoin(ci)
			j.types = append(j.types, t)
			for _, b := range j.boxes {
				s.addTo(rc.dst, s.val(b, t, 0))
			}
		case lBox:
			j := s.boxJoin(ci)
			j.boxes = append(j.boxes, lab.node)
			for _, t := range j.types {
				s.addTo(rc.dst, s.val(lab.node, t, 0))
			}
		case lR, lTop:
			s.addTo(rc.dst, s.rl)
		}
	case rPart:
		switch lab.kind {
		case lObj:
			if s.partFits(l, rc.part, -1) {
				s.addTo(rc.dst, s.val(s.at(s.part(l, int(rc.part)), rc.t), rc.t, 0))
			}
		case lR, lTop:
			s.addTo(rc.dst, s.rl)
		}
	case rWrite:
		m, u, flag, ok := s.valRef(l)
		switch {
		case !ok:
		case rc.flag != valPtr:
			s.write(rc.n, rc.t, m, u, flag)
		case rc.n != s.empty && m != s.empty:
			// A pointer whose type is not linked.
			s.union(rc.n, m)
		}
	case rObjWrite:
		switch lab.kind {
		case lObj:
			site := rc.site
			if site.model == mSetMapIndex {
				t := rc.t
				if s.partFits(l, flowsum.PartKey, -1) {
					s.reflCons1(s.arg(site, 1), reflCon{op: rWrite, n: s.at(s.part(l, flowsum.PartKey), s.keyOf(t)), t: s.keyOf(t)})
					s.reflCons1(s.arg(site, 2), reflCon{op: rWrite, n: s.at(s.part(l, flowsum.PartVal), s.elemOf(t)), t: s.elemOf(t)})
				}
				return
			}
			if s.partFits(l, flowsum.PartElem, -1) {
				et := s.elemOf(rc.t)
				s.reflCons1(rc.dst, reflCon{op: rWrite, n: s.at(s.part(l, flowsum.PartElem), et), t: et})
			}
		case lR, lTop:
			s.reflEscape(rc.site.args[1:], nil)
		}
	case rRead:
		if m, u, flag, ok := s.valRef(l); ok {
			s.write(rc.dst, 0, m, u, flag)
		}
	case rCall:
		s.callValue(rc.site, n, rc.t, l)
	case rTypeOf:
		switch lab.kind {
		case lType:
			s.addTo(rc.dst, s.label(flabel{kind: lRType, sym: lab.sym}))
		case lR, lTop:
			s.addTo(rc.dst, s.rl)
		}
	case rCopy:
		if m, _, _, ok := s.valRef(l); ok && m != s.empty {
			if s.isR(m) || s.isR(rc.n) {
				s.joinR(m)
				s.joinR(rc.n)
				return
			}
			s.copyElems(rc.n, m)
		}
	}
}

// valueOp applies the model of site to the Value label l of its first
// arg, which refers to n, of type t (*t with valPtr flag).
func (s *flowSolver) valueOp(site *reflCallSite, l, n int32, t loader.Sym, flag int32) {
	r0 := s.res(site, 0)
	if s.isR(n) {
		if (site.model == mCall || site.model == mCallSlice) && s.kind(t) == abi.Func && flag == 0 {
			// R's results, of their types.
			s.callSite(site)
			s.edge(site.in, s.R)
			p := s.ldr.Data(t)
			relocs := s.ldr.Relocs(t)
			for j := 0; j < decodetypeFuncOutCount(s.ctxt.Arch, p) && site.outs0 != 0; j++ {
				ot := decodetypeFuncOutType(s.ldr, s.ctxt.Arch, t, &relocs, j)
				s.addTo(site.outs0, s.val(s.at(s.R, ot), ot, 0))
			}
			return
		}
		s.reflEscape(site.args[1:], site.results)
		return
	}
	k := s.kind(t)
	if flag == valPtr {
		k = abi.Pointer
	}
	switch site.model {
	case mIndirect:
		if k != abi.Pointer {
			s.addTo(r0, l)
			return
		}
		fallthrough
	case mElem:
		switch {
		case flag == valPtr:
			s.addTo(r0, s.val(s.at(n, t), t, 0))
		case k == abi.Interface:
			s.reflCons1(n, reflCon{op: rValOf, dst: r0})
		case k == abi.Pointer:
			e := s.elemOf(t)
			if s.tracked(t) {
				s.addTo(r0, s.val(n, e, 0))
			} else {
				s.addTo(r0, s.val(s.empty, e, 0))
			}
		}
	case mField, mFieldAll, mFieldFunc:
		if k == abi.Struct && flag == 0 {
			s.fields1(r0, t, site.model != mField, map[loader.Sym]bool{})
		}
	case mIndex:
		switch k {
		case abi.Slice:
			s.reflCons1(n, reflCon{op: rPart, dst: r0, part: flowsum.PartElem, t: s.elemOf(t)})
		case abi.Array:
			e := s.elemOf(t)
			s.addTo(r0, s.val(s.at(n, e), e, 0))
		case abi.String:
			s.addTo(r0, s.val(s.empty, s.ldr.Lookup("type:uint8", 0), 0))
		}
	case mMapIndex, mIterValue:
		if k == abi.Map {
			s.reflCons1(n, reflCon{op: rPart, dst: r0, part: flowsum.PartVal, t: s.elemOf(t)})
		}
	case mIterKey:
		if k == abi.Map {
			s.reflCons1(n, reflCon{op: rPart, dst: r0, part: flowsum.PartKey, t: s.keyOf(t)})
		}
	case mMapKeys:
		if k == abi.Map && r0 >= 0 {
			o := s.label(flabel{kind: lObj, sym: s.ldr.Lookup("type:[]reflect.Value", 0), node: r0})
			s.addTo(r0, o)
			s.reflCons1(n, reflCon{op: rPart, dst: s.part(o, flowsum.PartElem), part: flowsum.PartKey, t: s.keyOf(t)})
		}
	case mSetIterKey, mSetIterValue:
		// The iterator's key or value, then Set.
		if site.vs == 0 {
			site.vs = s.newNode()
			m := mIterKey
			if site.model == mSetIterValue {
				m = mIterValue
			}
			it := &reflCallSite{model: m, args: []int32{s.arg(site, 1)}, results: []int32{site.vs}, caller: site.caller, rtype: site.rtype}
			s.reflCons1(it.args[0], reflCon{op: rOp, site: it})
		}
		s.reflCons1(site.vs, reflCon{op: rWrite, n: n, t: t})
	case mInterface:
		if r0 < 0 {
			return
		}
		switch {
		case flag == valPtr:
			if s.tracked(t) && n != s.empty {
				s.addTo(r0, s.label(flabel{kind: lBox, node: n}))
			}
			return
		case k == abi.Interface:
			s.readRef(n, r0)
			return
		case s.byref(t):
			s.addTo(r0, s.label(flabel{kind: lBox, node: n}))
		default:
			s.readRef(n, r0)
		}
		if t != 0 {
			s.addTo(r0, s.label(flabel{kind: lType, sym: t}))
		}
	case mSet:
		s.reflCons1(s.arg(site, 1), reflCon{op: rWrite, n: n, t: t, flag: flag})
	case mSetMapIndex:
		if k == abi.Map {
			s.reflCons1(n, reflCon{op: rObjWrite, site: site, t: t})
		}
	case mSend:
		if k == abi.Chan {
			s.reflCons1(n, reflCon{op: rObjWrite, site: site, dst: s.arg(site, 1), t: t})
		}
	case mRecv:
		if k == abi.Chan {
			s.reflCons1(n, reflCon{op: rPart, dst: r0, part: flowsum.PartElem, t: s.elemOf(t)})
		}
	case mCall, mCallSlice:
		if k == abi.Func {
			s.callSite(site)
			s.reflCons1(n, reflCon{op: rCall, site: site, t: t})
		}
	case mMethod, mMethodByName:
		s.methods1(site, n, t, flag)
	case mAddr:
		if k == abi.Struct || !s.tracked(t) {
			s.addTo(r0, s.ptrVal(s.empty, t))
		} else {
			s.addTo(r0, s.ptrVal(n, t))
		}
	case mType:
		s.typeResult(site, r0)
		switch {
		case flag == valPtr:
			s.addTo(r0, s.rl)
		case t != 0:
			s.addTo(r0, s.label(flabel{kind: lRType, sym: t}))
		}
	case mSlice:
		// Slice panics on the other kinds.
		switch {
		case k == abi.Slice || k == abi.String:
			s.addTo(r0, l)
		case k == abi.Array || t == 0:
			s.joinR(n)
			s.addTo(r0, s.rl)
		}
	case mString:
		if k == abi.String {
			s.readRef(n, r0)
		}
	case mSetString:
		if a1 := s.arg(site, 1); a1 >= 0 && k == abi.String && n != s.empty {
			s.edge(a1, n)
		}
	case mSetPointer:
		if n != s.empty && s.all && (k == abi.UnsafePointer || t == 0) {
			s.joinR(n)
		}
	case mAppend, mAppendSlice:
		if k != abi.Slice || r0 < 0 {
			return
		}
		a := s.reflNode(site, &site.in)
		s.readRef(n, a)
		s.addTo(a, s.label(flabel{kind: lObj, sym: t, node: a}))
		s.addTo(r0, s.val(a, t, 0))
		if site.model == mAppend {
			a1 := s.arg(site, 1)
			if a1 < 0 {
				return
			}
			if site.vs == 0 {
				site.vs = s.newNode()
				s.addCons(a1, fcons{kind: cLoad, a: site.vs, b: flowsum.PartElem, t: -1})
			}
			s.reflCons1(a, reflCon{op: rObjWrite, site: site, dst: site.vs, t: t})
		} else {
			s.reflCons1(s.arg(site, 1), reflCon{op: rCopy, n: a})
		}
	case mCopy:
		if n != s.empty {
			s.reflCons1(s.arg(site, 1), reflCon{op: rCopy, n: n})
		}
	}
}

// reflNode returns the node *p of site, made on first use.
func (s *flowSolver) reflNode(site *reflCallSite, p *int32) int32 {
	if *p == 0 {
		*p = s.newNode()
	}
	return *p
}

// fields1 gives r0 the Values of the fields of the struct type t, and with
// all of the structs its fields hold or point to.
func (s *flowSolver) fields1(r0 int32, t loader.Sym, all bool, seen map[loader.Sym]bool) {
	if r0 < 0 || seen[t] {
		return
	}
	seen[t] = true
	ldr, arch := s.ldr, s.ctxt.Arch
	key := s.typeKey(t)
	for i, nf := 0, decodetypeStructFieldCount(ldr, arch, t); i < nf; i++ {
		ft := decodetypeStructFieldType(s.ctxt, arch, t, i)
		n := s.empty
		if s.tracked(ft) {
			n = s.field(key, int32(i))
		}
		s.addTo(r0, s.val(n, ft, 0))
		if !all {
			continue
		}
		switch s.kind(ft) {
		case abi.Struct:
			s.fields1(r0, ft, all, seen)
		case abi.Pointer:
			if e := s.elemOf(ft); s.kind(e) == abi.Struct {
				s.addTo(r0, s.val(s.empty, e, 0))
				s.fields1(r0, e, all, seen)
			}
		}
	}
}

// typeOp applies the model of site to the Type of t its first arg holds.
func (s *flowSolver) typeOp(site *reflCallSite, t loader.Sym) {
	r0 := s.res(site, 0)
	if r0 < 0 {
		return
	}
	rtype := func(t loader.Sym) {
		if t != 0 {
			s.addTo(r0, s.label(flabel{kind: lRType, sym: t}))
		}
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	switch site.model {
	case mTElem:
		rtype(s.elemOf(t))
	case mTKey:
		rtype(s.keyOf(t))
	case mTIn, mTOut:
		if s.kind(t) != abi.Func {
			return
		}
		p := ldr.Data(t)
		relocs := ldr.Relocs(t)
		if site.model == mTIn {
			for i := 0; i < decodetypeFuncInCount(arch, p); i++ {
				rtype(decodetypeFuncInType(ldr, arch, t, &relocs, i))
			}
		} else {
			for i := 0; i < decodetypeFuncOutCount(arch, p); i++ {
				rtype(decodetypeFuncOutType(ldr, arch, t, &relocs, i))
			}
		}
	case mPtrTo:
		if p := s.ptrTo(t); p != 0 {
			rtype(p)
		} else {
			s.addTo(r0, s.rl)
		}
	case mNew:
		n := s.empty
		if s.kind(t) != abi.Struct && s.tracked(t) {
			n = s.newOf(t)
		}
		s.addTo(r0, s.ptrVal(n, t))
	case mZero:
		s.addTo(r0, s.val(s.empty, t, 0))
	case mMake:
		switch s.kind(t) {
		case abi.Slice, abi.Map, abi.Chan:
			s.addTo(r0, s.val(s.newOf(t), t, 0))
		}
	case mMakeFunc:
		if s.kind(t) == abi.Func {
			f := s.reflNode(site, &site.in)
			s.addTo(f, s.top)
			s.addTo(r0, s.val(f, t, 0))
		}
	}
}

// newOf returns the node of what reflection makes of type t: for a slice,
// map or chan type, a container of its own.
func (s *flowSolver) newOf(t loader.Sym) int32 {
	if n, ok := s.reflNew[t]; ok {
		return n
	}
	n := s.newNode()
	s.reflNew[t] = n
	switch s.kind(t) {
	case abi.Slice, abi.Map, abi.Chan:
		s.addTo(n, s.label(flabel{kind: lObj, sym: t, node: -4}))
	}
	return n
}

// Calls.

// callSite makes the nodes of a call of Values at site: what its args
// refer to, and its results.
func (s *flowSolver) callSite(site *reflCallSite) {
	if site.in != 0 {
		return
	}
	site.in = s.newNode()
	site.bound = map[[2]int32]bool{}
	if a1 := s.arg(site, 1); a1 >= 0 {
		vs := s.newNode()
		s.addCons(a1, fcons{kind: cLoad, a: vs, b: flowsum.PartElem, t: -1})
		s.reflCons1(vs, reflCon{op: rRead, dst: site.in})
	}
	if r0 := s.res(site, 0); r0 >= 0 {
		o := s.label(flabel{kind: lObj, sym: s.ldr.Lookup("type:[]reflect.Value", 0), node: r0})
		s.addTo(r0, o)
		site.outs0 = s.part(o, flowsum.PartElem)
	}
}

// callValue calls what the label l of n, a func of type t, is.
func (s *flowSolver) callValue(site *reflCallSite, n int32, t loader.Sym, l int32) {
	lab := s.labels[l]
	switch lab.kind {
	case lFunc:
		s.bindValue(site, l, lab.sym, -1, -1, t)
	case lMethod:
		s.bindValue(site, l, lab.sym, lab.node, -1, t)
	case lIMethod:
		s.bindValue(site, l, 0, lab.node, lab.name, t)
	case lR, lTop:
		s.edge(site.in, s.R)
		if site.outs0 != 0 {
			s.addTo(site.outs0, s.rl)
		}
	}
}

// bindValue binds the call of Values at site to fn, with receiver recv if
// not -1, or to the method named name of recv's types if fn is 0.
func (s *flowSolver) bindValue(site *reflCallSite, l int32, fn loader.Sym, recv, name int32, t loader.Sym) {
	key := [2]int32{l, int32(t)}
	if site.bound[key] {
		return
	}
	site.bound[key] = true
	ldr, arch := s.ldr, s.ctxt.Arch
	p := ldr.Data(t)
	relocs := ldr.Relocs(t)
	nin, nout := decodetypeFuncInCount(arch, p), decodetypeFuncOutCount(arch, p)
	if fn != 0 && s.reflFn(fn) {
		// Reflection calling reflect's API, which R models: the receiver
		// and the args are R's, and the results are R's Values.
		if recv >= 0 {
			if strings.Contains(ldr.SymName(fn), ".(*") {
				s.joinR(recv)
			} else {
				s.edge(recv, s.R)
			}
		}
		if nin > 0 {
			s.edge(site.in, s.R)
		}
		for j := 0; j < nout && site.outs0 != 0; j++ {
			ot := decodetypeFuncOutType(ldr, arch, t, &relocs, j)
			s.addTo(site.outs0, s.val(s.at(s.R, ot), ot, 0))
		}
		return
	}
	args := make([]int32, nin)
	for i := range args {
		args[i] = site.in
	}
	if nin > 0 && decodetypeFuncDotdotdot(arch, p) && site.model == mCall {
		vs := s.newNode()
		o := s.label(flabel{kind: lObj, sym: decodetypeFuncInType(ldr, arch, t, &relocs, nin-1), node: vs})
		s.addTo(vs, o)
		s.edge(site.in, s.part(o, flowsum.PartElem))
		args[nin-1] = vs
	}
	for len(site.outs) < nout {
		site.outs = append(site.outs, s.newNode())
	}
	results := site.outs[:nout]
	for j := 0; j < nout; j++ {
		ot := decodetypeFuncOutType(ldr, arch, t, &relocs, j)
		if site.outs0 != 0 {
			s.addTo(site.outs0, s.val(s.at(results[j], ot), ot, 0))
		}
	}
	c := s.site(args, results, name, false)
	s.calls[c].caller = site.caller
	s.calls[c].byRefl = true
	if fn == 0 {
		s.addCons(recv, fcons{kind: cCallIface, a: c})
		return
	}
	s.call(c, fn, recv)
}

// methods1 gives the result of the Method or MethodByName at site the
// method values of n, of type t.
func (s *flowSolver) methods1(site *reflCallSite, n int32, t loader.Sym, flag int32) {
	r0 := s.res(site, 0)
	if r0 < 0 || flag == valPtr {
		return
	}
	if t == 0 && n == s.empty {
		s.addTo(r0, s.rl)
		return
	}
	iface := t == 0 || s.kind(t) == abi.Interface
	key := [2]int32{n, int32(t)}
	if n != s.empty {
		key[0] = s.find(n)
	}
	if iface {
		key[1] = 0
	}
	if site.mv == nil {
		site.mv = map[[2]int32]int32{}
	}
	if _, ok := site.mv[key]; ok {
		return
	}
	m := s.newNode()
	site.mv[key] = m
	if iface {
		s.reflCons1(n, reflCon{op: rValOf, dst: m})
		s.reflCons1(m, reflCon{op: rOp, site: site})
		return
	}
	if site.model == mMethodByName && s.ldr.SymName(site.caller) == "text/template.(*state).evalField" {
		s.mbn = append(s.mbn, mbnSite{site: site, m: m, n: n, t: t})
		s.methodValues(site, m, n, t, s.reflAll[t], nil)
		return
	}
	s.methodValues(site, m, n, t, true, nil)
}

// methodValues gives m the method values of n, of type t, that reflection
// can find: all exported methods, or those named in s.reflNames (in names
// if not nil), and the result of site their Values.
func (s *flowSolver) methodValues(site *reflCallSite, m, n int32, t loader.Sym, all bool, names []int32) {
	r0 := s.res(site, 0)
	for _, me := range s.methodsOf(t) {
		if !exported(s.nameStr[me.name]) {
			continue
		}
		if !all {
			ok := s.reflNames[me.name]
			if names != nil {
				ok = false
				for _, nm := range names {
					ok = ok || nm == me.name
				}
			}
			if !ok {
				continue
			}
		}
		fn := me.tfn
		if fn == 0 {
			fn = me.ifn
		}
		if fn == 0 {
			continue
		}
		mv := s.label(flabel{kind: lMethod, sym: fn, node: n})
		if s.reflFn(fn) && me.mtyp != 0 {
			// A method of reflect's API, which R models.
			s.addTo(s.R, mv)
			s.addTo(r0, s.val(s.R, me.mtyp, 0))
			continue
		}
		if me.mtyp == 0 {
			s.addTo(s.R, mv)
			s.addTo(r0, s.rl)
			continue
		}
		s.addTo(m, mv)
		s.addTo(r0, s.val(m, me.mtyp, 0))
	}
}

// reflMBN gives the template evaluator's MethodByName the methods the
// names or types reflection can call now have.
func (s *flowSolver) reflMBN(names []int32) {
	for _, b := range s.mbn {
		if s.reflAll[b.t] {
			s.methodValues(b.site, b.m, b.n, b.t, true, nil)
		} else if len(names) > 0 {
			s.methodValues(b.site, b.m, b.n, b.t, false, names)
		}
	}
}
