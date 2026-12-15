// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
	"internal/abi"
	"strings"
)

// Type descriptors. A reflect.Type is an lType label of reflection's
// descriptor type, *reflect.rtype or internal/reflectlite.rtype; with name
// set, it describes the type name holds, and without, any type. Those
// reflection's code makes have name -1: they reach code only through
// reflection's API, which gives the Types it models, so as Types they
// describe nothing. TypeOf and Value.Type give the descriptors of the
// types of what they are given, Type's methods those of the types they
// lead to, and New, Zero and the Make funcs a Value of a value of the
// type, labeled as normal code labels it. A Type the model does not know
// makes them fall back to a Value of what reflection makes, of a type
// that is not known.

// Descriptor ops, the b of a cDesc constraint.
const (
	dTypeOf  = iota // a := the descriptors of the dynamic types of the node's values; t is the rtype
	dElem           // a := the descriptors of the element types of the types the node describes
	dKey            // the same, of the key types
	dIn             // the same, of the param types
	dOut            // the same, of the result types
	dField          // a, StructField's Type, := the descriptors of the field types
	dPtrTo          // a := the descriptors of the pointers to the types
	dSliceOf        // a := the descriptors of the slices of the types
	dMapOf          // mapOfs[a] has the node as its key or elem: its out gets the descriptors of the maps
	dNew            // a := a Value of a new value of the type, made at call site t
	dZero           // a := a Value of the zero value of the type
	dMake           // a := a Value of a container of the type, made at call site t
	dValType        // valTypes[a] is the node's: its out gets the descriptors of its types
)

// A valType is what Value.Type gives for the Values at node: the types of
// what they hold, and once one is derived, the types reachable from those.
type valType struct {
	node, out int32
	depth     int // how the Values were derived: see derivedDepth; -1 if not
}

// A mapOf is a MapOf call: out gets the descriptors of the maps of the
// key and elem types it is given.
type mapOf struct {
	key, elem, out int32
}

// descSetup finds reflection's descriptor types.
func (s *flowSolver) descSetup() {
	s.rtypes[0] = s.ldr.Lookup("type:*reflect.rtype", 0)
	s.rtypes[1] = s.ldr.Lookup("type:internal/reflectlite.rtype", 0)
	s.valueT[0] = s.ldr.Lookup("type:reflect.Value", 0)
	s.valueT[1] = s.ldr.Lookup("type:internal/reflectlite.Value", 0)
	for i, rt := range s.rtypes {
		s.descs[i] = map[loader.Sym]int32{}
		if rt != 0 {
			s.anyDesc[i] = s.desc(rt, 0)
			s.ownDesc[i] = s.label(flabel{kind: lType, sym: rt, name: -1})
		}
	}
	// The Type of a StructField and of a Method is its third field.
	s.sfType = s.typeField("reflect.StructField", 2)
	s.methodType = s.typeField("reflect.Method", 2)
}

// typeField returns the field key of struct type name of reflect and the
// index of its field Type, by default i. Its descriptor, which says which
// field it is, is in the binary only if a value of it is converted to an
// interface.
func (s *flowSolver) typeField(name string, i int32) [2]int32 {
	f := [2]int32{s.intern(name), i}
	if t := s.ldr.Lookup("type:"+name, 0); t != 0 {
		for i, n := 0, decodetypeStructFieldCount(s.ldr, s.ctxt.Arch, t); i < n; i++ {
			if decodetypeStructFieldName(s.ldr, s.ctxt.Arch, t, i) == "Type" {
				f[1] = int32(i)
			}
		}
	}
	return f
}

// desc returns the label of a Type of descriptor type rt that describes
// t, or any type if t is 0.
func (s *flowSolver) desc(rt, t loader.Sym) int32 {
	m := s.descs[0]
	if rt != s.rtypes[0] {
		m = s.descs[1]
	}
	l, ok := m[t]
	if !ok {
		l = s.label(flabel{kind: lType, sym: rt, name: int32(t)})
		m[t] = l
	}
	return l
}

// descSumAt is the number of labels at which a node gets the Type that
// describes any type instead of those that describe one.
const descSumAt = 256

// typeLabel returns the label of a value of type t, which for a
// descriptor type is reflection's own Type: no code but reflection's
// makes one, and that reaches code only through reflection's API.
func (s *flowSolver) typeLabel(t loader.Sym) int32 {
	for i, rt := range s.rtypes {
		if t == rt && rt != 0 {
			return s.ownDesc[i]
		}
	}
	return s.label(flabel{kind: lType, sym: t})
}

// descAt returns the label node r gets for label l: l, or if l is a Type
// that describes a type, -1 if r holds the one that describes any type,
// and that one once r holds descSumAt labels.
func (s *flowSolver) descAt(r, l int32) int32 {
	lab := &s.labels[l]
	if lab.kind != lType || lab.name <= 0 || lab.sym == 0 {
		return l
	}
	k := 0
	switch lab.sym {
	case s.rtypes[0]:
	case s.rtypes[1]:
		k = 1
	default:
		return l
	}
	switch {
	case s.has(r, s.anyDesc[k]):
		return -1
	case s.cnt[r] >= descSumAt:
		return s.anyDesc[k]
	}
	return l
}

// descOf returns the descriptor type of the Type label l is and the type
// it describes, 0 for any. ok is false if l is no Type, or one of
// reflection's own.
func (s *flowSolver) descOf(l int32) (rt, t loader.Sym, ok bool) {
	lab := s.labels[l]
	switch lab.kind {
	case lType:
		if lab.sym != 0 && (lab.sym == s.rtypes[0] || lab.sym == s.rtypes[1]) && lab.name >= 0 {
			return lab.sym, loader.Sym(lab.name), true
		}
	case lTop, lRA, lNew, lOpaque, lMade, lIter:
		return s.rtypes[0], 0, true
	}
	return 0, 0, false
}

// descField reports whether field i of field key k is the Type of a
// StructField or a Method, whose descriptors the Type methods that give
// them give it:
// what reflection's code stores there, unsafely too, is its own.
func (s *flowSolver) descField(k, i int32) bool {
	for _, f := range [][2]int32{s.sfType, s.methodType} {
		if i == f[1] && s.keyRoot(k) == s.keyRoot(f[0]) {
			return true
		}
	}
	return false
}

// descCall models result r of the call at site c of fn, a function of
// reflect, if it is one descriptors model, and reports whether it did.
func (s *flowSolver) descCall(c int32, fn loader.Sym, args []int32, r int32) bool {
	if s.rtypes[0] == 0 {
		return false
	}
	name := s.ldr.SymName(fn)
	pkg := symPkg(name)
	rt := int32(0)
	if pkg == "internal/reflectlite" {
		rt = 1
	}
	name = name[len(pkg)+1:]
	src := int32(-1)
	if len(args) > 0 {
		src = args[0]
	}
	op := -1
	switch name {
	case "TypeOf":
		op = dTypeOf
	case "(*rtype).Elem", "rtype.Elem":
		op = dElem
	case "(*rtype).Key", "rtype.Key":
		op = dKey
	case "(*rtype).In", "rtype.In":
		op = dIn
	case "(*rtype).Out", "rtype.Out":
		op = dOut
	case "PtrTo", "PointerTo":
		op = dPtrTo
	case "SliceOf":
		op = dSliceOf
	case "MapOf":
		if len(args) == 2 && r >= 0 {
			i := int32(len(s.mapOfs))
			s.mapOfs = append(s.mapOfs, &mapOf{key: args[0], elem: args[1], out: r})
			s.addCons(args[0], fcons{kind: cDesc, a: i, b: dMapOf})
			s.addCons(args[1], fcons{kind: cDesc, a: i, b: dMapOf})
		}
		return true
	case "New":
		op = dNew
	case "Zero":
		op = dZero
	case "MakeSlice", "MakeMap", "MakeMapWithSize", "MakeChan":
		op = dMake
	case "Value.Type":
		if src < 0 || r < 0 {
			return true
		}
		v := s.newNode()
		s.ifaceReadObs(src, v)
		s.typesOf(src, v, r)
		return true
	case "(*rtype).Method", "(*rtype).MethodByName":
		// A Method's Type is of a func type made with the receiver.
		s.addLabel(s.field(s.methodType[0], s.methodType[1]), s.anyDesc[0])
		return false
	case "(*rtype).Field", "(*rtype).FieldByIndex", "(*rtype).FieldByName", "(*rtype).FieldByNameFunc", "VisibleFields":
		if src < 0 {
			return false
		}
		s.addCons(src, fcons{kind: cDesc, a: s.field(s.sfType[0], s.sfType[1]), b: dField})
		if r >= 0 {
			// Outside reflect, a StructField is tracked as its Type.
			e := r
			if name == "VisibleFields" {
				// A slice of them reflect's code makes.
				o := s.label(flabel{kind: lObj, sym: s.ldr.Lookup("type:[]reflect.StructField", 0), node: s.freshNode(c)})
				s.addLabel(r, o)
				e = s.part(o, flowsum.PartElem)
			}
			s.addCons(src, fcons{kind: cDesc, a: e, b: dField})
		}
		return false
	default:
		return false
	}
	if src >= 0 && r >= 0 {
		t := rt
		if op == dNew || op == dMake {
			t = c
		}
		s.addCons(src, fcons{kind: cDesc, a: r, b: int32(op), t: t})
	}
	return true
}

// typesOf gives out the descriptors of the types of what the Values at
// src hold, whose reading is read: the dynamic types of what they hold,
// and once one is derived, the types reachable from those and the dynamic
// types of what can be read through them.
func (s *flowSolver) typesOf(src, read, out int32) {
	i := int32(len(s.valTypes))
	s.valTypes = append(s.valTypes, &valType{node: src, out: out, depth: -1})
	s.addCons(src, fcons{kind: cDesc, a: i, b: dValType})
	s.addCons(read, fcons{kind: cDesc, a: out, b: dTypeOf})
}

// descLabel applies descriptor op c to label l.
func (s *flowSolver) descLabel(c fcons, l int32) {
	switch c.b {
	case dValType:
		s.valTypeLabel(s.valTypes[c.a], l)
		return
	case dMapOf:
		s.mapOfLabel(s.mapOfs[c.a], l)
		return
	}
	if c.b == dTypeOf {
		lab := s.labels[l]
		rt := s.rtypes[c.t]
		switch lab.kind {
		case lType:
			s.addLabel(c.a, s.desc(rt, lab.sym))
		case lRA:
			var t loader.Sym
			if s.kind(lab.sym) != abi.Interface {
				t = lab.sym
			}
			s.addLabel(c.a, s.desc(rt, t))
		case lTop, lNew, lOpaque, lMade, lIter:
			s.addLabel(c.a, s.desc(rt, 0))
		}
		return
	}
	rt, t, ok := s.descOf(l)
	if !ok {
		return
	}
	switch c.b {
	case dNew, dZero, dMake:
		s.descValue(c, t)
		return
	}
	if t == 0 {
		s.addLabel(c.a, s.desc(rt, 0))
		return
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	switch c.b {
	case dElem:
		// Elem of any other type panics.
		if e := s.elemOf(t); e != 0 {
			s.descTo(c.a, rt, e)
		}
	case dKey:
		if k := s.keyOf(t); k != 0 {
			s.descTo(c.a, rt, k)
		}
	case dIn, dOut:
		if s.kind(t) != abi.Func {
			return
		}
		p := ldr.Data(t)
		relocs := ldr.Relocs(t)
		if c.b == dIn {
			for i := 0; i < decodetypeFuncInCount(arch, p); i++ {
				s.descTo(c.a, rt, decodetypeFuncInType(ldr, arch, t, &relocs, i))
			}
		} else {
			for i := 0; i < decodetypeFuncOutCount(arch, p); i++ {
				s.descTo(c.a, rt, decodetypeFuncOutType(ldr, arch, t, &relocs, i))
			}
		}
	case dField:
		s.fieldDescs(c.a, rt, t, map[loader.Sym]bool{})
	case dPtrTo:
		s.descTo(c.a, rt, s.ptrTo(t))
	case dSliceOf:
		s.descTo(c.a, rt, s.typeNamed("[]"+typeName(ldr, t)))
	}
}

// descTo gives n the descriptor of t, or of any type if t is not in the
// binary.
func (s *flowSolver) descTo(n int32, rt, t loader.Sym) {
	s.addLabel(n, s.desc(rt, t))
}

// mapOfLabel gives m.out the descriptors of the maps of label l, a key
// or elem descriptor of m, and the elem or key descriptors m has.
func (s *flowSolver) mapOfLabel(m *mapOf, l int32) {
	rt, t, ok := s.descOf(l)
	if !ok {
		return
	}
	kn, en := s.find(m.key), s.find(m.elem)
	for _, side := range []int32{kn, en} {
		if !s.has(side, l) {
			continue
		}
		other := en
		if side == en {
			other = kn
		}
		for _, o := range s.labelsOf(other) {
			_, u, ok := s.descOf(o)
			if !ok {
				continue
			}
			k, e := t, u
			if side == en {
				k, e = u, t
			}
			if k == 0 || e == 0 {
				s.descTo(m.out, rt, 0)
				continue
			}
			s.descTo(m.out, rt, s.typeNamed("map["+typeName(s.ldr, k)+"]"+typeName(s.ldr, e)))
		}
	}
}

// fieldDescs gives n the descriptors of the field types of struct t and
// of the structs it embeds.
func (s *flowSolver) fieldDescs(n int32, rt, t loader.Sym, seen map[loader.Sym]bool) {
	if s.kind(t) == abi.Pointer {
		t = s.elemOf(t)
	}
	if s.kind(t) != abi.Struct || seen[t] {
		return
	}
	seen[t] = true
	ldr, arch := s.ldr, s.ctxt.Arch
	for i, nf := 0, decodetypeStructFieldCount(ldr, arch, t); i < nf; i++ {
		ft := decodetypeStructFieldType(s.ctxt, arch, t, i)
		s.descTo(n, rt, ft)
		if decodetypeStructFieldEmbedded(ldr, arch, t, i) {
			s.fieldDescs(n, rt, ft, seen)
		}
	}
}

// descValue gives c.a the Value New, Zero or a Make func gives for a Type
// that describes t.
func (s *flowSolver) descValue(c fcons, t loader.Sym) {
	switch c.b {
	case dNew:
		p := s.ptrTo(t)
		if t == 0 || p == 0 {
			s.addLabel(c.a, s.newL)
			s.addLabel(c.a, s.freshAt(c.t, true))
			return
		}
		s.addLabel(c.a, s.typeLabel(p))
		s.addLabel(c.a, s.freshAt(c.t, true))
	case dZero:
		switch {
		case t == 0:
			s.addLabel(c.a, s.opaqueL)
		case s.kind(t) != abi.Interface:
			s.addLabel(c.a, s.typeLabel(t))
		}
	case dMake:
		switch s.kind(t) {
		case abi.Slice, abi.Map, abi.Chan:
			// A container of its own: one of the type's label would
			// give what reflection writes to all.
			s.addLabel(c.a, s.typeLabel(t))
			s.addLabel(c.a, s.label(flabel{kind: lObj, sym: t, node: s.freshNode(c.t)}))
		default:
			// Any type the model does not know, and a wrong one,
			// which panics.
			if t == 0 {
				s.addLabel(c.a, s.newL)
				s.addLabel(c.a, s.freshAt(c.t, false))
			}
		}
	}
}

// valTypeLabel handles label l reaching the Values of vt.
func (s *flowSolver) valTypeLabel(vt *valType, l int32) {
	lab := s.labels[l]
	switch lab.kind {
	case lDerived, lDeref, lDeep:
		if d := derivedDepth(lab.kind); d > vt.depth {
			vt.depth = d
			for _, m := range s.labelsOf(s.find(vt.node)) {
				s.valTypeLabel(vt, m)
			}
		}
	case lType, lRA:
		if lab.kind == lRA && s.kind(lab.sym) == abi.Interface {
			s.addLabel(vt.out, s.desc(s.rtypes[0], 0))
			return
		}
		anyD := s.anyDesc[0]
		if s.has(s.find(vt.out), anyD) {
			return
		}
		s.addLabel(vt.out, s.desc(s.rtypes[0], lab.sym))
		if vt.depth < 0 {
			return
		}
		for _, d := range s.compDescs(lab.sym, vt.depth) {
			if s.has(s.find(vt.out), anyD) {
				return
			}
			s.addLabel(vt.out, d)
		}
	case lTop, lNew, lOpaque, lMade, lIter:
		s.addLabel(vt.out, s.desc(s.rtypes[0], 0))
	}
}

// derivedDepth returns how many of the steps that go through a pointer,
// an element or a key a Value marked with kind k can have taken: one for
// lDeref, any for lDeep.
func derivedDepth(k uint8) int {
	switch k {
	case lDeref:
		return 1
	case lDeep:
		return anyDepth
	}
	return 0
}

const anyDepth = 1 << 20

// compDescs returns the descriptors of compTypes(t, depth), or once they
// are descSumAt, the one that describes any type.
func (s *flowSolver) compDescs(t loader.Sym, depth int) []int32 {
	k := compKey{t, depth}
	if ds, ok := s.compD[k]; ok {
		return ds
	}
	ts := s.compTypes(t, depth)
	ds := []int32{s.anyDesc[0]}
	if len(ts) < descSumAt {
		ds = make([]int32, len(ts))
		for i, u := range ts {
			ds[i] = s.desc(s.rtypes[0], u)
		}
	}
	if s.compD == nil {
		s.compD = map[compKey][]int32{}
	}
	s.compD[k] = ds
	return ds
}

type compKey struct {
	t     loader.Sym
	depth int
}

// compTypes returns the types a Value derived from one of type t can
// have: those of what it holds, through at most depth pointers, elements
// or keys, and pointers to them.
func (s *flowSolver) compTypes(t loader.Sym, depth int) []loader.Sym {
	k := compKey{t, depth}
	if ts, ok := s.compT[k]; ok {
		return ts
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	// By type, the most steps left when it was walked.
	seen := map[loader.Sym]int{}
	var out []loader.Sym
	add := func(t loader.Sym) {
		if _, ok := seen[t]; !ok {
			seen[t] = -1
			out = append(out, t)
		}
	}
	var walk func(t loader.Sym, d int)
	walk = func(t loader.Sym, d int) {
		if t == 0 {
			return
		}
		if left, ok := seen[t]; ok && left >= d {
			return
		}
		add(t)
		seen[t] = d
		if p := s.ptrTo(t); p != 0 {
			add(p)
		}
		if s.reflHandle(t) {
			return
		}
		switch s.kind(t) {
		case abi.Pointer, abi.Slice, abi.Array, abi.Chan:
			if d > 0 {
				walk(s.elemOf(t), d-1)
			}
		case abi.Map:
			if d > 0 {
				walk(s.keyOf(t), d-1)
				walk(s.elemOf(t), d-1)
			}
		case abi.Struct:
			for i, n := 0, decodetypeStructFieldCount(ldr, arch, t); i < n; i++ {
				walk(decodetypeStructFieldType(s.ctxt, arch, t, i), d)
			}
		}
	}
	walk(t, depth)
	if s.compT == nil {
		s.compT = map[compKey][]loader.Sym{}
	}
	s.compT[k] = out
	return out
}

// reflHandle reports whether t is a Value, a descriptor or a type of
// internal/abi: reflection's own, whose fields are unexported and lead to
// nothing code can use but reflection's own memory.
func (s *flowSolver) reflHandle(t loader.Sym) bool {
	if t == s.valueT[0] || t == s.valueT[1] || t == s.rtypes[0] || t == s.rtypes[1] {
		return true
	}
	name := strings.TrimLeft(typeName(s.ldr, t), "*")
	return strings.HasPrefix(name, "internal/abi.") || name == "reflect.rtype" || name == "internal/reflectlite.rtype"
}

// ptrTo returns the type *t, 0 if it is not in the binary.
func (s *flowSolver) ptrTo(t loader.Sym) loader.Sym {
	if t == 0 {
		return 0
	}
	return s.typeNamed("*" + typeName(s.ldr, t))
}

// typeNamed returns the type of the binary of that name, or 0.
func (s *flowSolver) typeNamed(name string) loader.Sym {
	t := s.ldr.Lookup("type:"+name, 0)
	if t == 0 || !s.ldr.IsGoType(t) {
		return 0
	}
	return t
}

func typeName(ldr *loader.Loader, t loader.Sym) string {
	return strings.TrimPrefix(ldr.SymName(t), "type:")
}

// freshNode returns the node of what the New or Make call at site c
// makes.
func (s *flowSolver) freshNode(c int32) int32 {
	if n, ok := s.freshN[c]; ok {
		return n
	}
	n := s.newNode()
	s.freshN[c] = n
	return n
}
