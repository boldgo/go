// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
	"internal/abi"
)

// Decoding JSON into an empty interface that is nil stores a JSON value
// in it: a bool, float64, string, a json.Number if Decoder.UseNumber can
// run, or a []any or map[string]any of JSON values. Into one that holds a JSON value it
// merges, which gives JSON values too. Bound to the decoder's summary,
// the interface would hold what any decoding writes anywhere, so a call
// whose out arg points only at empty interfaces that hold only JSON
// values is not bound for that arg: the interfaces get jsonVal's labels.
// Given anything else, the arg is bound. Unmarshalers given as options
// can store anything: once one can be made, every call is bound.

// jsonDecodes are the functions that decode JSON into their param 1.
var jsonDecodes = map[string]bool{
	"encoding/json.Unmarshal": true, "encoding/json.(*Decoder).Decode": true,
	"encoding/json/v2.Unmarshal": true, "encoding/json/v2.UnmarshalRead": true, "encoding/json/v2.UnmarshalDecode": true,
}

// A jsonOut is the out arg of a call that decodes JSON, and the param it
// is bound to once it holds something else.
type jsonOut struct {
	arg, param int32
	byref      bool
	bound      bool
}

// jsonDecode reports whether param p of fn is the out arg of a decoding
// that jsonOutLabel models.
func (s *flowSolver) jsonDecode(fn loader.Sym, p int) bool {
	if p != 1 || !jsonDecodes[s.ldr.SymName(fn)] {
		return false
	}
	if s.jsonUnm == 0 {
		s.jsonUnm = 1
		if t := s.ldr.Lookup("go:itab.*encoding/json/v2.unmarshalersOption,encoding/json/internal/jsonopts.Options", 0); t != 0 && s.ldr.AttrReachable(t) {
			s.jsonUnm = 2
		}
	}
	return s.jsonUnm == 1
}

func (s *flowSolver) jsonBind(arg, param int32, byref bool) {
	s.jsonOuts = append(s.jsonOuts, jsonOut{arg: arg, param: param, byref: byref})
	s.addCons(arg, fcons{kind: cJSONOut, a: int32(len(s.jsonOuts) - 1)})
}

// jsonOutLabel takes label l of the out arg of jsonOuts[c.a] (cJSONOut),
// or of an interface it points to (cJSONIn).
func (s *flowSolver) jsonOutLabel(c fcons, l int32) {
	o := &s.jsonOuts[c.a]
	if o.bound {
		return
	}
	lab := s.labels[l]
	switch {
	case c.kind == cJSONOut && lab.kind == lType && s.anyPtr(lab.sym):
		return
	case c.kind == cJSONOut && lab.kind == lBox:
		s.edge(s.jsonVal(), lab.node)
		s.addCons(lab.node, fcons{kind: cJSONIn, a: c.a})
		return
	case c.kind == cJSONIn && s.jsonLabels[l]:
		return
	}
	o.bound = true
	if o.byref {
		s.union(o.arg, o.param)
	} else {
		s.edge(o.arg, o.param)
	}
}

// anyPtr reports whether t is a pointer to an empty interface.
func (s *flowSolver) anyPtr(t loader.Sym) bool {
	if s.kind(t) != abi.Pointer {
		return false
	}
	e := s.elemOf(t)
	return s.kind(e) == abi.Interface && len(s.imethods(e)) == 0
}

// jsonVal returns the node of the JSON values decoding stores.
func (s *flowSolver) jsonVal() int32 {
	if s.jsonLabels != nil {
		return s.jsonV
	}
	j := s.newNode()
	s.jsonV = j
	s.jsonLabels = map[int32]bool{}
	s.strSeeds = append(s.strSeeds, [2]int32{j, s.topStr})
	names := []string{"bool", "float64", "string", "[]interface {}", "map[string]interface {}"}
	if s.callable("encoding/json.(*Decoder).UseNumber") {
		names = append(names, "encoding/json.Number")
	}
	for _, name := range names {
		t := s.ldr.Lookup("type:"+name, 0)
		if t == 0 || !s.ldr.AttrReachable(t) {
			continue
		}
		l := s.typeLabel(t)
		s.jsonLabels[l] = true
		s.addLabel(j, l)
		p := flowsum.PartElem
		switch s.kind(t) {
		case abi.Slice:
		case abi.Map:
			p = flowsum.PartVal
		default:
			continue
		}
		o := s.obj(t, j, false)
		s.jsonLabels[o] = true
		s.addLabel(j, o)
		s.edge(j, s.part(o, p))
		if p == flowsum.PartVal {
			s.strSeeds = append(s.strSeeds, [2]int32{s.part(o, flowsum.PartKey), s.topStr})
		}
	}
	return j
}

// callable reports whether the function named name can run: it is
// reachable, or inlined in a function that is.
func (s *flowSolver) callable(name string) bool {
	ldr := s.ldr
	fn := ldr.Lookup(name, abiInternalVer)
	if fn == 0 {
		return false
	}
	if ldr.AttrReachable(fn) {
		return true
	}
	for t := loader.Sym(1); t < loader.Sym(ldr.NSym()); t++ {
		if !ldr.AttrReachable(t) || !ldr.SymType(t).IsText() {
			continue
		}
		fi := ldr.FuncInfo(t)
		if !fi.Valid() {
			continue
		}
		fi.Preload()
		for i := range int(fi.NumInlTree()) {
			if fi.InlTree(i).Func == fn {
				return true
			}
		}
	}
	return false
}
