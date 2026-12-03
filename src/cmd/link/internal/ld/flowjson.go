// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
	"internal/abi"
	"slices"
)

// Decoding JSON into an empty interface that is nil stores a JSON value
// in it: a bool, float64, string, a json.Number for a Decoder that
// UseNumber set, or a []any or map[string]any of JSON values. Into one
// that holds a JSON value it merges, which gives JSON values too. Bound
// to the decoder's summary, the interface would hold what any decoding
// writes anywhere, so a call whose out arg points only at empty
// interfaces that hold only JSON values is not bound for that arg: the
// interfaces get the JSON values of the call, jsonVal. Given anything
// else, the arg is bound. Unmarshalers given as options can store
// anything: once one can be made, every call is bound.

// jsonDecodes are the functions that decode JSON into their param 1.
var jsonDecodes = map[string]bool{
	"encoding/json.Unmarshal": true, "encoding/json.(*Decoder).Decode": true,
	"encoding/json/v2.Unmarshal": true, "encoding/json/v2.UnmarshalRead": true, "encoding/json/v2.UnmarshalDecode": true,
}

// A jsonOut is the out arg of a call that decodes JSON, and the param it
// is bound to once it holds something else.
type jsonOut struct {
	arg, param int32
	j          int32 // its jsonVal, or -1
	byref      bool
	number     bool
	bound      bool
}

type jsonInfo struct {
	known  bool
	unm    bool       // Unmarshalers can be given as options
	number uint8      // 0 if UseNumber cannot run, 1 if only dec's Decode can give a json.Number, 2 if any decoding can
	dec    loader.Sym // encoding/json.(*Decoder).Decode
}

// jsonDecode reports whether param p of fn is the out arg of a decoding
// that jsonOutLabel models.
func (s *flowSolver) jsonDecode(fn loader.Sym, p int) bool {
	if p != 1 || !jsonDecodes[s.ldr.SymName(fn)] {
		return false
	}
	j := &s.json
	if !j.known {
		ldr := s.ldr
		j.known = true
		t := ldr.Lookup("go:itab.*encoding/json/v2.unmarshalersOption,encoding/json/internal/jsonopts.Options", 0)
		j.unm = t != 0 && ldr.AttrReachable(t)
		num := ldr.Lookup("encoding/json.(*Decoder).UseNumber", abiInternalVer)
		j.dec = ldr.Lookup("encoding/json.(*Decoder).Decode", abiInternalVer)
		in := s.inlined(num, j.dec)
		switch {
		case num == 0 || !ldr.AttrReachable(num) && !in[num]:
		case in[j.dec]:
			j.number = 2
		default:
			j.number = 1
		}
	}
	return !j.unm
}

// jsonNumber reports whether a decoding by fn called in caller can give a
// json.Number: UseNumber sets it in the Decoder's options, which only its
// Decode passes on.
func (s *flowSolver) jsonNumber(fn, caller loader.Sym) bool {
	j := &s.json
	return j.number == 2 || j.number == 1 && (fn == j.dec || caller == j.dec || caller == 0)
}

func (s *flowSolver) jsonBind(arg, param int32, byref, number bool) {
	s.jsonOuts = append(s.jsonOuts, jsonOut{arg: arg, param: param, j: -1, byref: byref, number: number})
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
		s.edge(s.jsonVal(c.a), lab.node)
		s.addCons(lab.node, fcons{kind: cJSONIn, a: c.a})
		return
	case c.kind == cJSONIn && s.jsonLabels[l]:
		if j, ok := s.jsonObjs[l]; ok && j != o.j {
			s.edge(o.j, s.part(l, jsonPart(s.kind(lab.sym))))
		}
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

// jsonVal returns the node of the JSON values the decoding of jsonOuts[i]
// stores. Its containers are its own, but where it merges into those of
// another (jsonOutLabel).
func (s *flowSolver) jsonVal(i int32) int32 {
	if j := s.jsonOuts[i].j; j >= 0 {
		return j
	}
	j := s.newNode()
	s.jsonOuts[i].j = j
	if s.jsonLabels == nil {
		s.jsonLabels = map[int32]bool{}
		s.jsonObjs = map[int32]int32{}
	}
	s.strSeeds = append(s.strSeeds, [2]int32{j, s.topStr})
	names := []string{"bool", "float64", "string", "[]interface {}", "map[string]interface {}"}
	if s.jsonOuts[i].number {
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
		k := s.kind(t)
		if k != abi.Slice && k != abi.Map {
			continue
		}
		o := s.obj(t, j, false)
		s.jsonLabels[o] = true
		s.jsonObjs[o] = j
		s.addLabel(j, o)
		s.edge(j, s.part(o, jsonPart(k)))
		if k == abi.Map {
			s.strSeeds = append(s.strSeeds, [2]int32{s.part(o, flowsum.PartKey), s.topStr})
		}
	}
	return j
}

// jsonPart returns the part of a JSON container of kind k that holds its
// values.
func jsonPart(k abi.Kind) int {
	if k == abi.Map {
		return flowsum.PartVal
	}
	return flowsum.PartElem
}

// inlined returns which of fns are inlined in a reachable function.
func (s *flowSolver) inlined(fns ...loader.Sym) map[loader.Sym]bool {
	ldr := s.ldr
	in := map[loader.Sym]bool{}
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
			if f := fi.InlTree(i).Func; f != 0 && slices.Contains(fns, f) {
				in[f] = true
			}
		}
	}
	return in
}
