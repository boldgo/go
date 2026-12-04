// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/flowsum"
	"internal/abi"
	"slices"
)

// The values of a map with string keys and interface or func values, as a
// FuncMap, are also kept by key: a load with a constant key gets only what
// is under it. The compiler stores funcs by key only under constant keys,
// and loads by key only with keys it knows. The map's part of values gets
// what is under its keys, through cKeyMirror, and nothing else while the
// map is clean: any other label that reaches it, or any union with it,
// makes it dirty, and then its loads and the maps copied from it by key
// get all its values.
type keyMap struct {
	dirty bool
	keys  map[int32]int32 // by name, the node of what is under it
	loads []int32         // what its keyed loads give
	to    []int32         // the maps it is copied into by key
}

// keyable reports whether label l is a map whose values are kept by key.
func (s *flowSolver) keyable(l int32) bool {
	lab := s.labels[l]
	if lab.kind != lObj || lab.sym == 0 {
		return false
	}
	r, ok := s.keyTs[lab.sym]
	if !ok {
		t := lab.sym
		ek := s.kind(s.elemOf(t))
		r = s.kind(t) == abi.Map && s.kind(s.keyOf(t)) == abi.String && (ek == abi.Interface || ek == abi.Func)
		s.keyTs[t] = r
	}
	return r
}

func (s *flowSolver) keyMap(o int32) *keyMap {
	km := s.keyMaps[o]
	if km == nil {
		km = &keyMap{keys: map[int32]int32{}}
		s.keyMaps[o] = km
	}
	return km
}

// keyNode returns the node of what map o holds under the key named k.
func (s *flowSolver) keyNode(o, k int32) int32 {
	km := s.keyMap(o)
	if n, ok := km.keys[k]; ok {
		return n
	}
	n := s.newNode()
	km.keys[k] = n
	s.addCons(n, fcons{kind: cKeyMirror, a: o})
	for _, p := range km.to {
		s.edge(n, s.keyNode(p, k))
	}
	return n
}

// keyDirty makes map o dirty; keyFlush, outside addLabel, gives its loads
// and copies all its values.
func (s *flowSolver) keyDirty(o int32) {
	km := s.keyMap(o)
	if km.dirty {
		return
	}
	km.dirty = true
	s.keyed[s.part(o, flowsum.PartVal)] = 0
	s.keyQ = append(s.keyQ, o)
}

func (s *flowSolver) keyFlush(o int32) {
	km := s.keyMap(o)
	v := s.part(o, flowsum.PartVal)
	for _, d := range km.loads {
		s.edge(v, d)
	}
	for _, p := range km.to {
		s.keyDirty(p)
		s.edge(v, s.part(p, flowsum.PartVal))
	}
}

// keyStore stores v under the key named k in the maps at c, of values of
// the type named t.
func (s *flowSolver) keyStore(c, k, v, t int32) {
	s.addCons(c, fcons{kind: cStoreK, a: v, b: flowsum.PartVal, t: t})
	s.addCons(c, fcons{kind: cKeyStore, a: v, b: k})
}

// keyLoad loads into d what is under the key named k in the maps at c.
func (s *flowSolver) keyLoad(d, c, k, t int32) {
	s.addCons(c, fcons{kind: cLoadK, a: d, b: flowsum.PartVal, t: t})
	s.addCons(c, fcons{kind: cKeyLoad, a: d, b: k})
}

// copyMap gives the maps at dst the keys of those at src, with what is
// under them.
func (s *flowSolver) copyMap(dst, src int32) {
	if dst < 0 || src < 0 {
		return
	}
	keys, vals, kvals := s.newNode(), s.newNode(), s.newNode()
	s.addCons(src, fcons{kind: cLoad, a: keys, b: flowsum.PartKey, t: -1})
	s.addCons(dst, fcons{kind: cStore, a: keys, b: flowsum.PartKey, t: -1})
	s.addCons(src, fcons{kind: cLoadK, a: vals, b: flowsum.PartVal, t: -1})
	s.addCons(dst, fcons{kind: cStore, a: vals, b: flowsum.PartVal, t: -1})
	s.addCons(src, fcons{kind: cKeyCopy, a: dst, b: kvals})
	s.addCons(dst, fcons{kind: cStoreK, a: kvals, b: flowsum.PartVal, t: -1})
}

// keyApply applies keyed constraint ci, c, to label l.
func (s *flowSolver) keyApply(ci int32, c fcons, l int32) {
	lab := s.labels[l]
	switch c.kind {
	case cKeyMirror:
		s.keyAdd = true
		s.addLabel(s.part(c.a, flowsum.PartVal), l)
		s.keyAdd = false
		return
	}
	if lab.kind == lRA {
		s.subR(ci, lab.sym)
		return
	}
	if !s.keyable(l) {
		return
	}
	km := s.keyMap(l)
	switch c.kind {
	case cKeyStore:
		s.edge(c.a, s.keyNode(l, c.b))
	case cKeyLoad:
		if km.dirty {
			s.edge(s.part(l, flowsum.PartVal), c.a)
			return
		}
		km.loads = append(km.loads, c.a)
		s.edge(s.keyNode(l, c.b), c.a)
	case cKeyCopy:
		s.edge(s.part(l, flowsum.PartVal), c.b)
		s.addCons(c.a, fcons{kind: cKeyCopyTo, a: l})
	case cKeyCopyTo:
		from := s.keyMap(c.a)
		if from.dirty {
			s.keyDirty(l)
			s.edge(s.part(c.a, flowsum.PartVal), s.part(l, flowsum.PartVal))
			return
		}
		from.to = append(from.to, l)
		ks := make([]int32, 0, len(from.keys))
		for k := range from.keys {
			ks = append(ks, k)
		}
		slices.Sort(ks)
		for _, k := range ks {
			s.edge(from.keys[k], s.keyNode(l, k))
		}
	}
}
