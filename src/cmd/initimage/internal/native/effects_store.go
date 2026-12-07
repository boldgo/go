// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

// Stores. What a function stores in the memory of its params or context
// its callers resolve, each into what it gave: its own params, context,
// locals, globals, or the memory a call's result points to. A local's
// memory holds what is stored in it, and where the local is stored it is
// part of that memory too. Values that come from a call's result are,
// besides what the result is of the caller's roots, its node: the memory
// the callee's result points to, which the need walk follows. What the
// composition does not follow it exposes.

import (
	"cmd/internal/effsum"
	"cmp"
	"fmt"
	"slices"
	"strings"
)

// storeCtx is the state of resolving a function's stores once.
type storeCtx struct {
	seen    map[[2]uint64]bool
	budget  int    // the roots one store can still go to
	exposed relMap // values stored where other code can reach them
	grew    bool   // what locals or results hold, or locals' exposure
	psGrew  bool
	all     bool // expose all that is stored
}

// A store goes into the memory of at most storeBudget roots, at depths up
// to maxStoreDepth from them; past that, what it stores is exposed.
const (
	storeBudget    = 256
	maxStoreDepth  = 8
	maxStoreRounds = 8
	// What the memory of a param holds, past this many roots, is exposed
	// instead.
	maxStoredKeys = 64
	maxPsGrowths  = 2 * widenAfter
)

func (sc *storeCtx) start() {
	sc.seen = map[[2]uint64]bool{}
	sc.budget = storeBudget
}

// stored is what one store stores: its values, whether they are exposed,
// with f's locals expanded, and the locals among them in order.
type stored struct {
	vals     relMap
	exposed  bool
	expanded relMap
	locals   []uint64
	sorted   bool
}

func (v *stored) localKeys() []uint64 {
	if !v.sorted {
		v.sorted = true
		for _, k := range v.vals.keys() {
			if k&^keyMask == keyLocal {
				v.locals = append(v.locals, k)
			}
		}
	}
	return v.locals
}

// storeInputs returns the generations of what resolving f's stores reads.
func (x *effects) storeInputs(f *fxFunc) storeInputs {
	in := storeInputs{gen: f.gen, all: f.storesExposed}
	for _, g := range f.calls {
		if g != nil {
			in.callees += g.psGen
		}
	}
	for _, mc := range f.made {
		in.callees += mc.f.psGen
	}
	return in
}

// rootKeys returns the keys of what f's root i holds, in order. What a
// root holds only grows: the same number of keys is the same keys.
func (f *fxFunc) rootKeys(i int) []uint64 {
	if f.relKeys == nil {
		f.relKeys = make([][]uint64, len(f.rel))
	}
	if ks := f.relKeys[i]; len(ks) == len(f.rel[i]) {
		return ks
	}
	ks := f.rel[i].keys()
	f.relKeys[i] = ks
	return ks
}

// exposeAll exposes all v stores, once.
func (sc *storeCtx) exposeAll(v *stored) {
	if !v.exposed {
		v.exposed = true
		sc.expose(v.vals)
	}
}

func (v *stored) expand(f *fxFunc) relMap {
	if v.expanded == nil {
		v.expanded = f.expand(v.vals)
	}
	return v.expanded
}

func (sc *storeCtx) expose(vals relMap) {
	for k, r := range vals {
		sc.exposed.add(k, r)
	}
}

// valueRel returns what the value at the sink k of f is in terms of f's
// roots, a call's result also as the node of what it points to.
func (x *effects) valueRel(f *fxFunc, k sinkKey) relMap {
	out := relMap{}
	for _, fr := range f.sinks[k] {
		if key := f.keys[fr.root]; key != 0 {
			out.add(key, *fr.rel)
			continue
		}
		r := &f.s.Roots[fr.root]
		if r.Kind != effsum.RootResult {
			continue
		}
		for k2, r0 := range f.rel[fr.root] {
			out.add(k2, fr.rel.Then(&r0))
		}
		if g := f.calls[r.A]; g != nil {
			out.add(x.node(g, r.B), *fr.rel)
		}
	}
	return out
}

// expand returns m with each of f's locals replaced by what is in its
// memory and the memory its storage is in.
func (f *fxFunc) expand(m relMap) relMap {
	out, _ := f.expandLocals(m)
	return out
}

// expandLocals is expand, and returns the locals it replaced too.
func (f *fxFunc) expandLocals(m relMap) (relMap, map[uint64]effsum.Rel) {
	local := false
	for k := range m {
		if k&^keyMask == keyLocal {
			local = true
			break
		}
	}
	if !local {
		return m, nil
	}
	out := relMap{}
	via := map[uint64]effsum.Rel{}
	var work []uint64
	for k, r := range m {
		if k&^keyMask != keyLocal {
			out.add(k, r)
			continue
		}
		old := via[k]
		if old.Union(&r) {
			via[k] = old
			work = append(work, k)
		}
	}
	for len(work) > 0 {
		k := work[len(work)-1]
		work = work[:len(work)-1]
		r := via[k]
		i := int(k & keyMask)
		add := func(k2 uint64, r2 effsum.Rel) {
			if k2&^keyMask != keyLocal {
				out.add(k2, r2)
				return
			}
			old := via[k2]
			if old.Union(&r2) {
				via[k2] = old
				work = append(work, k2)
			}
		}
		for k2, r2 := range f.rel[i] {
			add(k2, r.Then(&r2))
		}
		for _, a := range f.alias[i] {
			var ar effsum.Rel
			ar.Add(a.off, 1)
			add(a.k, r.Then(&ar))
		}
	}
	return out, via
}

// resolveStores resolves what f and its callees store, as far as known,
// into the memory of f's roots.
func (x *effects) resolveStores(f *fxFunc, sc *storeCtx) {
	for _, k := range f.storeSinks {
		v := &stored{vals: x.valueRel(f, k)}
		if len(v.vals) == 0 {
			continue
		}
		var hk uint64
		switch k.kind {
		case effsum.SinkStore:
			id := f.syms[k.a]
			if id == gNone {
				sc.exposeAll(v)
				continue
			}
			hk = keyGlobal | uint64(id)
		case effsum.SinkStoreParam:
			hk = keyParam | uint64(k.a)
		case effsum.SinkStoreContext:
			hk = keyCtx
		case effsum.SinkStoreLocal:
			ri, ok := f.local[k.a]
			if !ok {
				sc.exposeAll(v)
				continue
			}
			hk = keyLocal | uint64(ri)
		case effsum.SinkStoreResult:
			sc.start()
			if ri, ok := f.results[[2]int{k.a, k.b / 32}]; ok {
				x.storeRoot(f, sc, ri, k.b%32, v)
			} else {
				sc.exposeAll(v)
			}
			continue
		}
		sc.start()
		x.storeTo(f, sc, hk, k.b, v)
	}
	// What callees store in the memory of their params, in what f gives
	// them. What a closure stores in its context's, its maker resolves.
	for ci, g := range f.calls {
		if g == nil || len(g.ps) == 0 || g.open {
			// An open function exposes what it stores itself.
			continue
		}
		args := map[uint64]relMap{}
		arg := func(k uint64) relMap {
			m, ok := args[k]
			if !ok {
				m = x.valueRel(f, sinkKey{effsum.SinkArg, ci, int(k & keyMask)})
				args[k] = m
			}
			return m
		}
		for _, pk := range psKeys(g.ps) {
			m := g.ps[pk]
			if pk.h < 0 || pk.h >= f.s.Calls[ci].NArg {
				continue
			}
			vals := relMap{}
			for vk, vr := range m {
				switch vk &^ keyMask {
				case keyParam:
					for k2, r2 := range arg(vk) {
						vals.add(k2, vr.Then(&r2))
					}
				case keyCtx:
					// The callee's context, which its maker resolves.
				default:
					vals.add(vk, vr)
				}
			}
			x.storeAtSink(f, sc, sinkKey{effsum.SinkArg, ci, pk.h}, pk.d, vals)
		}
	}
	for _, mc := range f.made {
		var ctx relMap
		for _, pk := range psKeys(mc.f.ps) {
			m := mc.f.ps[pk]
			if pk.h >= 0 {
				continue
			}
			if ctx == nil {
				ctx = x.valueRel(f, mc.k)
			}
			vals := relMap{}
			for vk, vr := range m {
				switch vk &^ keyMask {
				case keyCtx:
					for k2, r2 := range ctx {
						vals.add(k2, vr.Then(&r2))
					}
				case keyParam:
					// Exposed by the closure.
				default:
					vals.add(vk, vr)
				}
			}
			x.storeAtSink(f, sc, mc.k, pk.d, vals)
		}
	}
}

// keys returns m's keys in order. Where what is done for a key can
// change what is done for the next, as a budget does, the order is m's
// keys', so that the result does not depend on the map's.
func (m relMap) keys() []uint64 {
	ks := make([]uint64, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	slices.Sort(ks)
	return ks
}

func psKeys(m map[psKey]relMap) []psKey {
	ks := make([]psKey, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	slices.SortFunc(ks, func(a, b psKey) int {
		if a.h != b.h {
			return cmp.Compare(a.h, b.h)
		}
		return cmp.Compare(a.d, b.d)
	})
	return ks
}

// storeAtSink stores vals in the memory at depth d of the value at f's
// sink k.
func (x *effects) storeAtSink(f *fxFunc, sc *storeCtx, k sinkKey, d int, vals relMap) {
	if len(vals) == 0 {
		return
	}
	v := &stored{vals: vals}
	for _, fr := range f.sinks[k] {
		overDepths(fr.rel, d, func(rd int) {
			if rd < 0 {
				sc.exposeAll(v)
				return
			}
			sc.start()
			x.storeRoot(f, sc, fr.root, rd, v)
		})
		fr.rel.Each(func(rx, fl int, sat bool) {
			switch {
			case d < fl:
			case sat:
				sc.exposeAll(v)
			default:
				sc.start()
				x.storeRoot(f, sc, fr.root, d+rx, v)
			}
		})
	}
}

// overDepths calls f with each depth of the root that the sink's memory
// at depth d can be by r's paths too long to follow, or -1 if there are
// too many.
func overDepths(r *effsum.Rel, d int, f func(rd int)) {
	if r.Over == 0 {
		return
	}
	lo, hi := r.Over-1, d+r.OverX
	switch {
	case hi < lo:
	case r.OverX >= effsum.NoBound || hi > maxStoreDepth:
		f(-1)
	default:
		for rd := lo; rd <= hi; rd++ {
			f(rd)
		}
	}
}

// storeRoot stores vals in the memory at depth d of f's root ri.
func (x *effects) storeRoot(f *fxFunc, sc *storeCtx, ri, d int, v *stored) {
	if sc.all {
		sc.exposeAll(v)
		return
	}
	if key := f.keys[ri]; key != 0 {
		x.storeTo(f, sc, key, d, v)
		return
	}
	r := &f.s.Roots[ri]
	switch r.Kind {
	case effsum.RootType, effsum.RootFunc:
		// The memory of the value converted, which relates to the store
		// as a root of its own, or a function's code.
		return
	case effsum.RootResult:
	default:
		sc.exposeAll(v)
		return
	}
	if d < 1 {
		sc.exposeAll(v)
		return
	}
	// The memory of what the callee was given, and what was stored in
	// the result's.
	x.storeThrough(f, sc, ri, d, v)
	g := f.calls[r.A]
	if g == nil || g.sharedRes(r.B) {
		sc.exposeAll(v)
		return
	}
	var inv effsum.Rel
	inv.Add(-d, d+1)
	for vk, vr := range v.vals {
		if f.addRel(ri, vk, inv.Then(&vr)) {
			sc.grew = true
		}
	}
}

// storeThrough stores vals in the memory at depth d of what f's root i
// relates to its roots.
func (x *effects) storeThrough(f *fxFunc, sc *storeCtx, i, d int, v *stored) {
	m := f.rel[i]
	for _, k := range f.rootKeys(i) {
		r := m[k]
		overDepths(&r, d, func(rd int) {
			if rd < 0 {
				sc.exposeAll(v)
				return
			}
			x.storeTo(f, sc, k, rd, v)
		})
		r.Each(func(rx, fl int, sat bool) {
			switch {
			case d < fl:
			case sat:
				sc.exposeAll(v)
			default:
				x.storeTo(f, sc, k, d+rx, v)
			}
		})
	}
}

// storeTo stores vals in the memory at depth d of f's root with key k.
func (x *effects) storeTo(f *fxFunc, sc *storeCtx, k uint64, d int, v *stored) {
	if d < 0 || d > maxStoreDepth || sc.budget <= 0 || sc.all {
		sc.exposeAll(v)
		return
	}
	sc.budget--
	sk := [2]uint64{k, uint64(d)}
	if sc.seen[sk] {
		return
	}
	sc.seen[sk] = true
	switch k &^ keyMask {
	case keyParam, keyCtx:
		if d < 1 {
			// The function's own variable.
			sc.exposeAll(v)
			return
		}
		h := -1
		if k&^keyMask == keyParam {
			h = int(k & keyMask)
		}
		pk := psKey{h, d}
		if f.psWide[pk] {
			sc.exposeAll(v)
			return
		}
		if f.ps == nil {
			f.ps = map[psKey]relMap{}
		}
		m := f.ps[pk]
		if m == nil {
			m = relMap{}
			f.ps[pk] = m
			f.gen++
			f.psGen++
		}
		n := len(m)
		for vk := range v.expand(f) {
			if _, ok := m[vk]; !ok {
				n++
			}
		}
		if n > maxStoredKeys {
			if f.psWide == nil {
				f.psWide = map[psKey]bool{}
			}
			f.psWide[pk] = true
			f.gen++
			sc.exposeAll(v)
			return
		}
		for vk, vr := range v.expand(f) {
			if vk == k {
				// Stored at depth d of k, the value's memory is k's
				// at d deeper: those pairs say nothing more.
				vr.Drop(d)
				if vr.Empty() {
					continue
				}
			}
			if h < 0 && vk&^keyMask == keyParam {
				// Where the closure's maker cannot see it.
				sc.exposed.add(vk, vr)
			} else if m.add(vk, vr) {
				f.gen++
				f.psGen++
				sc.psGrew = true
			}
		}
	case keyGlobal:
		if d != 0 {
			// Deeper, the memory can be a local's of other code.
			sc.exposeAll(v)
			return
		}
		for vk, vr := range v.expand(f) {
			switch vk &^ keyMask {
			case keyGlobal, keyNode:
				f.addStore(vk, stKey{uint32(k), 0}, vr)
			default:
				sc.exposed.add(vk, vr)
			}
		}
	case keyLocal:
		i := int(k & keyMask)
		if e, ok := f.lexp[i]; ok && d >= e {
			sc.exposeAll(v)
			return
		}
		// Where it is stored, and what is stored in it above d.
		x.storeThrough(f, sc, i, d, v)
		for _, a := range f.alias[i] {
			x.storeTo(f, sc, a.k, d+a.off, v)
		}
		var inv effsum.Rel
		inv.Add(-d, d+1)
		for vk, vr := range v.vals {
			if vk == k {
				vr.Drop(d)
				if vr.Empty() {
					continue
				}
			}
			if f.addRel(i, vk, inv.Then(&vr)) {
				sc.grew = true
			}
		}
	default:
		// A node: memory other code can have.
		sc.exposeAll(v)
		return
	}
	x.aliasLocals(f, sc, v, k, d)
}

// aliasLocals records that the locals among vals, stored in the memory
// at depth d of the root with key k, are now part of it.
func (x *effects) aliasLocals(f *fxFunc, sc *storeCtx, v *stored, k uint64, d int) {
	for _, vk := range v.localKeys() {
		vr := v.vals[vk]
		if vk == k {
			continue
		}
		i := int(vk & keyMask)
		expose := vr.Over != 0
		var in effsum.Rel
		vr.Each(func(rx, fl int, sat bool) {
			if sat {
				expose = true
				return
			}
			// The value is k's memory at d+j from j 1, and the local's
			// at j+rx from j fl: the local's at i is k's at
			// d+i-rx, from i max(1, fl)+rx.
			off, from := d-rx, max(1, fl)+rx
			if from > 0 {
				in.Add(off, from)
				return
			}
			a := aliasRef{k, off}
			for _, b := range f.alias[i] {
				if b == a {
					return
				}
			}
			if f.alias == nil {
				f.alias = map[int][]aliasRef{}
			}
			f.alias[i] = append(f.alias[i], a)
			f.gen++
			sc.grew = true
		})
		if expose {
			x.exposeLocal(f, sc, i, 0)
		}
		if !in.Empty() && f.addRel(i, k, in) {
			sc.grew = true
		}
	}
}

// exposeLocal notes that other code can reach the memory of f's local i
// from depth e, and reports whether that grew.
func (x *effects) exposeLocal(f *fxFunc, sc *storeCtx, i, e int) bool {
	if e < 0 {
		return false
	}
	if old, ok := f.lexp[i]; ok && old <= e {
		return false
	}
	if f.lexp == nil {
		f.lexp = map[int]int{}
	}
	f.lexp[i] = e
	f.gen++
	sc.grew = true
	return true
}

// localExposure finds the least depth of each of f's locals' memory other
// code can reach: what f exposes or gives to code that exposes it, and,
// of a local in another's memory, what is reached of that.
func (x *effects) localExposure(f *fxFunc, sc *storeCtx) {
	if len(f.local) == 0 {
		return
	}
	exposed := fxEff{e: 1}
	for _, i := range f.local {
		r := &f.s.Roots[i]
		x.exposeLocal(f, sc, i, r.Exposes)
		for j := range r.Flows {
			fl := &r.Flows[j]
			var pe fxEff
			pe.e = -1
			switch fl.Kind {
			case effsum.SinkArg:
				g := f.calls[fl.A]
				if g == nil {
					continue
				}
				if fl.B < len(g.params) {
					pe = g.params[fl.B].all()
				}
				if g.recv != nil && fl.B == 0 {
					a := g.bareExposed(true).all()
					pe.add(a.w, a.e)
				} else if f.unknown(fl.A, g) {
					pe.add(exposed.w, exposed.e)
				}
			case effsum.SinkCallee:
				g := f.calls[fl.A]
				if g == nil {
					continue
				}
				pe = g.ctx.all()
				if f.unknown(fl.A, g) {
					pe.add(exposed.w, exposed.e)
				}
			default:
				continue
			}
			if pe.e >= 0 {
				x.exposeLocal(f, sc, i, fl.Rel.Exposes(pe.e))
			}
		}
	}
	for k, r := range sc.exposed {
		if k&^keyMask == keyLocal {
			x.exposeLocal(f, sc, int(k&keyMask), r.Exposes(1))
		}
	}
	for again := true; again; {
		again = false
		for _, i := range f.local {
			if e, ok := f.lexp[i]; ok {
				for k2, r2 := range f.rel[i] {
					if k2&^keyMask == keyLocal && x.exposeLocal(f, sc, int(k2&keyMask), r2.Exposes(e)) {
						again = true
					}
				}
			}
			for _, a := range f.alias[i] {
				if a.k&^keyMask != keyLocal {
					continue
				}
				if he, ok := f.lexp[int(a.k&keyMask)]; ok && x.exposeLocal(f, sc, i, max(0, he-a.off)) {
					again = true
				}
			}
		}
	}
}

// shiftDepths returns the depths d+off for each depth d of w.
func shiftDepths(w effsum.Depths, off int) effsum.Depths {
	var out effsum.Depths
	if w.Each(func(d int) { out.Add(d + off) }) {
		out.AddFrom(31 + off)
	}
	return out
}

// sharedRes reports whether the memory f's result j points to can be
// other than what its callers see of what they gave f: the memory of a
// global or node, of code without a summary, or memory exposed.
func (f *fxFunc) sharedRes(j int) bool {
	if f.s == nil && (f.writes || f.readOnly || len(f.bare) > 0) {
		return true
	}
	return j >= len(f.shared) || f.shared[j]
}

// findShared computes whether each of f's results is shared (sharedRes),
// and reports whether that grew.
func (x *effects) findShared(f *fxFunc) bool {
	changed := false
	for j := range f.shared {
		if f.shared[j] {
			continue
		}
		k := sinkKey{effsum.SinkResult, j, 0}
		sh := false
		m := relMap{}
		for _, fr := range f.sinks[k] {
			if key := f.keys[fr.root]; key != 0 {
				m.add(key, *fr.rel)
				continue
			}
			r := &f.s.Roots[fr.root]
			if r.Kind == effsum.RootResult {
				if g := f.calls[r.A]; g != nil && g.sharedRes(r.B) {
					sh = true
				}
				for k2, r0 := range f.rel[fr.root] {
					m.add(k2, fr.rel.Then(&r0))
				}
			}
		}
		out, locals := f.expandLocals(m)
		for k := range locals {
			if _, ok := f.lexp[int(k&keyMask)]; ok {
				sh = true
			}
		}
		for k := range out {
			switch k &^ keyMask {
			case keyGlobal, keyNode:
				sh = true
			}
		}
		if sh {
			f.shared[j] = true
			f.psGen++
			changed = true
		}
	}
	return changed
}

// findOpen finds, for each function, the closures it makes; whether code
// the composition does not follow can call it, as when something other
// than a static call of code with a summary refers to it, a closure's
// maker too, as its value can go anywhere; and whether only closures the
// composition sees can make it. What an open function stores in its
// params' memory, and what one others can make stores in its context's,
// it exposes: no caller resolves where it goes.
func (x *effects) findOpen() {
	g := x.c.graph
	fv := map[uint32]uint32{} // a function's funcval, to the function
	for _, f := range x.list {
		id := f.id
		if f.s == nil {
			continue
		}
		for _, k := range f.makes {
			if c := x.funcs[f.syms[k.a]]; c != nil && c.s != nil {
				f.made = append(f.made, madeClosure{k, c})
			}
		}
		for _, v := range g.byName[g.syms[id].name+"·f"] {
			fv[v] = id
		}
	}
	refBy := map[uint32][]uint32{}
	for i := range g.syms {
		s := &g.syms[i]
		for _, r := range s.refs {
			if f := x.funcs[r]; f != nil && f.s != nil {
				refBy[r] = append(refBy[r], uint32(i))
			} else if _, ok := fv[r]; ok {
				refBy[r] = append(refBy[r], uint32(i))
			}
		}
		for _, m := range s.methods {
			for _, t := range [2]uint32{m.ifn, m.tfn} {
				if f := x.funcs[t]; t != gNone && f != nil {
					f.open = true
					f.ctxMade = false
				}
			}
		}
	}
	for _, f := range x.list {
		f.ctxMade = f.s != nil && !f.open
	}
	// Data that refers to a function and that only that function refers
	// to is the function's own, such as its switches' jump tables: the
	// function jumps through it within its own code, which does not make
	// it a value.
	sole := map[uint32]uint32{}
	for _, rs := range refBy {
		for _, r := range rs {
			if g.syms[r].flags&gText == 0 {
				sole[r] = gNone
			}
		}
	}
	const many = gNone - 1
	for i := range g.syms {
		for _, r := range g.syms[i].refs {
			switch s, ok := sole[r]; {
			case !ok || s == many || s == uint32(i):
			case s == gNone:
				sole[r] = uint32(i)
			default:
				sole[r] = many
			}
		}
	}
	makes := func(h *fxFunc, id uint32) bool {
		for _, m := range h.made {
			if m.f.id == id {
				return true
			}
		}
		return false
	}
	calls := func(h *fxFunc, id uint32) bool {
		if h.statics == nil {
			h.statics = map[uint32]bool{}
			for _, c := range h.s.Calls {
				if c.Kind == effsum.CallStatic {
					h.statics[h.syms[c.Sym]] = true
				}
			}
		}
		return h.statics[id]
	}
	for _, f := range x.list {
		id := f.id
		if f.s == nil {
			continue
		}
		for _, r := range refBy[id] {
			h := x.funcs[r]
			switch s, own := sole[r]; {
			case own && s == id:
			case h == nil || h.s == nil:
				f.open, f.ctxMade = true, false
			case calls(h, id):
			case makes(h, id):
				f.open = true
			default:
				f.open, f.ctxMade = true, false
			}
		}
	}
	for v, id := range fv {
		f := x.funcs[id]
		for _, r := range refBy[v] {
			f.open = true
			if h := x.funcs[r]; h == nil || h.s == nil || !makes(h, id) {
				f.ctxMade = false
			}
		}
	}
}

// A funcSet is the functions a value can be: ids, or any if any.
type funcSet struct {
	any bool
	ids map[uint32]bool
}

func (s *funcSet) add(o *funcSet) bool {
	grew := false
	if o.any && !s.any {
		s.any = true
		grew = true
	}
	for id := range o.ids {
		if !s.ids[id] {
			s.ids[id] = true
			grew = true
		}
	}
	return grew
}

// A paramRef is the param p of f.
type paramRef struct {
	f *fxFunc
	p int
}

// narrowFuncs narrows each call of a func value to the functions its
// value can be: those the caller names or makes, and those its callers
// give the param it comes from, when only static calls of code with a
// summary call the function. Otherwise the call keeps the functions of
// its type.
func (x *effects) narrowFuncs() {
	callers := map[*fxFunc][][2]int{} // static calls of a function: caller, call
	var funcs []*fxFunc
	for _, h := range x.list {
		if h.s == nil {
			continue
		}
		funcs = append(funcs, h)
	}
	for hi, h := range funcs {
		for ci, call := range h.s.Calls {
			if g := h.calls[ci]; call.Kind == effsum.CallStatic && g != nil && g.s != nil {
				callers[g] = append(callers[g], [2]int{hi, ci})
			}
		}
	}
	params := map[paramRef]*funcSet{}
	from := map[paramRef][]paramRef{} // the params a param's functions go to
	var work []paramRef
	need := func(r paramRef) *funcSet {
		s := params[r]
		if s == nil {
			s = &funcSet{ids: map[uint32]bool{}}
			params[r] = s
			if r.f.open || r.p >= r.f.s.NParam {
				s.any = true
			} else {
				work = append(work, r)
			}
		}
		return s
	}
	// valueFuncs adds to out the functions the value at f's sink k can
	// be, but those of the params of f it comes from, which it returns.
	valueFuncs := func(f *fxFunc, k sinkKey, out *funcSet) []int {
		var ps []int
		for _, fr := range f.sinks[k] {
			r := &f.s.Roots[fr.root]
			if r.Kind == effsum.RootType {
				continue
			}
			if fr.rel.Over != 0 {
				out.any = true
			}
			fr.rel.Each(func(rx, fl int, sat bool) {
				switch {
				case fl != 1 || rx < 0 && !sat:
					// What the value's memory holds, or not
					// what the value is.
				case rx != 0 || sat:
					out.any = true
				case r.Kind == effsum.RootFunc && r.B == 0:
					if id := f.syms[r.A]; id != gNone {
						out.ids[id] = true
					} else {
						out.any = true
					}
				case r.Kind == effsum.RootParam:
					ps = append(ps, r.A)
				case r.Kind == effsum.RootContext && f.id != gNone:
					// The closure's context is its own value.
					out.ids[f.id] = true
				default:
					out.any = true
				}
			})
		}
		return ps
	}
	for _, f := range funcs {
		for ci, call := range f.s.Calls {
			if call.Kind != effsum.CallFunc {
				continue
			}
			var s funcSet
			s.ids = map[uint32]bool{}
			for _, p := range valueFuncs(f, sinkKey{effsum.SinkCallee, ci, 0}, &s) {
				need(paramRef{f, p})
			}
		}
	}
	for len(work) > 0 {
		r := work[len(work)-1]
		work = work[:len(work)-1]
		s := params[r]
		for _, site := range callers[r.f] {
			h, ci := funcs[site[0]], site[1]
			if r.p >= h.s.Calls[ci].NArg {
				s.any = true
				continue
			}
			for _, q := range valueFuncs(h, sinkKey{effsum.SinkArg, ci, r.p}, s) {
				src := paramRef{h, q}
				need(src)
				from[src] = append(from[src], r)
			}
		}
	}
	work = work[:0]
	for r := range params {
		work = append(work, r)
	}
	for len(work) > 0 {
		r := work[len(work)-1]
		work = work[:len(work)-1]
		for _, d := range from[r] {
			if params[d].add(params[r]) {
				work = append(work, d)
			}
		}
	}
	funcsOf := func(s *funcSet) *fxFunc {
		ids := make([]uint32, 0, len(s.ids))
		for id := range s.ids {
			ids = append(ids, id)
		}
		slices.Sort(ids)
		return x.set(fmt.Sprint("funcs ", ids), ids)
	}
	for _, f := range funcs {
		for ci, call := range f.s.Calls {
			if call.Kind != effsum.CallFunc {
				continue
			}
			k := sinkKey{effsum.SinkCallee, ci, 0}
			if len(f.sinks[k]) == 0 {
				continue
			}
			var s funcSet
			s.ids = map[uint32]bool{}
			ps := valueFuncs(f, k, &s)
			if len(ps) > 0 && !s.any {
				// What the functions of the params write of their
				// contexts, f's callers write, which give them.
				if f.ctxAt == nil {
					f.ctxAt = map[int]*fxFunc{}
				}
				f.ctxAt[ci] = nil
				if len(s.ids) > 0 {
					f.ctxAt[ci] = funcsOf(&s)
				}
				for _, p := range ps {
					f.setFuncParam(p, call.Sig)
				}
			}
			for _, p := range ps {
				s.add(params[paramRef{f, p}])
			}
			if s.any {
				continue
			}
			f.calls[ci] = funcsOf(&s)
			x.narrowedFuncs++
		}
	}
	// The params of each function whose functions it or its callees call,
	// through those it gives them.
	funcParam := func(g *fxFunc, i int) (string, bool) {
		if g.s == nil {
			for _, m := range g.members {
				if sig, ok := m.funcParams[i]; ok {
					return sig, true
				}
			}
			return "", false
		}
		sig, ok := g.funcParams[i]
		return sig, ok
	}
	for again := true; again; {
		again = false
		for _, f := range funcs {
			for ci, call := range f.s.Calls {
				g := f.calls[ci]
				if g == nil {
					continue
				}
				for i := range call.NArg {
					sig, ok := funcParam(g, i)
					if !ok {
						continue
					}
					var s funcSet
					s.ids = map[uint32]bool{}
					for _, p := range valueFuncs(f, sinkKey{effsum.SinkArg, ci, i}, &s) {
						if f.setFuncParam(p, sig) {
							again = true
						}
					}
				}
			}
		}
	}
	for _, f := range funcs {
		for ci, call := range f.s.Calls {
			g := f.calls[ci]
			if g == nil {
				continue
			}
			for i := range call.NArg {
				sig, ok := funcParam(g, i)
				k := sinkKey{effsum.SinkArg, ci, i}
				if !ok || len(f.sinks[k]) == 0 {
					continue
				}
				var s funcSet
				s.ids = map[uint32]bool{}
				valueFuncs(f, k, &s)
				var n *fxFunc
				switch {
				case s.any:
					key := "func " + sig
					if strings.Contains(sig, "go.shape.") {
						key = "unknown"
					}
					if n = x.setByKey[key]; n == nil {
						n = x.set("unknown", []uint32{gNone})
					}
				case len(s.ids) > 0:
					n = funcsOf(&s)
				default:
					continue
				}
				f.funcArgs = append(f.funcArgs, funcArg{ci, i, n})
			}
		}
	}
}

// setFuncParam records that the function of f's param p, of the
// signature sig, is called, and reports whether that is new.
func (f *fxFunc) setFuncParam(p int, sig string) bool {
	if _, ok := f.funcParams[p]; ok {
		return false
	}
	if f.funcParams == nil {
		f.funcParams = map[int]string{}
	}
	f.funcParams[p] = sig
	return true
}

// A funcArg is the functions f gives at its call to a param of the
// callee whose function the callee calls.
type funcArg struct {
	call, arg int
	n         *fxFunc
}
