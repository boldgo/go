// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package effects writes, for each function, a summary of the memory it
// can write in terms of where its pointers come from (cmd/internal/effsum).
// The init image tool composes the summaries of a program's functions to
// find the state the initializers that run at startup can write.
//
// The analysis is escape analysis's location graph (package escape) with
// other roots and sinks: globals, params, the closure context and call
// results are where pointers come from; writes, results, call arguments
// and exposure are where they go. Unlike escape analysis it keeps every
// dereference count along a path, not the least, and follows a store
// through a pointer into the local variable or allocation the pointer
// can only point to. It reads the IR and changes nothing.
package effects

import (
	"fmt"
	"sort"

	"cmd/compile/internal/base"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/reflectdata"
	"cmd/compile/internal/types"
	"cmd/internal/effsum"
	"cmd/internal/obj"
	"cmd/internal/objabi"
)

// Funcs writes the summaries of fns.
func Funcs(fns []*ir.Func) {
	if base.Debug.Effects == 0 {
		return
	}
	for _, fn := range fns {
		Func(fn)
	}
}

// Late writes the summary of fn, which the compiler made after Funcs
// ran, if it has none.
func Late(fn *ir.Func) {
	if base.Debug.Effects == 0 || fn.Nname == nil || ir.IsBlank(fn.Nname) {
		return
	}
	if _, ok := base.Ctxt.EffectSyms[fn.LinksymABI(fn.ABI)]; !ok {
		Func(fn)
	}
}

// Func makes fn's summary, which the object writer emits as an aux symbol
// of fn's text symbol.
func Func(fn *ir.Func) {
	if fn.Nname == nil || ir.IsBlank(fn.Nname) || len(fn.Body) == 0 {
		return
	}
	a := &analysis{fn: fn, names: map[*ir.Name]*loc{}, globals: map[*obj.LSym]*loc{}, symIdx: map[*obj.LSym]int{}}
	a.mut = a.newLoc(nil)
	a.exp = a.newLoc(nil)
	for i, f := range fn.Type().RecvParams() {
		if n, ok := f.Nname.(*ir.Name); ok && !ir.IsBlank(n) {
			a.names[n] = a.newRoot(effsum.RootParam, i, 0, nil)
		}
	}
	for i, f := range fn.Type().Results() {
		n := f.Nname.(*ir.Name)
		l := a.local(n)
		a.sinks = append(a.sinks, sink{effsum.SinkResult, i, 0, l, false})
	}
	a.stmts(fn.Body)
	a.resolveStores()
	sum := a.summary()
	data := sum.Encode()
	ls := &obj.LSym{Type: objabi.SNOPTRDATA, Align: 1}
	ls.Set(obj.AttrContentAddressable, true)
	ls.WriteBytes(base.Ctxt, 0, data)
	off := len(data) - len(a.syms)
	for i, s := range a.syms {
		ls.AddRel(base.Ctxt, obj.Reloc{Type: objabi.R_KEEP, Off: int32(off + i), Sym: s})
	}
	base.Ctxt.Data = append(base.Ctxt.Data, ls)
	if base.Ctxt.EffectSyms == nil {
		base.Ctxt.EffectSyms = map[*obj.LSym]*obj.LSym{}
	}
	// An ABI wrapper has the symbol of what it wraps; its own is by ABI.
	base.Ctxt.EffectSyms[fn.LinksymABI(fn.ABI)] = ls
	if base.Debug.Effects >= 2 {
		a.dump(sum)
	}
}

// A loc is a location: a variable, a temporary, an allocation, a root or
// a sink. Its value includes, for each edge, the edge source's value
// dereferenced derefs times (-1: the source's address).
type loc struct {
	n      ir.Node
	edges  []edge
	root   int  // index in analysis.roots, or -1
	global bool // the storage of a global

	// walk state: the relation of the walk's start to this location.
	rel    effsum.Rel
	gen    int
	queued bool
}

type edge struct {
	src    *loc
	derefs int
}

// A hole is where a value flows: the location, and how many times the
// value is dereferenced on the way (-1: its address).
type hole struct {
	dst    *loc
	derefs int
}

func (k hole) shift(d int) hole { k.derefs += d; return k }
func (k hole) deref() hole      { return k.shift(1) }
func (k hole) addr() hole       { return k.shift(-1) }

// dotType returns k for a value asserted out of an interface: one that
// is not pointer-shaped is boxed.
func (k hole) dotType(t *types.Type) hole {
	if !t.IsInterface() && !types.IsDirectIface(t) {
		return k.deref()
	}
	return k
}

func (l *loc) asHole() hole { return hole{dst: l} }

type rootInfo struct {
	kind, a, b int
	l          *loc
}

type sink struct {
	kind, a, b int
	l          *loc
	fn         bool // its value is a function a call can call
}

// A store writes the value at val through the pointer at ptr. Where ptr
// can point to a local variable or allocation, or to a global's own
// storage, the value flows into it; where it can point anywhere else, the
// value is exposed.
type store struct {
	ptr, val *loc
	targets  map[*loc]bool
	exposed  bool
}

type analysis struct {
	fn       *ir.Func
	locs     []*loc
	names    map[*ir.Name]*loc
	globals  map[*obj.LSym]*loc
	ctx      *loc
	mut      *loc // receives addresses written
	exp      *loc // receives values exposed
	gstores  map[gstoreKey]*loc
	rstores  map[rstoreKey]*loc
	types    map[*obj.LSym]*loc
	funcs    map[*obj.LSym]*loc
	nlocal   int
	roots    []rootInfo
	sinks    []sink
	stores   []store
	calls    []effsum.Call
	syms     []*obj.LSym
	symIdx   map[*obj.LSym]int
	opaque   string // the first thing the analysis does not follow
	selfVars map[*ir.Name]bool
	gen      int
	visited  []*loc
}

func (a *analysis) newLoc(n ir.Node) *loc {
	l := &loc{n: n, root: -1}
	a.locs = append(a.locs, l)
	return l
}

func (a *analysis) newRoot(kind, x, y int, n ir.Node) *loc {
	l := a.newLoc(n)
	l.root = len(a.roots)
	a.roots = append(a.roots, rootInfo{kind, x, y, l})
	return l
}

func (a *analysis) sym(s *obj.LSym) int {
	if i, ok := a.symIdx[s]; ok {
		return i
	}
	i := len(a.syms)
	a.syms = append(a.syms, s)
	a.symIdx[s] = i
	return i
}

// typeRoot returns the root of the interfaces conversions from t make.
func (a *analysis) typeRoot(t *types.Type) *loc {
	s := reflectdata.TypeLinksym(t)
	l := a.types[s]
	if l == nil {
		if a.types == nil {
			a.types = map[*obj.LSym]*loc{}
		}
		l = a.newRoot(effsum.RootType, a.sym(s), 0, nil)
		a.types[s] = l
	}
	return l
}

// funcRoot returns the root of the value of the function s, or with s nil
// of any function.
func (a *analysis) funcRoot(s *obj.LSym) *loc {
	l := a.funcs[s]
	if l == nil {
		if a.funcs == nil {
			a.funcs = map[*obj.LSym]*loc{}
		}
		if s == nil {
			l = a.newRoot(effsum.RootFunc, 0, 1, nil)
		} else {
			l = a.newRoot(effsum.RootFunc, a.sym(s), 0, nil)
		}
		a.funcs[s] = l
	}
	return l
}

// rootStore returns the sink of what is stored in the memory at depth of
// the param's, the context's, the local's or the call result's root l.
func (a *analysis) rootStore(l *loc, depth int) *loc {
	r := a.roots[l.root]
	k := rstoreKey{r.kind, r.a, r.b, depth}
	s := a.rstores[k]
	if s == nil {
		if a.rstores == nil {
			a.rstores = map[rstoreKey]*loc{}
		}
		s = a.newLoc(nil)
		a.rstores[k] = s
		kind, b := effsum.SinkStoreParam, depth
		switch r.kind {
		case effsum.RootContext:
			kind = effsum.SinkStoreContext
		case effsum.RootLocal:
			kind = effsum.SinkStoreLocal
		case effsum.RootResult:
			kind, b = effsum.SinkStoreResult, r.b*32+depth
		}
		a.sinks = append(a.sinks, sink{kind, r.a, b, s, false})
	}
	return s
}

type rstoreKey struct{ kind, a, b, depth int }

type gstoreKey struct {
	g     *loc
	depth int
}

// globalStore returns the sink of the values stored in the memory at
// depth from the global g.
func (a *analysis) globalStore(g *loc, depth int) *loc {
	k := gstoreKey{g, depth}
	l := a.gstores[k]
	if l == nil {
		if a.gstores == nil {
			a.gstores = map[gstoreKey]*loc{}
		}
		l = a.newLoc(nil)
		a.gstores[k] = l
		a.sinks = append(a.sinks, sink{effsum.SinkStore, a.roots[g.root].a, depth, l, false})
	}
	return l
}

func (a *analysis) global(s *obj.LSym) *loc {
	l := a.globals[s]
	if l == nil {
		l = a.newRoot(effsum.RootGlobal, a.sym(s), 0, nil)
		l.global = true
		a.globals[s] = l
	}
	return l
}

// local returns the location of a variable of a.fn.
func (a *analysis) local(n *ir.Name) *loc {
	l := a.names[n]
	if l == nil {
		l = a.newLoc(n)
		a.names[n] = l
	}
	return l
}

func (a *analysis) captured(n *ir.Name) bool {
	return n.IsClosureVar() && n.Curfn == a.fn
}

// self reports whether the closure variable n can hold, when the closure
// reads it, only the closure itself or nil: the variable, which the
// closure shares, is assigned no other value than nil, and the closure
// once each time it is declared, which a recursive closure does as
//
//	var f func()
//	f = func() { f() }
func (a *analysis) self(n *ir.Name) bool {
	if n.Byval() {
		return false
	}
	v := n.Canonical()
	if v.Curfn == nil || v.Class != ir.PAUTO && v.Class != ir.PAUTOHEAP {
		return false
	}
	if a.selfVars == nil {
		a.selfVars = map[*ir.Name]bool{}
	}
	if ok, done := a.selfVars[v]; done {
		return ok
	}
	isV := func(x ir.Node) bool {
		name, ok := x.(*ir.Name)
		return ok && name.Canonical() == v
	}
	// Each loop and closure the walk is in: the assignment must be in
	// the same as the declaration, so that it runs at most once for each
	// variable the declaration makes, and no goto must go back.
	var in []ir.Node
	var declIn, setIn ir.Node
	decls, sets, closures := 0, 0, 0
	labels := map[*types.Sym]bool{}
	ok := true
	var walk func(n ir.Node)
	walkList := func(l []ir.Node) {
		for _, n := range l {
			walk(n)
		}
	}
	walk = func(n ir.Node) {
		if n == nil || !ok {
			return
		}
		inner := func() ir.Node {
			if len(in) == 0 {
				return nil
			}
			return in[len(in)-1]
		}
		switch n.Op() {
		case ir.OLABEL:
			if closures == 0 {
				labels[n.(*ir.LabelStmt).Label] = true
			}
		case ir.OGOTO:
			if closures == 0 && labels[n.(*ir.BranchStmt).Label] {
				ok = false
			}
		case ir.ODCL:
			if isV(n.(*ir.Decl).X) {
				decls++
				declIn = inner()
			}
		case ir.OAS:
			n := n.(*ir.AssignStmt)
			if isV(n.X) && n.Y != nil && !ir.IsNil(n.Y) {
				y := n.Y
				for y.Op() == ir.OCONVNOP {
					y = y.(*ir.ConvExpr).X
				}
				if c, isc := y.(*ir.ClosureExpr); isc && c.Func == a.fn {
					sets++
					setIn = inner()
				} else {
					ok = false
				}
			}
		case ir.OAS2, ir.OAS2FUNC, ir.OAS2MAPR, ir.OAS2DOTTYPE, ir.OAS2RECV, ir.OSELRECV2:
			for _, x := range n.(*ir.AssignListStmt).Lhs {
				if isV(x) {
					ok = false
				}
			}
		case ir.OASOP:
			if isV(n.(*ir.AssignOpStmt).X) {
				ok = false
			}
		case ir.OADDR:
			if isV(n.(*ir.AddrExpr).X) {
				ok = false
			}
		case ir.ORANGE:
			n := n.(*ir.RangeStmt)
			if isV(n.Key) || isV(n.Value) {
				ok = false
			}
		case ir.OCLOSURE:
			in = append(in, n)
			closures++
			walkList(n.(*ir.ClosureExpr).Func.Body)
			closures--
			in = in[:len(in)-1]
		}
		loop := n.Op() == ir.OFOR || n.Op() == ir.ORANGE
		if loop {
			in = append(in, n)
		}
		ir.DoChildren(n, func(c ir.Node) bool {
			walk(c)
			return false
		})
		if loop {
			in = in[:len(in)-1]
		}
	}
	walkList(v.Curfn.Body)
	ok = ok && decls == 1 && sets == 1 && declIn == setIn
	a.selfVars[v] = ok
	return ok
}

// context returns the root of the closure's context.
func (a *analysis) context() *loc {
	if a.ctx == nil {
		a.ctx = a.newRoot(effsum.RootContext, 0, 0, nil)
	}
	return a.ctx
}

// capture returns a location holding the address of the closure
// variable n, which is in the closure's context, or what it points to.
func (a *analysis) capture(n *ir.Name) *loc {
	l := a.names[n]
	if l == nil {
		a.context()
		l = a.newLoc(n)
		d := 1
		if n.Byval() {
			d = 0
		}
		l.edges = append(l.edges, edge{a.ctx, d})
		a.names[n] = l
	}
	return l
}

func (a *analysis) flow(k hole, src *loc) {
	if k.dst == nil || k.dst == src && k.derefs == 0 {
		return
	}
	k.dst.edges = append(k.dst.edges, edge{src, k.derefs})
}

func (a *analysis) discardHole() hole { return hole{} }

func (a *analysis) temp() *loc { return a.newLoc(nil) }

// spill allocates a location for what expression n allocates, flows its
// address to k, and returns a hole for its contents.
func (a *analysis) spill(k hole, n ir.Node) hole {
	l := a.newLoc(n)
	a.flow(k.addr(), l)
	return l.asHole()
}

// tee returns a hole that flows to each of ks; each has derefs >= 0.
func (a *analysis) tee(ks ...hole) hole {
	if len(ks) == 1 {
		return ks[0]
	}
	t := a.temp()
	for _, k := range ks {
		a.flow(k, t)
	}
	return t.asHole()
}

// storeThrough returns a hole for a value stored through the pointer at
// ptr, which is written.
func (a *analysis) storeThrough(ptr *loc) hole {
	a.flow(a.mut.asHole(), ptr)
	v := a.temp()
	a.stores = append(a.stores, store{ptr: ptr, val: v})
	return v.asHole()
}

// mutate records that the memory the value of n points to is written,
// and returns the location of that value.
func (a *analysis) mutate(n ir.Node) *loc {
	t := a.temp()
	a.expr(t.asHole(), n)
	a.flow(a.mut.asHole(), t)
	return t
}

// flat reports whether no pointer the analysis follows is in the memory
// a value of type t points to.
func flat(t *types.Type) bool {
	switch t.Kind() {
	case types.TPTR, types.TSLICE:
		return !carries(t.Elem())
	case types.TSTRING:
		return true
	case types.TARRAY:
		return t.NumElem() == 0 || flat(t.Elem())
	case types.TSTRUCT:
		for _, f := range t.Fields() {
			if !flat(f.Type) {
				return false
			}
		}
		return true
	}
	return !carries(t)
}

// carries reports whether a value of type t can hold a pointer the
// analysis follows. Strings are immutable and are not followed; uintptrs
// are, as unsafe code turns them back into pointers.
func carries(t *types.Type) bool {
	if t == nil {
		return true
	}
	switch t.Kind() {
	case types.TUINTPTR, types.TPTR, types.TUNSAFEPTR, types.TFUNC, types.TMAP, types.TCHAN, types.TSLICE, types.TINTER:
		return true
	case types.TARRAY:
		return t.NumElem() > 0 && carries(t.Elem())
	case types.TSTRUCT:
		for _, f := range t.Fields() {
			if carries(f.Type) {
				return true
			}
		}
	}
	return false
}

func (a *analysis) stmts(l ir.Nodes) {
	for _, n := range l {
		a.stmt(n)
	}
}

func (a *analysis) stmt(n ir.Node) {
	if n == nil {
		return
	}
	a.stmts(n.Init())
	switch n.Op() {
	default:
		a.opaqueAt(n)

	case ir.OFALL, ir.OINLMARK, ir.OBREAK, ir.OCONTINUE, ir.OGOTO, ir.OLABEL, ir.ODCL:

	case ir.OBLOCK:
		a.stmts(n.(*ir.BlockStmt).List)

	case ir.OIF:
		n := n.(*ir.IfStmt)
		a.discard(n.Cond)
		a.stmts(n.Body)
		a.stmts(n.Else)

	case ir.OCHECKNIL:
		a.discard(n.(*ir.UnaryExpr).X)

	case ir.OFOR:
		n := n.(*ir.ForStmt)
		a.discard(n.Cond)
		a.stmt(n.Post)
		a.stmts(n.Body)

	case ir.ORANGE:
		n := n.(*ir.RangeStmt)
		x := a.temp()
		a.expr(x.asHole(), n.X)
		kk := a.lvalue(n.Key)
		vk := a.lvalue(n.Value)
		t := n.X.Type()
		switch {
		case t.IsArray():
			a.flow(vk, x)
		case t.IsPtr() && t.Elem().IsArray(), t.IsSlice():
			a.flow(vk.deref(), x)
		case t.IsMap():
			a.flow(kk.deref(), x)
			a.flow(vk.deref(), x)
		case t.IsChan():
			a.flow(kk.deref(), x)
			a.flow(a.mut.asHole(), x)
		case t.IsString(), t.IsInteger():
		default:
			a.opaqueAt(n)
		}
		a.stmts(n.Body)

	case ir.OSWITCH:
		n := n.(*ir.SwitchStmt)
		if guard, ok := n.Tag.(*ir.TypeSwitchGuard); ok {
			x := a.temp()
			a.expr(x.asHole(), guard.X)
			for _, cas := range n.Cases {
				if cv := cas.Var; cv != nil {
					a.flow(a.local(cv).asHole().dotType(cv.Type()), x)
				}
			}
		} else {
			a.discard(n.Tag)
		}
		for _, cas := range n.Cases {
			a.discards(cas.List)
			a.stmts(cas.Body)
		}

	case ir.OSELECT:
		n := n.(*ir.SelectStmt)
		for _, cas := range n.Cases {
			a.stmt(cas.Comm)
			a.stmts(cas.Body)
		}

	case ir.ORECV:
		a.mutate(n.(*ir.UnaryExpr).X)

	case ir.OSEND:
		n := n.(*ir.SendStmt)
		c := a.temp()
		a.expr(c.asHole(), n.Chan)
		a.expr(a.storeThrough(c), n.Value)

	case ir.OAS:
		n := n.(*ir.AssignStmt)
		k := a.lvalue(n.X)
		if n.Y != nil {
			a.expr(k, n.Y)
		}

	case ir.OASOP:
		n := n.(*ir.AssignOpStmt)
		k := a.lvalue(n.X)
		a.expr(k, n.X)
		a.expr(k, n.Y)

	case ir.OAS2:
		n := n.(*ir.AssignListStmt)
		ks := a.lvalues(n.Lhs)
		if len(n.Rhs) != len(ks) {
			a.opaqueAt(n)
			a.discards(n.Rhs)
			break
		}
		for i, r := range n.Rhs {
			a.expr(ks[i], r)
		}

	case ir.OAS2DOTTYPE, ir.OAS2MAPR, ir.OAS2RECV, ir.OSELRECV2:
		n := n.(*ir.AssignListStmt)
		ks := a.lvalues(n.Lhs)
		a.expr(ks[0], n.Rhs[0])

	case ir.OAS2FUNC:
		n := n.(*ir.AssignListStmt)
		a.stmts(n.Rhs[0].Init())
		a.call(a.lvalues(n.Lhs), n.Rhs[0])

	case ir.ORETURN:
		n := n.(*ir.ReturnStmt)
		if len(n.Results) == 0 {
			break
		}
		results := a.fn.Type().Results()
		ks := make([]hole, len(results))
		for i, r := range results {
			ks[i] = a.local(r.Nname.(*ir.Name)).asHole()
		}
		if len(n.Results) != len(ks) {
			if len(n.Results) == 1 {
				a.stmts(n.Results[0].Init())
				a.call(ks, n.Results[0])
				break
			}
			a.opaqueAt(n)
			break
		}
		for i, r := range n.Results {
			a.expr(ks[i], r)
		}

	case ir.OCALLFUNC, ir.OCALLMETH, ir.OCALLINTER, ir.OINLCALL, ir.OCLEAR, ir.OCLOSE, ir.OCOPY, ir.ODELETE, ir.OPANIC, ir.OPRINT, ir.OPRINTLN, ir.ORECOVER:
		a.call(nil, n)

	case ir.OGO, ir.ODEFER:
		a.call(nil, n.(*ir.GoDeferStmt).Call)

	case ir.OTAILCALL:
		a.call(nil, n.(*ir.TailCallStmt).Call)
	}
}

func (a *analysis) opaqueAt(n ir.Node) {
	if a.opaque == "" {
		a.opaque = fmt.Sprintf("%v at %v", n.Op(), base.FmtPos(n.Pos()))
	}
}

func (a *analysis) lvalues(l []ir.Node) []hole {
	ks := make([]hole, len(l))
	for i, n := range l {
		ks[i] = a.lvalue(n)
	}
	return ks
}

// lvalue analyzes n as an assignment's target and returns a hole for the
// value assigned.
func (a *analysis) lvalue(n ir.Node) hole {
	if n == nil || ir.IsBlank(n) {
		return a.discardHole()
	}
	a.stmts(n.Init())
	switch n.Op() {
	case ir.ONAME:
		n := n.(*ir.Name)
		switch {
		case n.Class == ir.PEXTERN:
			g := a.global(n.Linksym())
			a.flow(a.mut.asHole().addr(), g)
			return a.globalStore(g, 0).asHole()
		case a.captured(n):
			return a.storeThrough(a.capture(n))
		}
		return a.local(n).asHole()
	case ir.OLINKSYMOFFSET:
		n := n.(*ir.LinksymOffsetExpr)
		g := a.global(n.Linksym)
		a.flow(a.mut.asHole().addr(), g)
		return a.globalStore(g, 0).asHole()
	case ir.ODOT:
		return a.lvalue(n.(*ir.SelectorExpr).X)
	case ir.OINDEX:
		n := n.(*ir.IndexExpr)
		a.discard(n.Index)
		if n.X.Type().IsArray() {
			return a.lvalue(n.X)
		}
		return a.through(n.X)
	case ir.ODEREF:
		return a.through(n.(*ir.StarExpr).X)
	case ir.ODOTPTR:
		return a.through(n.(*ir.SelectorExpr).X)
	case ir.OINDEXMAP:
		n := n.(*ir.IndexExpr)
		k := a.through(n.X)
		a.expr(k, n.Index)
		return k
	}
	a.opaqueAt(n)
	a.discard(n)
	return a.discardHole()
}

// through returns a hole for a value stored through the pointer n.
func (a *analysis) through(n ir.Node) hole {
	p := a.temp()
	a.expr(p.asHole(), n)
	return a.storeThrough(p)
}

func (a *analysis) discard(n ir.Node) { a.expr(a.discardHole(), n) }

func (a *analysis) discards(l ir.Nodes) {
	for _, n := range l {
		a.discard(n)
	}
}

// expr flows the value of n into k.
func (a *analysis) expr(k hole, n ir.Node) {
	if n == nil {
		return
	}
	a.stmts(n.Init())
	if t := n.Type(); k.derefs >= 0 && t != nil && !t.IsUntyped() && !carries(t) {
		k = a.discardHole()
	}
	switch n.Op() {
	default:
		a.opaqueAt(n)

	case ir.OLITERAL, ir.ONIL, ir.OGETG, ir.OGETCALLERSP, ir.OTYPE, ir.ODYNAMICTYPE:

	case ir.OMETHEXPR:
		n := n.(*ir.SelectorExpr)
		if t := n.X.Type(); t.IsInterface() || t.HasShape() {
			a.flow(k, a.funcRoot(nil))
		} else {
			a.flow(k, a.funcRoot(ir.MethodExprName(n).Linksym()))
		}

	case ir.ONAME:
		n := n.(*ir.Name)
		switch {
		case n.Class == ir.PFUNC:
			a.flow(k, a.funcRoot(n.Linksym()))
		case n.Class == ir.PEXTERN:
			a.flow(k, a.global(n.Linksym()))
		case a.captured(n) && a.self(n):
			// The closure itself, whose value is its context.
			a.flow(k, a.context())
		case a.captured(n):
			a.flow(k.deref(), a.capture(n))
		default:
			a.flow(k, a.local(n))
		}

	case ir.OLINKSYMOFFSET:
		a.flow(k, a.global(n.(*ir.LinksymOffsetExpr).Linksym))

	case ir.OPLUS, ir.ONEG, ir.OBITNOT:
		a.expr(k, n.(*ir.UnaryExpr).X)
	case ir.ONOT:
		a.discard(n.(*ir.UnaryExpr).X)
	case ir.OADD, ir.OSUB, ir.OOR, ir.OXOR, ir.OMUL, ir.ODIV, ir.OMOD, ir.OAND, ir.OANDNOT:
		n := n.(*ir.BinaryExpr)
		a.expr(k, n.X)
		a.expr(k, n.Y)
	case ir.OLSH, ir.ORSH:
		n := n.(*ir.BinaryExpr)
		a.expr(k, n.X)
		a.discard(n.Y)
	case ir.OEQ, ir.ONE, ir.OLT, ir.OLE, ir.OGT, ir.OGE:
		n := n.(*ir.BinaryExpr)
		a.discard(n.X)
		a.discard(n.Y)
	case ir.OANDAND, ir.OOROR:
		n := n.(*ir.LogicalExpr)
		a.discard(n.X)
		a.discard(n.Y)

	case ir.OADDR:
		a.expr(k.addr(), n.(*ir.AddrExpr).X)
	case ir.ODEREF:
		a.expr(k.deref(), n.(*ir.StarExpr).X)
	case ir.ODOT, ir.ODOTMETH, ir.ODOTINTER:
		a.expr(k, n.(*ir.SelectorExpr).X)
	case ir.ODOTPTR:
		a.expr(k.deref(), n.(*ir.SelectorExpr).X)
	case ir.ODOTTYPE, ir.ODOTTYPE2:
		n := n.(*ir.TypeAssertExpr)
		a.expr(k.dotType(n.Type()), n.X)
	case ir.ODYNAMICDOTTYPE, ir.ODYNAMICDOTTYPE2:
		n := n.(*ir.DynamicTypeAssertExpr)
		a.expr(k.dotType(n.Type()), n.X)
		a.discard(n.SrcRType)
		a.discard(n.RType)
		a.discard(n.ITab)
	case ir.OINDEX:
		n := n.(*ir.IndexExpr)
		if n.X.Type().IsArray() {
			a.expr(k, n.X)
		} else {
			a.expr(k.deref(), n.X)
		}
		a.discard(n.Index)
	case ir.OINDEXMAP:
		n := n.(*ir.IndexExpr)
		a.expr(k.deref(), n.X)
		a.discard(n.Index)
	case ir.OSLICE, ir.OSLICEARR, ir.OSLICE3, ir.OSLICE3ARR, ir.OSLICESTR:
		n := n.(*ir.SliceExpr)
		a.expr(k, n.X)
		a.discard(n.Low)
		a.discard(n.High)
		a.discard(n.Max)

	case ir.OCONV, ir.OCONVNOP:
		a.expr(k, n.(*ir.ConvExpr).X)
	case ir.OCONVIFACE:
		n := n.(*ir.ConvExpr)
		if !n.X.Type().IsInterface() {
			a.flow(k, a.typeRoot(n.X.Type()))
			if !types.IsDirectIface(n.X.Type()) {
				k = a.spill(k, n)
			}
		}
		a.expr(k, n.X)
	case ir.OMAKEFACE:
		a.expr(k, n.(*ir.BinaryExpr).Y)
	case ir.OITAB, ir.OIDATA, ir.OSPTR:
		a.expr(k, n.(*ir.UnaryExpr).X)
	case ir.OSLICE2ARR:
		a.expr(k.deref(), n.(*ir.ConvExpr).X)
	case ir.OSLICE2ARRPTR:
		a.expr(k, n.(*ir.ConvExpr).X)
	case ir.ORECV:
		c := a.mutate(n.(*ir.UnaryExpr).X)
		a.flow(k.deref(), c)

	case ir.OCALLFUNC, ir.OCALLMETH, ir.OCALLINTER, ir.OINLCALL,
		ir.OLEN, ir.OCAP, ir.OMIN, ir.OMAX, ir.OCOMPLEX, ir.OREAL, ir.OIMAG, ir.OAPPEND, ir.OCOPY, ir.ORECOVER,
		ir.OUNSAFEADD, ir.OUNSAFESLICE, ir.OUNSAFESTRING, ir.OUNSAFESTRINGDATA, ir.OUNSAFESLICEDATA:
		a.call([]hole{k}, n)

	case ir.ONEW:
		a.spill(k, n)
	case ir.OMAKESLICE, ir.OMAKECHAN, ir.OMAKEMAP:
		n := n.(*ir.MakeExpr)
		a.spill(k, n)
		a.discard(n.Len)
		a.discard(n.Cap)
	case ir.OMOVE2HEAP:
		n := n.(*ir.MoveToHeapExpr)
		s := a.valueOf(n.Slice)
		a.flow(k, s)
		a.flow(a.spill(k, n).deref(), s)

	case ir.OMETHVALUE:
		n := n.(*ir.SelectorExpr)
		a.flow(k, a.funcRoot(nil))
		a.expr(a.spill(k, n), n.X)

	case ir.OPTRLIT:
		n := n.(*ir.AddrExpr)
		a.expr(a.spill(k, n), n.X)

	case ir.OARRAYLIT, ir.OSLICELIT:
		n := n.(*ir.CompLitExpr)
		if n.Op() == ir.OSLICELIT {
			k = a.spill(k, n)
		}
		for _, elt := range n.List {
			if elt.Op() == ir.OKEY {
				elt = elt.(*ir.KeyExpr).Value
			}
			a.expr(k, elt)
		}

	case ir.OSTRUCTLIT:
		n := n.(*ir.CompLitExpr)
		for _, elt := range n.List {
			a.expr(k, elt.(*ir.StructKeyExpr).Value)
		}

	case ir.OMAPLIT:
		n := n.(*ir.CompLitExpr)
		m := a.spill(k, n)
		for _, elt := range n.List {
			elt := elt.(*ir.KeyExpr)
			a.expr(m, elt.Key)
			a.expr(m, elt.Value)
		}

	case ir.OCLOSURE:
		n := n.(*ir.ClosureExpr)
		made := a.newLoc(nil)
		a.sinks = append(a.sinks, sink{effsum.SinkClosure, a.sym(n.Func.Linksym()), 0, made, false})
		a.flow(k, a.funcRoot(n.Func.Linksym()))
		c := a.spill(a.tee(k, made.asHole()), n)
		for _, cv := range n.Func.ClosureVars {
			if cv.Outer == nil {
				continue
			}
			if cv.Byval() {
				a.expr(c, cv.Outer)
			} else {
				a.expr(c.addr(), cv.Outer)
			}
		}

	case ir.ORUNES2STR, ir.OBYTES2STR, ir.OSTR2RUNES, ir.OSTR2BYTES, ir.ORUNESTR, ir.OBYTES2STRTMP, ir.OSTR2BYTESTMP:
		a.spill(k, n)
		a.discard(n.(*ir.ConvExpr).X)

	case ir.OADDSTR:
		a.discards(n.(*ir.AddStringExpr).List)

	case ir.OSLICEHEADER:
		n := n.(*ir.SliceHeaderExpr)
		a.expr(k, n.Ptr)
		a.discard(n.Len)
		a.discard(n.Cap)
	}
}

// valueOf returns a location holding the value of n.
func (a *analysis) valueOf(n ir.Node) *loc {
	t := a.temp()
	a.expr(t.asHole(), n)
	return t
}

// call analyzes a call, including builtin calls, whose results flow to
// ks (nil if unused).
func (a *analysis) call(ks []hole, n ir.Node) {
	result := func(i int) hole {
		if i < len(ks) {
			return ks[i]
		}
		return a.discardHole()
	}
	switch n.Op() {
	default:
		a.opaqueAt(n)

	case ir.OCALLFUNC, ir.OCALLMETH, ir.OCALLINTER:
		n := n.(*ir.CallExpr)
		if n.IsCompilerVarLive {
			a.discards(n.Args)
			return
		}
		if ir.IsIntrinsicCall(n) {
			a.intrinsic(result, n)
			return
		}
		var c effsum.Call
		var recv ir.Node
		args := n.Args
		var callee ir.Node
		fntype := n.Fun.Type()
		switch {
		case n.Op() == ir.OCALLINTER:
			sel := n.Fun.(*ir.SelectorExpr)
			recv = sel.X
			c = effsum.Call{Kind: effsum.CallMethod, Name: sel.Sel.Name, Sig: sigName(fntype, nil)}
		case n.Fun.Op() == ir.ODOTMETH:
			sel := n.Fun.(*ir.SelectorExpr)
			recv = sel.X
			c = effsum.Call{Kind: effsum.CallStatic, Sym: a.sym(ir.MethodExprName(sel).Linksym())}
		default:
			if fn := ir.StaticCalleeName(n.Fun); fn != nil {
				c = effsum.Call{Kind: effsum.CallStatic, Sym: a.sym(fn.Linksym())}
				if n.Fun.Op() == ir.OCLOSURE {
					callee = n.Fun
				}
			} else {
				c = effsum.Call{Kind: effsum.CallFunc, Sig: sigName(fntype, nil)}
				callee = n.Fun
			}
		}
		if recv != nil {
			args = append([]ir.Node{recv}, args...)
		}
		ci := len(a.calls)
		c.NArg = len(args)
		c.NResult = fntype.NumResults()
		a.calls = append(a.calls, c)
		if callee != nil {
			l := a.newLoc(nil)
			a.sinks = append(a.sinks, sink{effsum.SinkCallee, ci, 0, l, true})
			a.expr(l.asHole(), callee)
		}
		for i, arg := range args {
			l := a.newLoc(nil)
			a.sinks = append(a.sinks, sink{effsum.SinkArg, ci, i, l, arg.Type() != nil && arg.Type().Kind() == types.TFUNC})
			a.expr(l.asHole(), arg)
		}
		for i := 0; i < c.NResult; i++ {
			if k := result(i); k.dst != nil {
				a.flow(k, a.newRoot(effsum.RootResult, ci, i, nil))
			}
		}

	case ir.OINLCALL:
		n := n.(*ir.InlinedCallExpr)
		a.stmts(n.Body)
		for i, r := range n.ReturnVars {
			a.expr(result(i), r)
		}

	case ir.OAPPEND:
		n := n.(*ir.CallExpr)
		s := a.mutate(n.Args[0])
		k := result(0)
		a.flow(k, s)
		grown := a.spill(k, n)
		a.flow(grown.deref(), s)
		stored := a.tee(a.storeThrough(s), grown)
		if n.IsDDD {
			// The elements are copied, which carry nothing if their
			// type holds no pointer.
			if t := n.Args[1].Type(); t.IsSlice() && carries(t.Elem()) {
				a.expr(stored.deref(), n.Args[1])
			} else {
				a.discard(n.Args[1])
			}
		} else {
			for _, x := range n.Args[1:] {
				a.expr(stored, x)
			}
		}
		a.discard(n.RType)

	case ir.OCOPY:
		n := n.(*ir.BinaryExpr)
		dst := a.mutate(n.X)
		if t := n.Y.Type(); t.IsSlice() && carries(t.Elem()) {
			a.expr(a.storeThrough(dst).deref(), n.Y)
		} else {
			a.discard(n.Y)
		}
		a.discard(n.RType)

	case ir.OPANIC:
		a.expr(a.exp.asHole(), n.(*ir.UnaryExpr).X)

	case ir.OCOMPLEX:
		n := n.(*ir.BinaryExpr)
		a.discard(n.X)
		a.discard(n.Y)

	case ir.ODELETE:
		n := n.(*ir.CallExpr)
		a.mutate(n.Args[0])
		a.discards(n.Args[1:])
		a.discard(n.RType)

	case ir.OPRINT, ir.OPRINTLN, ir.ORECOVER:
		n := n.(*ir.CallExpr)
		a.discards(n.Args)
		a.discard(n.RType)

	case ir.OMIN, ir.OMAX:
		n := n.(*ir.CallExpr)
		for _, x := range n.Args {
			a.expr(result(0), x)
		}
		a.discard(n.RType)

	case ir.OLEN, ir.OCAP, ir.OREAL, ir.OIMAG:
		a.discard(n.(*ir.UnaryExpr).X)

	case ir.OCLOSE, ir.OCLEAR:
		a.mutate(n.(*ir.UnaryExpr).X)

	case ir.OUNSAFESTRINGDATA, ir.OUNSAFESLICEDATA:
		a.expr(result(0), n.(*ir.UnaryExpr).X)

	case ir.OUNSAFEADD, ir.OUNSAFESLICE, ir.OUNSAFESTRING:
		n := n.(*ir.BinaryExpr)
		a.expr(result(0), n.X)
		a.discard(n.Y)
		a.discard(n.RType)
	}
}

// intrinsic analyzes a call the back end turns into instructions: it
// can write what its pointer arguments point to, store its other
// arguments there, and return what is there.
func (a *analysis) intrinsic(result func(int) hole, n *ir.CallExpr) {
	args := n.Args
	if n.Op() == ir.OCALLFUNC && n.Fun.Op() == ir.ODOTMETH {
		args = append([]ir.Node{n.Fun.(*ir.SelectorExpr).X}, args...)
	}
	var vals, ptrs []*loc
	for _, arg := range args {
		l := a.valueOf(arg)
		if t := arg.Type(); carries(t) {
			vals = append(vals, l)
			if t.IsPtr() || t.IsUnsafePtr() {
				ptrs = append(ptrs, l)
			}
		}
	}
	for _, p := range ptrs {
		k := a.storeThrough(p)
		for _, v := range vals {
			if v != p {
				a.flow(k, v)
			}
		}
		for i := 0; i < n.Fun.Type().NumResults(); i++ {
			a.flow(result(i).deref(), p)
		}
	}
}

// sigName returns the link name of t's type as a func value, with recv
// first if not nil.
func sigName(t, recv *types.Type) string {
	var in, out []*types.Field
	if recv != nil {
		in = append(in, types.NewField(base.Pos, nil, recv))
	}
	for _, f := range t.Params() {
		p := types.NewField(base.Pos, nil, f.Type)
		p.SetIsDDD(f.IsDDD())
		in = append(in, p)
	}
	for _, f := range t.Results() {
		out = append(out, types.NewField(base.Pos, nil, f.Type))
	}
	return types.TypeSymName(types.NewSignature(nil, in, out))
}

// walk computes, for each location the values flowing into start come
// from, its relation to start, and returns those locations.
func (a *analysis) walk(start *loc) []*loc {
	return a.walkTo(start, nil)
}

// walkTo is walk, but it does not go past the locations stop reports.
func (a *analysis) walkTo(start *loc, stop func(*loc) bool) []*loc {
	a.gen++
	a.visited = a.visited[:0]
	var queue []*loc
	push := func(l *loc, r *effsum.Rel) {
		if l.gen != a.gen {
			l.gen = a.gen
			l.rel = effsum.Rel{}
			l.queued = false
			a.visited = append(a.visited, l)
		}
		if l.rel.Union(r) && !l.queued {
			l.queued = true
			queue = append(queue, l)
		}
	}
	for _, e := range start.edges {
		var r effsum.Rel
		r.Add(e.derefs, 1)
		push(e.src, &r)
	}
	for len(queue) > 0 {
		l := queue[0]
		queue = queue[1:]
		l.queued = false
		if stop != nil && stop(l) {
			continue
		}
		for _, e := range l.edges {
			r := l.rel.Step(e.derefs)
			push(e.src, &r)
		}
	}
	return a.visited
}

// resolveStores flows each stored value into the local variables and
// allocations its pointer can point to, or exposes it, until nothing
// changes: a store can make a pointer another store goes through point
// further.
func (a *analysis) resolveStores() {
	for changed := true; changed; {
		changed = false
		for i := range a.stores {
			s := &a.stores[i]
			expose := false
			var targets []*loc
			type deepStore struct {
				l     *loc
				depth int
			}
			var deep []deepStore // into memory of what the function is given
			for _, l := range a.walk(s.ptr) {
				if l.root >= 0 && a.roots[l.root].kind == effsum.RootFunc {
					// A function's value, whose memory nothing writes.
					continue
				}
				each := l.rel.Each
				if l.rel.Over != 0 {
					// The memory stored in is the root's at a depth
					// from Over-1 to 1+OverX: each as a pair of floor 1.
					over := effsum.Rel{Mask: l.rel.Mask}
					lo, hi := l.rel.Over-1, 1+l.rel.OverX
					if hi > effsum.MaxX && hi >= lo {
						over.AddFrom(lo-1, 1)
					}
					for d := lo; d <= min(hi, effsum.MaxX); d++ {
						over.Add(d-1, 1)
					}
					each = over.Each
				}
				each(func(x, f int, sat bool) {
					if f != 1 {
						return
					}
					switch {
					case x == -1 && !sat && !l.global:
						targets = append(targets, l)
					case l.global && x == -1 && !sat:
						// Into the global's own storage. Deeper,
						// the memory can also be a local's of
						// other code, which writes it unseen.
						targets = append(targets, a.globalStore(l, 0))
					case l.root >= 0 && a.roots[l.root].kind == effsum.RootType:
						// Its memory is the converted value's,
						// which relates to the store on its own.
					case l.root >= 0 && !sat && x >= 0 && 1+x <= effsum.MaxX && a.roots[l.root].kind == effsum.RootResult:
						// Into the memory of what a call returned,
						// which the composition resolves.
						deep = append(deep, deepStore{l, 1 + x})
					case l.root >= 0 && !sat && x >= 0 && 1+x <= effsum.MaxX &&
						(a.roots[l.root].kind == effsum.RootParam || a.roots[l.root].kind == effsum.RootContext):
						// Into the memory of what the function is
						// given: its callers resolve where to.
						deep = append(deep, deepStore{l, 1 + x})
					case l.root >= 0:
						expose = true
					}
				})
			}
			if !expose && !s.exposed {
				// Exposed, it can be anywhere.
				for _, d := range deep {
					targets = append(targets, a.rootStore(d.l, d.depth))
				}
			}
			for _, l := range targets {
				if s.targets == nil {
					s.targets = map[*loc]bool{}
				}
				if !s.targets[l] {
					s.targets[l] = true
					l.edges = append(l.edges, edge{s.val, 0})
					changed = true
				}
			}
			if expose && !s.exposed {
				s.exposed = true
				a.exp.edges = append(a.exp.edges, edge{s.val, 0})
				changed = true
			}
		}
	}
}

// holdsIface reports whether a value of type t is or has in it an
// interface, rather than only in what it points to.
func holdsIface(t *types.Type) bool {
	switch t.Kind() {
	case types.TINTER:
		return true
	case types.TSTRUCT:
		for _, f := range t.Fields() {
			if holdsIface(f.Type) {
				return true
			}
		}
	case types.TARRAY:
		return t.NumElem() > 0 && holdsIface(t.Elem())
	}
	return false
}

func (a *analysis) summary() *effsum.Summary {
	fn := a.fn
	sum := &effsum.Summary{
		NParam:  len(fn.Type().RecvParams()),
		NResult: fn.Type().NumResults(),
		Calls:   a.calls,
	}
	var recv *types.Type
	if r := fn.Type().Recv(); r != nil {
		recv = r.Type
	}
	sum.Sig = sigName(fn.Type(), recv)
	for i, p := range fn.Type().RecvParams() {
		if i < 16 && !holdsIface(p.Type) {
			sum.Plain |= 1 << i
		}
		if i < 31 && flat(p.Type) {
			sum.Flat |= 1 << i
		}
	}
	for i, r := range fn.Type().Results() {
		if i < 16 && !holdsIface(r.Type) {
			sum.Plain |= 1 << (16 + i)
		}
	}
	if len(fn.ClosureVars) > 0 {
		sum.Flags |= effsum.FlagClosure
	}
	if a.opaque != "" {
		sum.Flags |= effsum.FlagOpaque
	}
	a.markLocals()
	a.markFuncs()
	roots := make([]effsum.Root, len(a.roots))
	for i, r := range a.roots {
		roots[i] = effsum.Root{Kind: r.kind, A: r.a, B: r.b, Exposes: -1}
	}
	for _, l := range a.walk(a.mut) {
		if l.root < 0 {
			continue
		}
		r := &roots[l.root]
		// The pointer's memory at depth 1 is written.
		w, _ := l.rel.Writes(1 << 1)
		r.Writes |= w
		if !l.global && a.roots[l.root].kind != effsum.RootLocal {
			// A param's or result's own variable is the function's.
			r.Writes &^= 1
		}
	}
	for _, l := range a.walk(a.exp) {
		if l.root >= 0 {
			r := &roots[l.root]
			r.Exposes = minExposed(r.Exposes, l.rel.Exposes(1))
		}
	}
	for _, s := range a.sinks {
		for _, l := range a.walk(s.l) {
			if l.root >= 0 && !l.rel.Empty() {
				r := &roots[l.root]
				r.Flows = append(r.Flows, effsum.Flow{Kind: s.kind, A: s.a, B: s.b, Rel: l.rel})
			}
		}
	}
	for _, r := range roots {
		if r.Writes != 0 || r.Exposes >= 0 || len(r.Flows) > 0 {
			sort.Slice(r.Flows, func(i, j int) bool {
				x, y := r.Flows[i], r.Flows[j]
				if x.Kind != y.Kind {
					return x.Kind < y.Kind
				}
				if x.A != y.A {
					return x.A < y.A
				}
				return x.B < y.B
			})
			sum.Roots = append(sum.Roots, r)
		}
	}
	sum.NSyms = len(a.syms)
	return sum
}

// markLocals makes roots of the local variables and allocations whose
// memory other code can reach: those a call is given or the function
// stores in memory it does not own. Callees and callers can store into
// that memory, and the function can see what they stored there; the
// image tool resolves what. What the function stores in such a local's
// memory below its own storage flows to the local's store sinks.
// markFuncs flows the root of any function into each sink of a function
// a call can call whose value can be other than the functions, and the
// params of func type, at offset 0 from it: an address of a variable or of
// an allocation other than a closure's, or a param of another type, as
// unsafe code makes a function of.
func (a *analysis) markFuncs() {
	params := a.fn.Type().RecvParams()
	made := func(l *loc) bool {
		return l.n != nil && (l.n.Op() == ir.OCLOSURE || l.n.Op() == ir.OMETHVALUE)
	}
	for _, s := range a.sinks {
		if !s.fn {
			continue
		}
		other := false
		for _, l := range a.walkTo(s.l, made) {
			if made(l) {
				continue
			}
			if l.root >= 0 {
				r := a.roots[l.root]
				if r.kind == effsum.RootFunc {
					continue
				}
				if r.kind == effsum.RootParam && params[r.a].Type.Kind() != types.TFUNC {
					l.rel.Each(func(x, f int, sat bool) {
						if x == 0 {
							other = true
						}
					})
				}
			}
			if l.rel.Over != 0 {
				other = true
			}
			l.rel.Each(func(x, f int, sat bool) {
				if x < 0 {
					other = true
				}
			})
		}
		if other {
			s.l.edges = append(s.l.edges, edge{a.funcRoot(nil), 0})
		}
	}
}

func (a *analysis) markLocals() {
	for done := 0; ; {
		// One walk from all the new sinks: a location is marked if what
		// any of them holds can be its storage.
		var start loc
		for _, s := range a.sinks[done:] {
			if s.kind != effsum.SinkResult {
				start.edges = append(start.edges, edge{s.l, 0})
			}
		}
		done = len(a.sinks)
		marked := map[*loc]bool{}
		for _, l := range a.walk(&start) {
			if l.root >= 0 || l.global || l.n == nil {
				continue
			}
			if n, ok := l.n.(*ir.Name); ok && a.captured(n) {
				// The address of a variable in the context.
				continue
			}
			mark := l.rel.Over != 0
			l.rel.Each(func(x, f int, sat bool) {
				if f == 1 && x <= -1 {
					mark = true
				}
			})
			if mark {
				l.root = len(a.roots)
				a.roots = append(a.roots, rootInfo{effsum.RootLocal, a.nlocal, 0, l})
				a.nlocal++
				marked[l] = true
			}
		}
		for i := range a.stores {
			st := &a.stores[i]
			if st.exposed {
				continue
			}
			for _, l := range a.walk(st.ptr) {
				if !marked[l] {
					continue
				}
				expose := false
				var depths []int
				if l.rel.Over != 0 {
					// Stored in its memory at a depth from Over-1
					// to 1+OverX; at 0, in its own storage.
					lo, hi := max(l.rel.Over-1, 1), 1+l.rel.OverX
					if hi > effsum.MaxX && hi >= lo {
						expose = true
					}
					for d := lo; d <= min(hi, effsum.MaxX); d++ {
						depths = append(depths, d)
					}
				}
				l.rel.Each(func(x, f int, sat bool) {
					switch {
					case f != 1 || x < 0:
						// Into its own storage the value flows.
					case sat || 1+x > effsum.MaxX:
						expose = true
					default:
						depths = append(depths, 1+x)
					}
				})
				if expose {
					st.exposed = true
					a.flow(a.exp.asHole(), st.val)
					break
				}
				for _, d := range depths {
					a.flow(a.rootStore(l, d).asHole(), st.val)
				}
			}
		}
		if done == len(a.sinks) {
			break
		}
	}
}

func minExposed(a, b int) int {
	if a < 0 || b >= 0 && b < a {
		return b
	}
	return a
}

func (a *analysis) dump(s *effsum.Summary) {
	name := func(r effsum.Root) string {
		switch r.Kind {
		case effsum.RootParam:
			return fmt.Sprintf("param%d", r.A)
		case effsum.RootContext:
			return "ctx"
		case effsum.RootGlobal:
			return a.syms[r.A].Name
		case effsum.RootResult:
			return fmt.Sprintf("call%d.r%d", r.A, r.B)
		case effsum.RootType:
			return "conv " + a.syms[r.A].Name
		case effsum.RootLocal:
			for _, ri := range a.roots {
				if ri.kind == effsum.RootLocal && ri.a == r.A && ri.l != nil && ri.l.n != nil {
					return fmt.Sprintf("local%d (%v %v)", r.A, ri.l.n, ir.Line(ri.l.n))
				}
			}
			return fmt.Sprintf("local%d", r.A)
		case effsum.RootFunc:
			if r.B == 1 {
				return "func ?"
			}
			return "func " + a.syms[r.A].Name
		}
		return "?"
	}
	fmt.Printf("effects %s: flags %d, %d calls", a.fn.LinksymABI(a.fn.ABI).Name, s.Flags, len(s.Calls))
	if a.opaque != "" {
		fmt.Printf(", opaque: %s", a.opaque)
	}
	fmt.Println()
	for i, c := range s.Calls {
		switch c.Kind {
		case effsum.CallStatic:
			fmt.Printf("\tcall%d %s\n", i, a.syms[c.Sym].Name)
		case effsum.CallMethod:
			fmt.Printf("\tcall%d .%s %s\n", i, c.Name, c.Sig)
		case effsum.CallFunc:
			fmt.Printf("\tcall%d func %s\n", i, c.Sig)
		}
	}
	for _, r := range s.Roots {
		fmt.Printf("\t%s: writes %#x exposes %d\n", name(r), uint32(r.Writes), r.Exposes)
		for _, f := range r.Flows {
			var pairs []string
			f.Rel.Each(func(x, fl int, sat bool) {
				p := fmt.Sprintf("%d/%d", x, fl)
				if sat {
					p = fmt.Sprintf(">=%d/%d", x, fl)
				}
				pairs = append(pairs, p)
			})
			switch {
			case f.Rel.Over == 0:
			case f.Rel.OverX >= effsum.NoBound:
				pairs = append(pairs, fmt.Sprintf("over%d", f.Rel.Over-1))
			default:
				pairs = append(pairs, fmt.Sprintf("over%d..j%+d", f.Rel.Over-1, f.Rel.OverX))
			}
			fmt.Printf("\t\t-> %d.%d.%d %v\n", f.Kind, f.A, f.B, pairs)
		}
	}
}
