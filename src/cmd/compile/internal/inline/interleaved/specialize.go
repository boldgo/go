// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interleaved

import (
	"cmd/compile/internal/base"
	"cmd/compile/internal/inline"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/pgoir"
	"cmd/compile/internal/typecheck"
	"cmd/compile/internal/types"
	"fmt"
	"slices"
)

// A specializer redirects calls that pass a known function to a
// function parameter to a copy of the callee with that parameter
// bound: the copy calls the function directly, which lets the inliner
// inline it. slices.SortFunc(s, cmp.Compare) sorts as fast as
// slices.Sort.
//
// The copy, a clone, is a wrapper that calls the callee with the bound
// function, with that call inlined whatever its cost. Wrappers are
// hidden from tracebacks, so the stack looks the same as without the
// clone. Calls in the clone that pass the bound function on, including
// recursive calls, are redirected in turn.
type specializer struct {
	profile *pgoir.Profile
	clones  map[specKey]*ir.Func // nil if the callee cannot be specialized
	isClone map[*ir.Func]bool
	todo    []specTodo
	cost    map[*ir.Func]int32 // callee cost; -1 if not specializable
	n       int

	gainsParam map[paramUse]bool
}

type specKey struct {
	callee *ir.Func
	param  int
	bound  any // the bound function, or the origin of a function literal
}

type specTodo struct {
	clone, callee *ir.Func
	call          *ir.CallExpr
}

func newSpecializer(profile *pgoir.Profile) *specializer {
	if base.Debug.FuncSpec == 0 || base.Flag.LowerL == 0 {
		return nil
	}
	return &specializer{
		profile: profile,
		clones:  make(map[specKey]*ir.Func),
		isClone: make(map[*ir.Func]bool),
		cost:    make(map[*ir.Func]int32),

		gainsParam: make(map[paramUse]bool),
	}
}

// specializeCalls redirects the calls of s.fn that are not inlined, then
// finishes the clones that need it.
func (sp *specializer) specializeCalls(s *inlClosureState) {
	sp.redirect(s)
	for len(sp.todo) > 0 {
		t := sp.todo[0]
		sp.todo = sp.todo[1:]
		sp.finish(t)
	}
}

func (sp *specializer) redirect(s *inlClosureState) {
	var loops map[*ir.CallExpr]bool
	inLoop := func(call *ir.CallExpr) bool {
		if loops == nil {
			loops = callsInLoops(s.fn)
		}
		return loops[call]
	}
	for _, p := range s.parens {
		if call, ok := p.X.(*ir.CallExpr); ok {
			sp.redirectCall(s.fn, call, inLoop)
		}
	}
}

// callsInLoops returns the calls of fn in loops.
func callsInLoops(fn *ir.Func) map[*ir.CallExpr]bool {
	m := make(map[*ir.CallExpr]bool)
	var visit func(n ir.Node, loop bool) bool
	visit = func(n ir.Node, loop bool) bool {
		switch n.Op() {
		case ir.OFOR, ir.ORANGE:
			loop = true
		case ir.OCALLFUNC:
			if loop {
				m[n.(*ir.CallExpr)] = true
			}
		}
		return ir.DoChildren(n, func(n ir.Node) bool { return visit(n, loop) })
	}
	ir.DoChildren(fn, func(n ir.Node) bool { return visit(n, false) })
	return m
}

func (sp *specializer) redirectCall(caller *ir.Func, call *ir.CallExpr, inLoop func(*ir.CallExpr) bool) {
	if call.Op() != ir.OCALLFUNC || call.GoDefer || call.NoInline {
		return
	}
	name, ok := call.Fun.(*ir.Name)
	if !ok || name.Class != ir.PFUNC || name.Func == nil {
		return
	}
	callee := name.Func
	if callee.Nname.Defn == nil || sp.isClone[callee] {
		return // no body, or a clone
	}
	params := callee.Type().Params()
	if len(params) != len(call.Args) {
		return
	}
	for i, arg := range call.Args {
		if arg.Type().Kind() != types.TFUNC {
			continue
		}
		bound := boundFunc(arg)
		if bound == nil || bound == callee {
			if base.Debug.FuncSpec > 2 {
				base.WarnfAt(call.Pos(), "not specializing call to %v: argument %d is %v", callee.Nname, i, ir.StaticValue(arg).Op())
			}
			continue
		}
		p, ok := params[i].Nname.(*ir.Name)
		if !ok || !pure(arg) || !sp.gains(callee, p, inLoop(call)) {
			if base.Debug.FuncSpec > 2 {
				base.WarnfAt(call.Pos(), "not specializing call to %v for %v: pure %v, in loop %v", callee.Nname, bound.Nname, pure(arg), inLoop(call))
			}
			continue
		}
		clone := sp.clone(caller, call, callee, i, bound)
		if clone == nil {
			continue
		}
		if base.Debug.FuncSpec > 1 {
			base.WarnfAt(call.Pos(), "specializing call to %v for %v", callee.Nname, bound.Nname)
		}
		call.Fun = clone.Nname
		call.Args = slices.Delete(call.Args, i, i+1)
		return
	}
}

// pure reports whether n can be dropped without losing side effects.
func pure(n ir.Node) bool {
	for {
		switch n.Op() {
		case ir.OCONVNOP:
			n = n.(*ir.ConvExpr).X
		case ir.OPAREN:
			n = n.(*ir.ParenExpr).X
		case ir.ONAME, ir.OCLOSURE:
			return true
		default:
			return false
		}
	}
}

// boundFunc returns the function n always evaluates to, if it is a
// declared function or a function literal that captures nothing.
func boundFunc(n ir.Node) *ir.Func {
	switch v := ir.StaticValue(n).(type) {
	case *ir.Name:
		if v.Class == ir.PFUNC && v.Func != nil && v.Type().Recv() == nil {
			return v.Func
		}
	case *ir.ClosureExpr:
		if len(v.Func.ClosureVars) == 0 {
			return v.Func
		}
	}
	return nil
}

// gains reports whether binding parameter p of fn pays: fn calls p, or
// passes it to a call, in a loop or a recursive call, or passes it to a
// function for which this holds. When the call of fn is itself in a loop,
// any use of p will do. Binding does not pay if fn assigns p.
func (sp *specializer) gains(fn *ir.Func, p *ir.Name, inLoop bool) bool {
	k := paramUse{p, inLoop}
	if r, ok := sp.gainsParam[k]; ok {
		return r // false while being computed, for recursive functions
	}
	sp.gainsParam[k] = false
	r := p.Curfn == fn && !p.Addrtaken() && !ir.Reassigned(p) && sp.hot(fn, p, inLoop)
	sp.gainsParam[k] = r
	return r
}

type paramUse struct {
	p    *ir.Name
	loop bool
}

func (sp *specializer) hot(fn *ir.Func, p *ir.Name, loop bool) bool {
	found := false
	var visit func(n ir.Node, loop bool) bool
	visit = func(n ir.Node, loop bool) bool {
		switch n.Op() {
		case ir.OFOR, ir.ORANGE:
			loop = true
		case ir.OCALLFUNC:
			found = sp.hotCall(fn, p, n.(*ir.CallExpr), loop)
		}
		return found || ir.DoChildren(n, func(n ir.Node) bool { return visit(n, loop) })
	}
	ir.DoChildren(fn, func(n ir.Node) bool { return visit(n, loop) })
	return found
}

func (sp *specializer) hotCall(fn *ir.Func, p *ir.Name, call *ir.CallExpr, loop bool) bool {
	if loop && ir.StaticValue(call.Fun) == p {
		return true
	}
	for i, arg := range call.Args {
		if ir.StaticValue(arg) != p {
			continue
		}
		if loop {
			return true
		}
		name, ok := call.Fun.(*ir.Name)
		if !ok || name.Class != ir.PFUNC || name.Func == nil || name.Func.Nname.Defn == nil {
			continue
		}
		callee := name.Func
		if callee == fn {
			return true
		}
		params := callee.Type().Params()
		if len(params) != len(call.Args) {
			continue
		}
		if q, ok := params[i].Nname.(*ir.Name); ok && sp.gains(callee, q, false) {
			return true
		}
	}
	return false
}

// clone returns the clone of callee with parameter param bound to
// bound, creating it if needed, or nil if callee cannot be cloned.
func (sp *specializer) clone(caller *ir.Func, call *ir.CallExpr, callee *ir.Func, param int, bound *ir.Func) *ir.Func {
	key := specKey{callee, param, bound}
	if o := inline.ClosureOrigin(bound); o != nil {
		key.bound = o
	}
	if c, ok := sp.clones[key]; ok {
		return c
	}
	cost, ok := sp.cost[callee]
	if !ok {
		cost = -1
		if c, ok := inline.SpecializeCost(callee, sp.profile); ok {
			cost = c
		}
		sp.cost[callee] = cost
	}
	if cost < 0 || cost > int32(base.Debug.FuncSpecBudget) {
		if base.Debug.FuncSpec > 2 {
			base.WarnfAt(call.Pos(), "not specializing call to %v for %v: cost %d", callee.Nname, bound.Nname, cost)
		}
		sp.clones[key] = nil
		return nil
	}
	if bound.OClosure != nil {
		inline.CanInline(bound, sp.profile) // a copy made by inlining is not checked yet
	}

	pos := base.AutogeneratedPos
	sp.n++
	sym := types.LocalPkg.Lookup(fmt.Sprintf("%s.spec%d", callee.Sym().Name, sp.n))
	var params []*types.Field
	for i, p := range callee.Type().Params() {
		if i != param {
			params = append(params, copyField(p))
		}
	}
	var results []*types.Field
	for _, r := range callee.Type().Results() {
		results = append(results, copyField(r))
	}
	fn := ir.NewFunc(pos, pos, sym, types.NewSignature(nil, params, results))
	fn.DeclareParams(true)
	fn.SetWrapper(true)
	fn.SetInlinabilityChecked(true)
	fn.SetCompiledByImport(caller.CompiledByImport())

	var args []ir.Node
	j := 0
	for i, p := range callee.Type().Params() {
		if i == param {
			var g ir.Node = bound.Nname
			if !types.IdenticalStrict(g.Type(), p.Type) {
				conv := ir.NewConvExpr(pos, ir.OCONVNOP, p.Type, g)
				conv.SetTypecheck(1)
				g = conv
			}
			args = append(args, g)
			continue
		}
		args = append(args, fn.Type().Param(j).Nname.(*ir.Name))
		j++
	}
	var c *ir.CallExpr
	ir.WithPos(fn, func() {
		c = typecheck.Call(fn, pos, callee.Nname, args, callee.Type().IsVariadic()).(*ir.CallExpr)
		if len(results) == 0 {
			fn.Body.Append(c)
		} else {
			ret := ir.NewReturnStmt(pos, []ir.Node{c})
			fn.Body.Append(ret)
		}
		typecheck.Stmts(fn, fn.Body)
	})
	fn.Nname.Defn = fn

	sp.clones[key] = fn
	sp.isClone[fn] = true
	sp.todo = append(sp.todo, specTodo{fn, callee, c})
	return fn
}

func copyField(f *types.Field) *types.Field {
	nf := types.NewField(f.Pos, f.Sym, f.Type)
	nf.SetIsDDD(f.IsDDD())
	return nf
}

// finish inlines the callee into t.clone, inlines and redirects the calls
// that result, and adds the clone to the package.
func (sp *specializer) finish(t specTodo) {
	fn := t.clone
	ir.WithPos(fn, func() {
		s := &inlClosureState{profile: sp.profile, fn: fn, callSites: make(map[*ir.ParenExpr]bool), useCounts: make(map[*ir.Func]int)}
		s.parenthesize()
		i := slices.IndexFunc(s.parens, func(p *ir.ParenExpr) bool { return p.X == t.call })
		if i < 0 {
			base.FatalfAt(t.call.Pos(), "missing call to %v in %v", t.callee, fn)
		}
		p := s.parens[i]
		inlCall := inline.InlineCallAnyCost(fn, t.call, t.callee, sp.profile)
		p.X = inlCall
		ir.EditChildren(inlCall, s.mark)
		s.bigCaller = inline.IsBigFunc(fn)
		s.fixpoint()
		sp.redirect(s)
		directCalls(s)
		s.unparenthesize()
	})
	typecheck.Target.Funcs = append(typecheck.Target.Funcs, fn)
}

// directCalls makes the calls of s.fn through a variable that always
// holds a declared function direct calls of that function.
func directCalls(s *inlClosureState) {
	for _, p := range s.parens {
		call, ok := p.X.(*ir.CallExpr)
		if !ok || call.Op() != ir.OCALLFUNC || call.Fun.Op() != ir.ONAME {
			continue
		}
		if name := call.Fun.(*ir.Name); name.Class == ir.PFUNC {
			continue
		}
		v, ok := ir.StaticValue(call.Fun).(*ir.Name)
		if !ok || v.Class != ir.PFUNC || v.Type().Recv() != nil {
			continue
		}
		if !sameResults(v.Type(), call.Fun.Type()) {
			if v.Type().NumResults() != 1 {
				continue
			}
			call.Reshape = true
		}
		call.Fun = v
	}
}

func sameResults(t1, t2 *types.Type) bool {
	r1, r2 := t1.Results(), t2.Results()
	if len(r1) != len(r2) {
		return false
	}
	for i := range r1 {
		if !types.IdenticalStrict(r1[i].Type, r2[i].Type) {
			return false
		}
	}
	return true
}
