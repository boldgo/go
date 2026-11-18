// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// What an initializer run at startup can write: the state of the packages
// whose globals the functions it can call refer to, and the state that
// state points into. The functions are those its code calls, and those it
// hands to the runtime, which may call them later. A function the
// initializer only stores is called by whoever loads it, and is part of
// what that code can write.
//
// A call of a function value calls what the code passes or stores there,
// or what the state holds there at build time if no initializer run at
// startup before can change it; one the analysis cannot follow calls any
// function of its signature whose address the program takes. A method
// call calls the methods of the types the code converts to interfaces, of
// those the state it reaches holds, and of those of the initializers run
// at startup before.

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"strings"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

type effects struct {
	prog    *ssa.Program
	methods map[string][]*ssa.Function
	invoke  typeutil.Map // interface → map[string][]*ssa.Function
	atCall  map[*ssa.CallCommon][]*ssa.Function
	// uses memoizes useOf; params, readOnlyParam: 1 if only read, 2 if
	// not, 3 while being decided.
	uses   map[useKey]globalUse
	params map[*ssa.Parameter]int8
}

func newEffects(prog *ssa.Program) *effects {
	e := &effects{prog: prog, methods: map[string][]*ssa.Function{}, atCall: map[*ssa.CallCommon][]*ssa.Function{}, uses: map[useKey]globalUse{}, params: map[*ssa.Parameter]int8{}}
	for fn := range allFunctions(prog) {
		if recv := fn.Signature.Recv(); recv != nil && (fn.TypeParams().Len() == 0 || len(fn.TypeArgs()) > 0) {
			e.methods[fn.Name()] = append(e.methods[fn.Name()], fn)
		}
	}
	return e
}

// implementers returns the methods named name of the types that have the
// methods of interface t.
// readOnly reports whether instr, a use of v, which points to state or
// is loaded from it, only reads what v reaches: it loads from it, indexes,
// measures or compares it, or passes it where it is only read.
func (e *effects) readOnly(instr ssa.Instruction, v ssa.Value, seen map[ssa.Value]bool) bool {
	switch in := instr.(type) {
	case *ssa.UnOp:
		return in.Op == token.MUL && e.readOnlyValue(in, seen)
	case *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Field, *ssa.Index, *ssa.Slice, *ssa.Lookup, *ssa.Phi, *ssa.Extract:
		return e.readOnlyValue(in.(ssa.Value), seen)
	case *ssa.Range:
		return e.readOnlyValue(in, seen)
	case *ssa.Next:
		return e.readOnlyValue(in, seen)
	case *ssa.BinOp, *ssa.DebugRef:
		return true
	case *ssa.Call:
		cc := &in.Call
		if b, ok := cc.Value.(*ssa.Builtin); ok {
			return b.Name() == "len" || b.Name() == "cap"
		}
		fn := cc.StaticCallee()
		if fn == nil || cc.Value == v {
			return false
		}
		for k, a := range cc.Args {
			if a == v && (k >= len(fn.Params) || !e.readOnlyParam(fn.Params[k])) {
				return false
			}
		}
		return e.readOnlyValue(in, seen)
	}
	return false
}

// readOnlyValue reports whether the uses of x, which can reach state, only
// read it. A use seen already is being checked.
func (e *effects) readOnlyValue(x ssa.Value, seen map[ssa.Value]bool) bool {
	if seen[x] || !hasPointers(x.Type()) {
		return true
	}
	seen[x] = true
	for _, u := range *x.Referrers() {
		if !e.readOnly(u, x, seen) {
			return false
		}
	}
	return true
}

// readOnlyParam reports whether the code of p's function only reads what p
// reaches.
func (e *effects) readOnlyParam(p *ssa.Parameter) bool {
	switch e.params[p] {
	case 1:
		return true
	case 2, 3:
		return false
	}
	e.params[p] = 3
	ok := len(p.Parent().Blocks) > 0 && e.readOnlyValue(p, map[ssa.Value]bool{})
	e.params[p] = 2
	if ok {
		e.params[p] = 1
	}
	return ok
}

// hasPointers reports whether a value of type t can point to state.
func hasPointers(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Struct:
		for i := range u.NumFields() {
			if hasPointers(u.Field(i).Type()) {
				return true
			}
		}
		return false
	case *types.Array:
		return hasPointers(u.Elem())
	case *types.Tuple:
		for i := range u.Len() {
			if hasPointers(u.At(i).Type()) {
				return true
			}
		}
		return false
	}
	return true
}

func (e *effects) implementers(t types.Type, name string) []*ssa.Function {
	byName, _ := e.invoke.At(t).(map[string][]*ssa.Function)
	if byName == nil {
		byName = map[string][]*ssa.Function{}
		e.invoke.Set(t, byName)
	}
	if l, ok := byName[name]; ok {
		return l
	}
	it := t.Underlying().(*types.Interface)
	var l []*ssa.Function
	for _, fn := range e.methods[name] {
		if types.Implements(fn.Signature.Recv().Type(), it) {
			l = append(l, fn)
		}
	}
	byName[name] = l
	return l
}

// exported returns the exported methods of type t, which reflection can
// call.
func (e *effects) exported(t types.Type) []*ssa.Function {
	if types.IsInterface(t) {
		return nil
	}
	var out []*ssa.Function
	mset := e.prog.MethodSets.MethodSet(t)
	for sel := range mset.Methods() {
		if m := sel.Obj().(*types.Func); m.Exported() && m.Signature().TypeParams() == nil {
			if fn := e.prog.MethodValue(sel); fn != nil {
				out = append(out, fn)
			}
		}
	}
	return out
}

// A callee is a function; for a closure of the state, env is the closure,
// whose free variables hold what it holds.
type callee struct {
	fn  *ssa.Function
	env *closure
}

// An fset is the functions a func value can be.
type fset struct {
	unknown bool
	fns     map[callee]bool
}

func one(fn *ssa.Function) *fset { return &fset{fns: map[callee]bool{{fn, nil}: true}} }

var unknownFuncs = &fset{unknown: true}

func (s *fset) merge(t *fset) {
	if t == nil {
		return
	}
	s.unknown = s.unknown || t.unknown
	for f := range t.fns {
		s.fns[f] = true
	}
}

// A location is a cell of the census's state, an allocation of the code,
// or a field of either, which fieldLoc is; k -1 is any element.
type fieldLoc struct {
	base any
	k    int
}

// A pset is the locations a pointer can be.
type pset struct {
	unknown bool
	locs    map[any]bool
}

type result struct {
	fn *ssa.Function
	k  int
}

type effectRun struct {
	c    *Census
	own  *ssa.Package
	list []callee
	seen map[callee]bool
	// ctx is the closure of the state whose code scan reads, if any.
	ctx *closure
	// anyArgs holds the functions called with arguments, or for
	// closures free variables, the analysis does not know.
	anyArgs map[*ssa.Function]bool
	// sets holds the func values of parameters, free variables,
	// locations and results.
	sets map[any]*fset
	// ptrs holds what parameters and free variables that are pointers
	// point to.
	ptrs map[ssa.Value]*pset
	// taint holds the locations of func values the analysis does not
	// follow; wild, the types of those that went through a pointer it does
	// not follow, which only a location of the type can hold.
	taint  map[any]bool
	wild   typeutil.Map
	wildAt string
	inst   map[*closure]bool
	// gcells holds the cells of the globals the code refers to;
	// pointees, the cells the state it reaches points to. A global that
	// the code only loads from and nothing points to is out of reach of
	// stores through pointers the analysis does not follow.
	gcells   map[*ssa.Global][]*value
	cellOf   map[*value]*ssa.Global
	pointees map[*value]bool
	// types holds the dynamic types the code can meet in interfaces:
	// those it makes, those in the state it reaches, and those of the
	// code of prior; with refl, as reflection makes interfaces of what
	// values of those types hold, the types they are made of. named
	// holds those that are named types or pointers to them, not
	// instances, by declaration, which is how they are identical.
	types typeutil.Map
	named map[namedKey]bool
	// invokes holds the methods an interface call can reach, as of
	// the number of types.
	invokes map[*ssa.CallCommon]invokeSet
	refl    bool
	// reflCall is set if reflection can call what values hold; done
	// holds the types whose methods and functions the analysis added.
	reflCall bool
	reflAt   *callee
	done     typeutil.Map
	// names holds the names of the methods code looks up by reflection,
	// unless anyMethod, as it looks some up by index or computed name.
	names     map[string]bool
	anyMethod bool
	methodAt  string
	// funcs holds, by signature, the func values the code makes and the
	// state it reaches holds, which are all a func value can be; wants and
	// priorWants hold the signatures of the calls of func values the
	// analysis does not know, which can call any of them.
	funcs      typeutil.Map
	funcSeen   map[callee]bool
	wants      typeutil.Map
	priorWants typeutil.Map
	// parent holds the function that added each function, for reports.
	parent  map[callee]callee
	cur     callee
	anyAt   []string
	walked  map[*value]bool
	touched map[int32]bool
	// globals are the globals whose address the code lets out, which it
	// may write with what they reach; sglobals, those it stores to;
	// rglobals, those it loads pointers from that it may write through.
	globals  []*ssa.Global
	sglobals []*ssa.Global
	rglobals []*ssa.Global
	gwrite   map[*ssa.Global]bool
	gstore   map[*ssa.Global]bool
	// rimpure holds the globals in rglobals: those the code loads
	// pointers from that it may write through.
	rimpure map[*ssa.Global]bool
	// gesc holds the globals whose address the code lets out, which a
	// store through a pointer the analysis does not follow can reach.
	gesc    map[*ssa.Global]bool
	changed bool
	passes  int
	// prior holds the code of the initializers run at startup before
	// this one that can write state it loads func values from, which the
	// analysis follows for the values it stores, as it is not of the reach;
	// pre is set while scan reads it.
	pre       bool
	prior     []callee
	priorSeen map[callee]bool
	priorRefl bool
	priorDone typeutil.Map
	priorWhy  []string
	touchWhy  []string
}

// reachInfo is what effectReach finds.
type reachInfo struct {
	pkgs                        map[int32]bool
	globals, sglobals, rglobals []*ssa.Global
}

// effectReach returns what the initializer of package idx, run at startup,
// can write: the packages whose whole state it can, and the globals from
// which it reaches the rest: those it may write, and those it only loads
// from, which it reaches beyond. If fns is not nil, they are the only
// initializers of the package run at startup, after the image holds its
// state, which they may write only in part.
func (c *Census) effectReach(idx int32, fns []*ssa.Function) reachInfo {
	pkg := c.pkgs[idx]
	if c.effects == nil {
		c.effects = newEffects(c.i.prog)
	}
	r := &effectRun{
		c: c, own: pkg,
		seen:     map[callee]bool{},
		anyArgs:  map[*ssa.Function]bool{},
		sets:     map[any]*fset{},
		ptrs:     map[ssa.Value]*pset{},
		taint:    map[any]bool{},
		inst:     map[*closure]bool{},
		gcells:   map[*ssa.Global][]*value{},
		cellOf:   map[*value]*ssa.Global{},
		pointees: map[*value]bool{},
		parent:   map[callee]callee{},
		walked:   map[*value]bool{},
		touched:  map[int32]bool{},
		gwrite:   map[*ssa.Global]bool{},
		gstore:   map[*ssa.Global]bool{},
		rimpure:  map[*ssa.Global]bool{},

		names:     map[string]bool{},
		named:     map[namedKey]bool{},
		invokes:   map[*ssa.CallCommon]invokeSet{},
		funcSeen:  map[callee]bool{},
		priorSeen: map[callee]bool{},
		gesc:      map[*ssa.Global]bool{},
	}
	if fns == nil {
		r.touched[idx] = true
	}
	if !c.extern(pkg.Pkg.Path()) {
		if fns == nil {
			if init := pkg.Func("init"); init != nil {
				fns = []*ssa.Function{init}
			}
		}
		for _, fn := range fns {
			r.add(fn, false)
		}
		for r.changed = true; r.changed; {
			r.changed = false
			r.passes++
			for k := 0; k < len(r.list); k++ {
				r.scan(r.list[k])
			}
			r.pre = true
			for k := 0; k < len(r.prior); k++ {
				r.scan(r.prior[k])
			}
			if r.priorRefl {
				r.callable(&r.priorDone)
			}
			r.pre = false
			if r.reflCall {
				r.callable(&r.done)
			}
		}
	}
	if whyReach {
		fmt.Fprintf(os.Stderr, "reach %s: %d functions, %d prior, %d types, %d passes, refl %v, wild %q\n", pkg.Pkg.Path(), len(r.list), len(r.prior), r.types.Len(), r.passes, r.refl, r.wildAt)
		if r.reflAt != nil {
			fmt.Fprintf(os.Stderr, "\treflection call via %s; %d names\n", r.chain(*r.reflAt, 30), len(r.names))
			if r.anyMethod {
				fmt.Fprintf(os.Stderr, "\tany method via %s\n", r.methodAt)
			}
		}
		for _, a := range r.anyAt {
			fmt.Fprintf(os.Stderr, "\tany function via %s\n", a)
		}
		for _, a := range r.priorWhy {
			fmt.Fprintf(os.Stderr, "\tprior %s\n", a)
		}
		for _, a := range r.touchWhy {
			fmt.Fprintf(os.Stderr, "\ttouches %s\n", a)
		}
	}
	return reachInfo{r.touched, r.globals, r.sglobals, r.rglobals}
}

// chain describes how the analysis came to c.
func (r *effectRun) chain(c callee, n int) string {
	var chain []string
	for f := c; f.fn != nil && len(chain) < n; f = r.parent[f] {
		chain = append(chain, f.fn.String())
	}
	return strings.Join(chain, " <- ")
}

// globalUse is how an instruction uses a global's storage: whether it
// stores to it, lets its address out, or loads pointers from it that the
// code may write through.
type globalUse struct{ store, esc, impure bool }

type useKey struct {
	instr ssa.Instruction
	g     *ssa.Global
}

func (e *effects) useOf(instr ssa.Instruction, g *ssa.Global) globalUse {
	k := useKey{instr, g}
	u, ok := e.uses[k]
	if !ok {
		e.classify(instr, g, &u)
		e.uses[k] = u
	}
	return u
}

// classify records in u how instr uses address v, within a global's
// storage.
func (e *effects) classify(instr ssa.Instruction, v ssa.Value, u *globalUse) {
	switch in := instr.(type) {
	case *ssa.UnOp:
		if in.Op != token.MUL {
			u.esc = true
		} else if !e.readOnlyValue(in, map[ssa.Value]bool{}) {
			u.impure = true
		}
	case *ssa.Store:
		if in.Val == v {
			u.esc = true
		} else {
			u.store = true
		}
	case *ssa.FieldAddr, *ssa.IndexAddr:
		for _, r := range *in.(ssa.Value).Referrers() {
			e.classify(r, in.(ssa.Value), u)
		}
	case *ssa.DebugRef:
	default:
		u.esc = true
	}
}

func (r *effectRun) touch(p *ssa.Package) {
	if p != nil && !r.pre && !r.touched[r.c.index[p]] {
		r.touched[r.c.index[p]] = true
		if whyReach {
			r.touchWhy = append(r.touchWhy, fmt.Sprintf("%s via %s", p.Pkg.Path(), r.chain(r.cur, 3)))
		}
	}
}

var whyReach = os.Getenv("INITIMAGE_REACH") != ""

func (r *effectRun) add(fn *ssa.Function, anyArgs bool) { r.addc(callee{fn, nil}, anyArgs) }

func (r *effectRun) addc(c callee, anyArgs bool) {
	fn := c.fn
	if fn.Synthetic == "package initializer" && fn.Pkg != r.own {
		return
	}
	if anyArgs && !r.anyArgs[fn] {
		if whyFn != "" && strings.HasPrefix(fn.String(), whyFn) {
			fmt.Fprintf(os.Stderr, "why %s: any args (env %v, pre %v) via %s\n", fn, c.env != nil, r.pre, r.chain(r.cur, 10))
		}
		r.anyArgs[fn] = true
		r.changed = true
	}
	seen, list := r.seen, &r.list
	if r.pre {
		seen, list = r.priorSeen, &r.prior
	}
	if !seen[c] {
		seen[c] = true
		if _, ok := r.parent[c]; !ok {
			r.parent[c] = r.cur
		}
		*list = append(*list, c)
		r.changed = true
	}
}

type namedKey struct {
	obj *types.TypeName
	ptr bool
}

type invokeSet struct {
	types int
	fns   []*ssa.Function
}

// keyOf returns t's key in named, if it has one.
func keyOf(t types.Type) (namedKey, bool) {
	ptr := false
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t, ptr = p.Elem(), true
	}
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || n.TypeArgs().Len() > 0 {
		return namedKey{}, false
	}
	return namedKey{n.Obj(), ptr}, true
}

func (r *effectRun) hasType(t types.Type) bool {
	if k, ok := keyOf(t); ok {
		return r.named[k]
	}
	return r.types.At(t) != nil
}

func (r *effectRun) addType(t types.Type) {
	if r.hasType(t) {
		return
	}
	r.types.Set(t, true)
	if k, ok := keyOf(t); ok {
		r.named[k] = true
	}
	r.changed = true
	if r.refl {
		r.parts(t)
	}
}

// parts adds the types a value of type t is made of, and pointers to its
// named ones, which reflection can make interfaces of.
func (r *effectRun) parts(t types.Type) {
	if _, ok := types.Unalias(t).(*types.Named); ok {
		r.addType(types.NewPointer(t))
	}
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		r.addType(u.Elem())
	case *types.Slice:
		r.addType(u.Elem())
	case *types.Array:
		r.addType(u.Elem())
	case *types.Map:
		r.addType(u.Key())
		r.addType(u.Elem())
	case *types.Chan:
		r.addType(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			r.addType(u.Field(i).Type())
		}
	}
}

func (r *effectRun) reflection() {
	if r.refl {
		return
	}
	r.refl = true
	r.changed = true
	var all []types.Type
	r.types.Iterate(func(t types.Type, _ any) { all = append(all, t) })
	for _, t := range all {
		r.parts(t)
	}
}

func (r *effectRun) flow(to any, from *fset) {
	if from == nil || (!from.unknown && len(from.fns) == 0) {
		return
	}
	s := r.sets[to]
	if s == nil {
		s = &fset{fns: map[callee]bool{}}
		r.sets[to] = s
	}
	if from.unknown && !s.unknown {
		s.unknown = true
		r.changed = true
	}
	for f := range from.fns {
		if !s.fns[f] {
			s.fns[f] = true
			r.changed = true
		}
	}
}

func (r *effectRun) point(fv ssa.Value, locs map[any]bool, ok bool) {
	p := r.ptrs[fv]
	if p == nil {
		p = &pset{locs: map[any]bool{}}
		r.ptrs[fv] = p
	}
	if !ok && !p.unknown {
		p.unknown = true
		r.changed = true
	}
	for l := range locs {
		if !p.locs[l] {
			p.locs[l] = true
			r.changed = true
		}
	}
}

func (r *effectRun) setWild(fn *ssa.Function, t types.Type) {
	switch u := t.Underlying().(type) {
	case *types.Signature:
		if r.wild.At(u) == nil {
			r.wild.Set(u, true)
			r.changed = true
			if r.wildAt == "" {
				r.wildAt = fn.String()
			}
		}
	case *types.Struct:
		for i := range u.NumFields() {
			r.setWild(fn, u.Field(i).Type())
		}
	case *types.Array:
		r.setWild(fn, u.Elem())
	}
}

func isFunc(t types.Type) bool {
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

func isPointer(t types.Type) bool {
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

// containsFunc reports whether a value of type t holds func values in
// its own storage.
func containsFunc(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Signature:
		return true
	case *types.Struct:
		for i := range u.NumFields() {
			if containsFunc(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Array:
		return containsFunc(u.Elem())
	}
	return false
}

// resolve returns the functions func value v can be.
func (r *effectRun) resolve(v ssa.Value, seen map[ssa.Value]bool) *fset {
	switch v := v.(type) {
	case *ssa.Function:
		return one(v)
	case *ssa.MakeClosure:
		return one(v.Fn.(*ssa.Function))
	case *ssa.Parameter:
		if r.anyArgs[v.Parent()] {
			return unknownFuncs
		}
		return r.sets[v]
	case *ssa.FreeVar:
		if e, ok := r.envOf(v); ok {
			return r.concrete(e)
		}
		if r.anyArgs[v.Parent()] {
			return unknownFuncs
		}
		return r.sets[v]
	case *ssa.ChangeType:
		return r.resolve(v.X, seen)
	case *ssa.Const:
		return nil
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return r.load(v.X)
		}
	case *ssa.Field, *ssa.Index:
		if locs, ok := r.addrOf(v, seen); ok {
			return r.loadFrom(locs, v.Type())
		}
	case *ssa.Call:
		return r.results(&v.Call, 0, seen)
	case *ssa.Extract:
		if c, ok := v.Tuple.(*ssa.Call); ok {
			return r.results(&c.Call, v.Index, seen)
		}
	case *ssa.Phi:
		if seen == nil {
			seen = map[ssa.Value]bool{}
		}
		if seen[v] {
			return nil
		}
		seen[v] = true
		out := &fset{fns: map[callee]bool{}}
		for _, e := range v.Edges {
			out.merge(r.resolve(e, seen))
		}
		return out
	}
	return unknownFuncs
}

// results returns the functions result k of call cc can be.
func (r *effectRun) results(cc *ssa.CallCommon, k int, seen map[ssa.Value]bool) *fset {
	if cc.IsInvoke() {
		return unknownFuncs
	}
	if seen == nil {
		seen = map[ssa.Value]bool{}
	}
	if seen[cc.Value] {
		// A call of what it returns: what it returns is not known.
		return unknownFuncs
	}
	seen[cc.Value] = true
	targets := r.targets(cc, seen)
	if targets == nil || targets.unknown {
		return unknownFuncs
	}
	out := &fset{fns: map[callee]bool{}}
	for f := range targets.fns {
		if r.outside(f.fn) {
			return unknownFuncs
		}
		out.merge(r.sets[result{f.fn, k}])
	}
	return out
}

// targets returns the functions a call that is not a method call calls.
func (r *effectRun) targets(cc *ssa.CallCommon, seen map[ssa.Value]bool) *fset {
	switch f := cc.Value.(type) {
	case *ssa.Function:
		return one(f)
	case *ssa.MakeClosure:
		return one(f.Fn.(*ssa.Function))
	}
	return r.resolve(cc.Value, seen)
}

// envOf returns what free variable fv holds in the closure of the state
// whose code scan reads.
func (r *effectRun) envOf(fv *ssa.FreeVar) (value, bool) {
	if r.ctx == nil || fv.Parent() != r.ctx.Fn {
		return nil, false
	}
	for k, f := range r.ctx.Fn.FreeVars {
		if f == fv {
			return r.ctx.Env[k], true
		}
	}
	return nil, false
}

// ptrsOf returns the locations pointer v can be, and false if it
// cannot tell.
func (r *effectRun) ptrsOf(v ssa.Value) (map[any]bool, bool) {
	switch v := v.(type) {
	case *ssa.Global:
		return map[any]bool{r.c.i.globals[v]: true}, true
	case *ssa.Alloc:
		return map[any]bool{v: true}, true
	case *ssa.Parameter:
		if r.anyArgs[v.Parent()] {
			return nil, false
		}
		p := r.ptrs[v]
		if p == nil {
			return nil, true
		}
		return p.locs, !p.unknown
	case *ssa.FreeVar:
		if e, ok := r.envOf(v); ok {
			if c, ok := e.(*value); ok && c != nil {
				return map[any]bool{c: true}, true
			}
			return nil, false
		}
		if r.anyArgs[v.Parent()] {
			r.why("free variable %s: any args", v.Name())
			return nil, false
		}
		p := r.ptrs[v]
		if p == nil {
			return nil, true
		}
		if p.unknown {
			r.why("free variable %s points anywhere", v.Name())
		}
		return p.locs, !p.unknown
	case *ssa.FieldAddr, *ssa.IndexAddr:
		var x ssa.Value
		k := -1
		if fa, ok := v.(*ssa.FieldAddr); ok {
			x, k = fa.X, fa.Field
		} else {
			x = v.(*ssa.IndexAddr).X
			if !isPointer(x.Type()) {
				return nil, false
			}
		}
		base, ok := r.ptrsOf(x)
		if !ok {
			return nil, false
		}
		return fields(base, k)
	}
	return nil, false
}

// fields returns the locations of field k, or if k < 0 of the elements,
// of the values at locs.
func fields(locs map[any]bool, k int) (map[any]bool, bool) {
	out := map[any]bool{}
	for b := range locs {
		c, ok := b.(*value)
		if !ok {
			out[fieldLoc{b, k}] = true
			continue
		}
		var elems []value
		switch x := (*c).(type) {
		case structure:
			elems = x
		case array:
			elems = x
		default:
			return nil, false
		}
		if k >= 0 {
			if k >= len(elems) {
				return nil, false
			}
			out[&elems[k]] = true
			continue
		}
		for e := range elems {
			out[&elems[e]] = true
		}
	}
	return out, true
}

// addrOf returns the locations whose content value v, of a type that
// holds func values in its own storage, is: those it was loaded from, or
// the parameter, free variable or result it is.
func (r *effectRun) addrOf(v ssa.Value, seen map[ssa.Value]bool) (map[any]bool, bool) {
	switch v := v.(type) {
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return r.ptrsOf(v.X)
		}
	case *ssa.Field:
		if base, ok := r.addrOf(v.X, seen); ok {
			return fields(base, v.Field)
		}
	case *ssa.Index:
		if _, ok := v.X.Type().Underlying().(*types.Array); ok {
			if base, ok := r.addrOf(v.X, seen); ok {
				return fields(base, -1)
			}
		}
	case *ssa.Const:
		return nil, true
	case *ssa.Parameter:
		if !r.anyArgs[v.Parent()] {
			return map[any]bool{v: true}, true
		}
	case *ssa.FreeVar:
		if r.ctx == nil && !r.anyArgs[v.Parent()] {
			return map[any]bool{v: true}, true
		}
	case *ssa.Call:
		return r.resultLocs(&v.Call, 0, seen)
	case *ssa.Extract:
		if c, ok := v.Tuple.(*ssa.Call); ok {
			return r.resultLocs(&c.Call, v.Index, seen)
		}
	case *ssa.Phi:
		if seen == nil {
			seen = map[ssa.Value]bool{}
		}
		out := map[any]bool{}
		if seen[v] {
			return out, true
		}
		seen[v] = true
		for _, e := range v.Edges {
			locs, ok := r.addrOf(e, seen)
			if !ok {
				return nil, false
			}
			for l := range locs {
				out[l] = true
			}
		}
		return out, true
	}
	return nil, false
}

// resultLocs returns the locations of result k of call cc.
func (r *effectRun) resultLocs(cc *ssa.CallCommon, k int, seen map[ssa.Value]bool) (map[any]bool, bool) {
	if cc.IsInvoke() {
		return nil, false
	}
	if seen == nil {
		seen = map[ssa.Value]bool{}
	}
	if seen[cc.Value] {
		return nil, false
	}
	seen[cc.Value] = true
	targets := r.targets(cc, seen)
	if targets == nil || targets.unknown {
		return nil, false
	}
	out := map[any]bool{}
	for f := range targets.fns {
		if r.outside(f.fn) {
			return nil, false
		}
		out[result{f.fn, k}] = true
	}
	return out, true
}

// copyValue follows the func values that storing v, of type t, in the
// locations dst copies.
func (r *effectRun) copyValue(dst map[any]bool, v ssa.Value, t types.Type) {
	if src, ok := r.addrOf(v, nil); ok {
		r.copyFuncs(dst, src, t)
		return
	}
	for l := range dst {
		r.taintLoc(l)
	}
}

// copyFuncs follows the func values a copy of a value of type t from src
// to dst copies.
func (r *effectRun) copyFuncs(dst, src map[any]bool, t types.Type) {
	switch u := t.Underlying().(type) {
	case *types.Signature:
		s := r.loadFrom(src, t)
		for l := range dst {
			r.flow(l, s)
		}
	case *types.Struct:
		for i := range u.NumFields() {
			ft := u.Field(i).Type()
			if !containsFunc(ft) {
				continue
			}
			d, ok := fields(dst, i)
			s, ok2 := fields(src, i)
			if !ok || !ok2 {
				for l := range dst {
					r.taintLoc(l)
				}
				return
			}
			r.copyFuncs(d, s, ft)
		}
	case *types.Array:
		d, ok := fields(dst, -1)
		s, ok2 := fields(src, -1)
		if !ok || !ok2 {
			for l := range dst {
				r.taintLoc(l)
			}
			return
		}
		r.copyFuncs(d, s, u.Elem())
	}
}

// load returns the functions a load from pointer x can give.
func (r *effectRun) load(x ssa.Value) *fset {
	locs, ok := r.ptrsOf(x)
	if !ok {
		r.why("pointer %s not known", x)
		return unknownFuncs
	}
	return r.loadFrom(locs, x.Type().Underlying().(*types.Pointer).Elem())
}

// loadFrom returns the functions a func value of type t loaded from one of
// locs can be.
func (r *effectRun) loadFrom(locs map[any]bool, t types.Type) *fset {
	wild := r.wild.At(t.Underlying()) != nil
	out := &fset{fns: map[callee]bool{}}
	for l := range locs {
		if r.tainted(l) || wild && !r.sheltered(l) {
			r.why("location %T tainted %v, wild %v", l, r.tainted(l), wild)
			return unknownFuncs
		}
		out.merge(r.sets[l])
		if c, ok := l.(*value); ok {
			if !r.trusted(c) && !r.writers(c) {
				r.why("cell owner %x", cs.owner[c].o)
				return unknownFuncs
			}
			out.merge(r.concrete(*c))
		}
	}
	return out
}

var whyFn = os.Getenv("INITIMAGE_WHY")

func (r *effectRun) why(format string, args ...any) {
	if whyFn != "" && r.cur.fn != nil && strings.HasPrefix(r.cur.fn.String(), whyFn) {
		fmt.Fprintf(os.Stderr, "why %s (pre %v, ctx %v): %s\n", r.cur.fn, r.pre, r.ctx != nil, fmt.Sprintf(format, args...))
	}
}

// sheltered reports whether no pointer the analysis does not follow can
// point to location l.
func (r *effectRun) sheltered(l any) bool {
	c, ok := l.(*value)
	if !ok {
		return false
	}
	g := r.cellOf[c]
	if g == nil || r.gesc[g] {
		return false
	}
	for _, c := range r.gcells[g] {
		if r.pointees[c] {
			return false
		}
	}
	return true
}

func (r *effectRun) tainted(l any) bool {
	for {
		if r.taint[l] {
			return true
		}
		f, ok := l.(fieldLoc)
		if !ok {
			return false
		}
		if r.taint[fieldLoc{f.base, -1}] {
			return true
		}
		l = f.base
	}
}

func (r *effectRun) taintLoc(l any) {
	if r.taint[l] {
		return
	}
	r.taint[l] = true
	r.changed = true
	if c, ok := l.(*value); ok {
		switch x := (*c).(type) {
		case structure:
			for k := range x {
				r.taintLoc(&x[k])
			}
		case array:
			for k := range x {
				r.taintLoc(&x[k])
			}
		}
	}
}

// trusted reports whether cell holds at startup, when the initializer
// runs, what it holds now.
func (r *effectRun) trusted(c *value) bool {
	o, ok := cs.ownerOf(c)
	if !ok || o&ownFailed != 0 {
		return false
	}
	seq := cs.seq[o>>ownShift]
	for n, f := range cs.failed {
		if f.pkg == r.own || !f.after(seq) {
			continue
		}
		if f.reach[o>>ownShift] || cs.reaches(n, c) {
			return false
		}
	}
	return true
}

// writers adds to prior the initializers run at startup before this one
// that can write cell, and reports whether the analysis can follow them.
func (r *effectRun) writers(c *value) bool {
	o, ok := cs.ownerOf(c)
	if !ok || o&ownExtern != 0 {
		return false
	}
	p := r.c.pkgs[o>>ownShift]
	if o&ownFailed != 0 && p != r.own && !r.before(p, c) {
		return false
	}
	seq := cs.seq[o>>ownShift]
	for n, f := range cs.failed {
		if f.pkg == r.own || !f.after(seq) {
			continue
		}
		if (f.reach[o>>ownShift] || cs.reaches(n, c)) && !r.before(f.pkg, c) {
			return false
		}
	}
	return true
}

func (r *effectRun) before(p *ssa.Package, cell *value) bool {
	if r.c.extern(p.Pkg.Path()) {
		return false
	}
	init := p.Func("init")
	if init == nil {
		return true
	}
	c := callee{init, nil}
	if !r.priorSeen[c] {
		if g := r.cellOf[cell]; g != nil {
			r.priorWhy = append(r.priorWhy, fmt.Sprintf("%s for %s in %s", p.Pkg.Path(), g, r.chain(r.cur, 4)))
		} else {
			r.priorWhy = append(r.priorWhy, fmt.Sprintf("%s for %s state in %s", p.Pkg.Path(), r.c.pkgs[cs.owner[cell].o>>ownShift].Pkg.Path(), r.chain(r.cur, 4)))
		}
		r.priorSeen[c] = true
		r.prior = append(r.prior, c)
		r.changed = true
	}
	return true
}

// ifaceWriters adds to prior the initializers run at startup before this
// one that can write the interfaces in cell, whose dynamic types the code
// can meet.
func (r *effectRun) ifaceWriters(c *value) {
	switch x := (*c).(type) {
	case iface:
		if !r.trusted(c) {
			r.writers(c)
		}
	case structure:
		for k := range x {
			r.ifaceWriters(&x[k])
		}
	case array:
		for k := range x {
			r.ifaceWriters(&x[k])
		}
	}
}

// concrete returns the functions func value v of the state is.
func (r *effectRun) concrete(v value) *fset {
	switch v := v.(type) {
	case nil:
		return nil
	case *ssa.Function:
		if v == nil {
			return nil
		}
		r.funcVal(callee{v, nil})
		return one(v)
	case *closure:
		if v == nil {
			return nil
		}
		r.funcVal(callee{v.Fn, v})
		if !r.inst[v] {
			r.inst[v] = true
			r.changed = true
			for _, e := range v.Env {
				r.walkTypes(e)
			}
		}
		return &fset{fns: map[callee]bool{{v.Fn, v}: true}}
	}
	return unknownFuncs
}

// walkTypes adds the dynamic types of the interfaces in the state that
// v reaches.
func (r *effectRun) walkTypes(v value) {
	work := []value{v}
	maps := map[any]bool{}
	for len(work) > 0 {
		v := work[len(work)-1]
		work = work[:len(work)-1]
		switch v := v.(type) {
		case *value:
			if v == nil {
				break
			}
			r.pointees[v] = true
			if !r.walked[v] {
				r.walked[v] = true
				r.ifaceWriters(v)
				work = append(work, *v)
			}
		case structure:
			work = append(work, v...)
			if t := syncEntries(v); t != nil {
				work = append(work, t.h)
			}
		case array:
			work = append(work, v...)
		case []value:
			v = v[:cap(v)]
			for k := range v {
				r.pointees[&v[k]] = true
			}
			work = append(work, v...)
		case iface:
			if v.t != nil {
				r.addType(v.t)
			}
			work = append(work, v.v)
		case *closure:
			if v != nil {
				r.funcVal(callee{v.Fn, v})
				work = append(work, v.Env...)
			}
		case *ssa.Function:
			if v != nil {
				r.funcVal(callee{v, nil})
			}
		case uptr:
			if v.p != nil {
				work = append(work, v.p)
			}
		case map[value]value:
			if v != nil && !maps[mapPtr(v)] {
				maps[mapPtr(v)] = true
				for k, e := range v {
					work = append(work, k, e)
				}
			}
		case *hashmap:
			if v != nil && !maps[mapPtr(v)] {
				maps[mapPtr(v)] = true
				for _, e := range v.entries() {
					for ; e != nil; e = e.next {
						work = append(work, e.key, e.value)
					}
				}
			}
		}
	}
}

func (r *effectRun) call(c callee, args []ssa.Value) {
	fn := c.fn
	r.addc(c, false)
	if r.outside(fn) {
		for _, a := range args {
			r.handOver(a, nil)
		}
		return
	}
	for k, a := range args {
		if k >= len(fn.Params) {
			break
		}
		switch t := a.Type(); {
		case isFunc(t):
			r.flow(fn.Params[k], r.resolve(a, nil))
		case containsFunc(t):
			r.copyValue(map[any]bool{fn.Params[k]: true}, a, t)
		case isPointer(t):
			locs, ok := r.ptrsOf(a)
			r.point(fn.Params[k], locs, ok)
		}
	}
}

// outside reports whether fn is code the analysis does not follow: the
// runtime's, or code without a Go body.
func (r *effectRun) outside(fn *ssa.Function) bool {
	for range 4 {
		if fn.Pkg != nil && r.c.extern(fn.Pkg.Pkg.Path()) {
			return true
		}
		if len(fn.Blocks) > 0 {
			return false
		}
		t := r.c.LinkFuncs[fn]
		if t == nil {
			return true
		}
		fn = t
	}
	return true
}

// anyOf adds the functions of signature sig whose address the program
// takes.
func (r *effectRun) anyOf(sig types.Type) {
	sig = sig.Underlying()
	wants := &r.wants
	if r.pre {
		wants = &r.priorWants
	}
	if wants.At(sig) != nil {
		return
	}
	wants.Set(sig, true)
	l, _ := r.funcs.At(sig).([]callee)
	if len(r.anyAt) < 6 && r.cur.fn != nil {
		r.anyAt = append(r.anyAt, fmt.Sprintf("%s (%d of %s)", r.chain(r.cur, 8), len(l), sig))
	}
	for _, f := range l {
		r.addc(f, true)
	}
}

// funcVal records func value c, which the code makes or the state holds,
// and adds it where a call of a func value the analysis does not know can
// call it.
func (r *effectRun) funcVal(c callee) {
	if r.funcSeen[c] {
		return
	}
	r.funcSeen[c] = true
	sig := c.fn.Signature.Underlying()
	l, _ := r.funcs.At(sig).([]callee)
	r.funcs.Set(sig, append(l, c))
	pre := r.pre
	for _, w := range []struct {
		m   *typeutil.Map
		pre bool
	}{{&r.wants, false}, {&r.priorWants, true}} {
		if w.m.At(sig) != nil {
			r.pre = w.pre
			r.addc(c, true)
		}
	}
	r.pre = pre
}

// handOver adds the functions in v, which code outside the analysis
// receives and may call, as the runtime calls a timer's or a finalizer's.
func (r *effectRun) handOver(v ssa.Value, seen map[ssa.Value]bool) {
	switch v := v.(type) {
	case *ssa.MakeInterface:
		r.handOver(v.X, seen)
		return
	case *ssa.ChangeType:
		r.handOver(v.X, seen)
		return
	case *ssa.Phi:
		if seen == nil {
			seen = map[ssa.Value]bool{}
		}
		if !seen[v] {
			seen[v] = true
			for _, e := range v.Edges {
				r.handOver(e, seen)
			}
		}
		return
	}
	if !isFunc(v.Type()) {
		return
	}
	s := r.resolve(v, nil)
	if s == nil {
		return
	}
	if s.unknown {
		r.anyOf(v.Type().Underlying())
	}
	for f := range s.fns {
		r.addc(f, true)
	}
}

// callable adds what reflection can call: the exported methods of the
// types, and the functions of the func types, that values can hold.
func (r *effectRun) callable(done *typeutil.Map) {
	r.cur = callee{}
	var todo []types.Type
	r.types.Iterate(func(t types.Type, _ any) {
		if done.At(t) == nil {
			todo = append(todo, t)
		}
	})
	for _, t := range todo {
		done.Set(t, true)
		if isFunc(t) {
			r.anyOf(t)
			continue
		}
		for _, m := range r.c.effects.exported(t) {
			if r.anyMethod || r.names[m.Name()] {
				r.add(m, true)
			}
		}
	}
}

// lookup records the methods call cc, if it looks some up by reflection,
// can find.
func (r *effectRun) lookup(cc *ssa.CallCommon) {
	var name string
	var recv types.Type
	args := cc.Args
	switch f := cc.StaticCallee(); {
	case cc.IsInvoke():
		name, recv = cc.Method.Name(), cc.Value.Type()
	case f != nil && f.Signature.Recv() != nil:
		name, recv, args = f.Name(), f.Signature.Recv().Type(), args[1:]
	default:
		return
	}
	if name != "Method" && name != "MethodByName" || !ofReflect(recv) {
		return
	}
	if c, ok := args[0].(*ssa.Const); ok && name == "MethodByName" && c.Value != nil && c.Value.Kind() == constant.String {
		if n := constant.StringVal(c.Value); !r.names[n] {
			r.names[n] = true
			r.relook()
		}
		return
	}
	if !r.anyMethod {
		r.anyMethod = true
		r.methodAt = r.chain(r.cur, 12)
		r.relook()
	}
}

// relook has callable look at all types again.
func (r *effectRun) relook() {
	r.done = typeutil.Map{}
	r.priorDone = typeutil.Map{}
	r.changed = true
}

func ofReflect(t types.Type) bool {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "reflect"
}

// methods returns the methods a method call cc can call.
func (r *effectRun) methods(cc *ssa.CallCommon) []*ssa.Function {
	n := r.types.Len()
	if s, ok := r.invokes[cc]; ok && s.types == n {
		return s.fns
	}
	e := r.c.effects
	all, ok := e.atCall[cc]
	if !ok {
		all = e.implementers(cc.Value.Type(), cc.Method.Name())
		e.atCall[cc] = all
	}
	var out []*ssa.Function
	for _, m := range all {
		if r.hasType(m.Signature.Recv().Type()) {
			out = append(out, m)
		}
	}
	r.invokes[cc] = invokeSet{n, out}
	return out
}

func (r *effectRun) global(instr ssa.Instruction, g *ssa.Global) {
	c := r.c
	if _, ok := r.gcells[g]; !ok {
		cell := c.i.globals[g]
		r.gcells[g] = nil
		r.cellsOf(g, cell)
		r.ifaceWriters(cell)
		if !r.walked[cell] {
			r.walked[cell] = true
			r.walkTypes(*cell)
		}
	}
	u := c.effects.useOf(instr, g)
	if u.esc && !r.gesc[g] {
		r.gesc[g] = true
		r.changed = true
	}
	if r.pre {
		return
	}
	if c.linked[g] {
		for _, q := range c.Links[g.Pkg] {
			r.touch(q)
		}
	}
	if u.esc && !r.gwrite[g] {
		r.gwrite[g] = true
		r.globals = append(r.globals, g)
	}
	if u.store && !r.gstore[g] {
		r.gstore[g] = true
		r.sglobals = append(r.sglobals, g)
	}
	if u.impure && !r.rimpure[g] {
		r.rimpure[g] = true
		r.rglobals = append(r.rglobals, g)
	}
}

// cellsOf records the cells of global g's storage, from cell on, that can
// hold func values.
func (r *effectRun) cellsOf(g *ssa.Global, cell *value) {
	var elems []value
	switch x := (*cell).(type) {
	case nil, *ssa.Function, *closure, iface:
	case structure:
		elems = x
	case array:
		elems = x
	default:
		return
	}
	r.gcells[g] = append(r.gcells[g], cell)
	r.cellOf[cell] = g
	for k := range elems {
		r.cellsOf(g, &elems[k])
	}
}

func (r *effectRun) scan(cl callee) {
	c := r.c
	fn := cl.fn
	r.cur, r.ctx = cl, cl.env
	if fn.Pkg != nil && c.extern(fn.Pkg.Pkg.Path()) {
		r.touch(fn.Pkg)
		return
	}
	if len(fn.Blocks) == 0 {
		if t := c.LinkFuncs[fn]; t != nil {
			r.add(t, true)
			return
		}
		if g := pureBody(fn); g != nil {
			r.add(g, true)
			return
		}
		r.touch(fn.Pkg)
		return
	}
	if fn.Pkg != nil {
		switch path := fn.Pkg.Pkg.Path(); {
		case path == "reflect" && fn.Name() == "call" && r.pre:
			if !r.priorRefl {
				r.priorRefl = true
				r.changed = true
				r.reflection()
			}
		case path == "reflect" && fn.Name() == "call":
			if !r.reflCall {
				r.reflCall = true
				p := r.parent[cl]
				r.reflAt = &p
				r.changed = true
				r.reflection()
			}
		case (path == "reflect" || path == "internal/reflectlite") && fn.Name() == "packEface":
			r.reflection()
		}
	}
	var buf [10]*ssa.Value
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			var direct *ssa.Value
			if ci, ok := instr.(ssa.CallInstruction); ok && !ci.Common().IsInvoke() {
				direct = &ci.Common().Value
			}
			for _, op := range instr.Operands(buf[:0]) {
				switch v := (*op).(type) {
				case *ssa.Global:
					r.global(instr, v)
				case *ssa.Function:
					if op != direct {
						r.funcVal(callee{v, nil})
					}
				}
			}
			switch in := instr.(type) {
			case *ssa.MakeInterface:
				r.addType(in.X.Type())
			case *ssa.MakeClosure:
				f := in.Fn.(*ssa.Function)
				for k, b := range in.Bindings {
					fv := f.FreeVars[k]
					switch t := fv.Type(); {
					case isFunc(t):
						r.flow(fv, r.resolve(b, nil))
					case containsFunc(t):
						r.copyValue(map[any]bool{fv: true}, b, t)
					case isPointer(t):
						locs, ok := r.ptrsOf(b)
						if !ok {
							r.why("binding %s of %s not known", b, f)
						}
						r.point(fv, locs, ok)
					}
				}
			case *ssa.Store:
				t := in.Val.Type()
				if _, ok := in.Val.(*ssa.Const); ok || !containsFunc(t) {
					break
				}
				locs, ok := r.ptrsOf(in.Addr)
				if !isFunc(t) {
					if !ok {
						r.setWild(fn, t)
						break
					}
					r.copyValue(locs, in.Val, t)
					break
				}
				s := r.resolve(in.Val, nil)
				if !ok {
					if s != nil && (s.unknown || len(s.fns) > 0) {
						r.setWild(fn, t)
					}
					break
				}
				for l := range locs {
					r.flow(l, s)
				}
			case *ssa.Return:
				for k, v := range in.Results {
					switch t := v.Type(); {
					case isFunc(t):
						r.flow(result{fn, k}, r.resolve(v, nil))
					case containsFunc(t):
						r.copyValue(map[any]bool{result{fn, k}: true}, v, t)
					}
				}
			case ssa.CallInstruction:
				cc := in.Common()
				if fn.Pkg == nil || fn.Pkg.Pkg.Path() != "reflect" {
					r.lookup(cc)
				}
				if cc.IsInvoke() {
					for _, m := range r.methods(cc) {
						r.add(m, true)
					}
					continue
				}
				if _, ok := cc.Value.(*ssa.Builtin); ok {
					continue
				}
				s := r.targets(cc, nil)
				if s == nil {
					continue
				}
				if s.unknown {
					r.why("call %s not known", cc)
					r.anyOf(cc.Signature())
				}
				for f := range s.fns {
					r.call(f, cc.Args)
				}
			}
		}
	}
}
