// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package devirtualize

import (
	"cmd/compile/internal/base"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/typecheck"
	"cmd/compile/internal/types"
	"cmd/internal/objabi"
	"os"
	"strings"
)

// Whole-program devirtualization. With -ifacefacts, the compiler reads
// what the linker found in a first build of the program: for each
// interface method called, the types the program converts to interfaces
// that implement the interface (see cmd/link's writeIfaceFacts). An
// interface call that static devirtualization leaves and that one or two
// such types can take tries each with a guarded direct call, as
// profile-guided devirtualization does for the hottest callee, so that
// the inliner can inline it. The fallback keeps the indirect call, so the
// facts only steer the choice of callees.

// LookupType returns the defined type name of package pkg, if it is the
// package being compiled or the export data read has it, or nil.
var LookupType func(pkg *types.Pkg, name string) *types.Type

// ImportIndirect reads the export data of package path, which the package
// being compiled imports only through others, and reports whether it
// could.
var ImportIndirect func(path string) bool

// ReadLookedUpBodies reads the function bodies that the types looked up
// during inlining need, as the inliner does after reading a body.
var ReadLookedUpBodies func()

type ifaceImpl struct {
	recv   string // receiver type symbol
	method string // method symbol
}

// readIfaceFacts reads the interface facts file, keyed by interface type
// symbol and method name, separated by a tab.
func readIfaceFacts(file string) map[string][]ifaceImpl {
	data, err := os.ReadFile(file)
	if err != nil {
		base.Fatalf("-ifacefacts: %v", err)
	}
	header, rest, _ := strings.Cut(string(data), "\n")
	if header != objabi.IfaceFactsHeader {
		base.Fatalf("-ifacefacts: %s is not an interface facts file", file)
	}
	facts := map[string][]ifaceImpl{}
	for line := range strings.Lines(rest) {
		f := strings.Split(strings.TrimSuffix(line, "\n"), "\t")
		if len(f) < 4 || len(f)%2 != 0 {
			base.Fatalf("-ifacefacts: %s: bad line %q", file, line)
		}
		var impls []ifaceImpl
		for i := 2; i < len(f); i += 2 {
			impls = append(impls, ifaceImpl{f[i], f[i+1]})
		}
		facts[f[0]+"\t"+f[1]] = impls
	}
	return facts
}

// A WholeProgram devirtualizes interface calls by the facts file.
type WholeProgram struct {
	facts    map[string][]ifaceImpl
	pkgs     map[string]*types.Pkg // by symbol prefix
	indirect map[string]string     // import paths not read yet, by symbol prefix
	tried    map[*ir.CallExpr]bool // the calls tried, the fallbacks among them
	looked   bool                  // whether types were looked up since ReadLookedUpBodies
}

// NewWholeProgram returns a WholeProgram for the facts file.
func NewWholeProgram(file string) *WholeProgram {
	w := &WholeProgram{
		facts:    readIfaceFacts(file),
		pkgs:     map[string]*types.Pkg{},
		indirect: map[string]string{},
		tried:    map[*ir.CallExpr]bool{},
	}
	pkgs := types.PkgMap()
	for _, p := range pkgs {
		w.pkgs[p.Prefix] = p
	}
	// The import config lists the packages imported through others too.
	for path := range base.Flag.Cfg.PackageFile {
		if p := pkgs[path]; (p == nil || !p.Direct) && path != base.Ctxt.Pkgpath {
			w.indirect[objabi.PathToPrefix(path)] = path
		}
	}
	return w
}

// Call devirtualizes call, an interface call in fn: it returns the
// guarded direct calls of the types the facts say call can reach whose
// methods can be inlined, falling back to call, or nil if there are none.
// The caller replaces call with the result; s learns of that.
func (w *WholeProgram) Call(fn *ir.Func, s *State, call *ir.CallExpr) *ir.InlinedCallExpr {
	if call.Op() != ir.OCALLINTER || call.GoDefer || w.tried[call] {
		return nil
	}
	w.tried[call] = true
	ctyps, callees := w.callees(call)
	if w.looked {
		w.looked = false
		ReadLookedUpBodies()
	}
	if len(ctyps) == 0 {
		return nil
	}
	if base.Flag.LowerM != 0 {
		base.WarnfAt(call.Pos(), "whole-program devirtualizing %v to %v", call.Fun, callees)
	}
	res := rewriteInterfaceCall(call, fn, ctyps[0]).(*ir.InlinedCallExpr)
	for _, ctyp := range ctyps[1:] {
		// The fallback, call, tries the next type.
		inner := rewriteInterfaceCall(call, fn, ctyp)
		var replace func(n ir.Node) ir.Node
		replace = func(n ir.Node) ir.Node {
			if n == call {
				return inner
			}
			ir.EditChildren(n, replace)
			return n
		}
		nif := res.Body[0].(*ir.IfStmt)
		for i, n := range nif.Else {
			nif.Else[i] = replace(n)
		}
	}
	s.replacedCall(fn, call, res)
	return res
}

// callees returns the concrete types and their methods that the facts
// say call can reach, of those whose methods can be inlined.
func (w *WholeProgram) callees(call *ir.CallExpr) ([]*types.Type, []*ir.Func) {
	sel := call.Fun.(*ir.SelectorExpr)
	inter := sel.X.Type()
	if inter.HasShape() {
		return nil, nil
	}
	var ctyps []*types.Type
	var callees []*ir.Func
	for _, impl := range w.facts["type:"+types.TypeSymName(inter)+"\t"+sel.Sel.Name] {
		why := ""
		ctyp := w.lookupType(impl.recv)
		var callee *ir.Func
		switch {
		case ctyp == nil:
			why = "type not visible"
		case ctyp.HasShape() || !typecheck.Implements(ctyp, inter):
			why = "type does not implement the interface here"
		default:
			callee = declaredMethod(ctyp, sel.Sel)
			switch {
			case callee == nil:
				why = "promoted method"
			case callee.Inl == nil:
				why = "method not inlinable"
			}
		}
		if why != "" {
			if base.Flag.LowerM > 1 {
				base.WarnfAt(call.Pos(), "not whole-program devirtualizing %v to %s: %s", call.Fun, impl.method, why)
			}
			continue
		}
		ctyps = append(ctyps, ctyp)
		callees = append(callees, callee)
	}
	return ctyps, callees
}

// lookupType returns the type of a type symbol name, if it is a defined
// type or a pointer to one, not generic, that this compilation can see.
func (w *WholeProgram) lookupType(sym string) *types.Type {
	name, ok := strings.CutPrefix(sym, "type:")
	if !ok {
		return nil
	}
	name, ptr := strings.CutPrefix(name, "*")
	if strings.ContainsAny(name, "[]{}() *") {
		return nil
	}
	i := strings.LastIndexByte(name, '.')
	if i < 0 {
		return nil
	}
	prefix, tname := name[:i], name[i+1:]
	var t *types.Type
	if pkg := w.pkgs[prefix]; pkg != nil {
		w.looked = true
		t = LookupType(pkg, tname)
	}
	if path, ok := w.indirect[prefix]; ok && t == nil {
		delete(w.indirect, prefix)
		if ImportIndirect(path) {
			pkg := types.NewPkg(path, "")
			w.pkgs[prefix] = pkg
			w.looked = true
			t = LookupType(pkg, tname)
		}
	}
	if t == nil {
		return nil
	}
	if ptr {
		t = types.NewPtr(t)
	}
	return t
}

// declaredMethod returns the method named by sym that t, or the type t
// points to, declares.
func declaredMethod(t *types.Type, sym *types.Sym) *ir.Func {
	if t.IsPtr() {
		t = t.Elem()
	}
	for _, f := range t.Methods() {
		if f.Sym.Name != sym.Name || !types.IsExported(sym.Name) && f.Sym.Pkg != sym.Pkg {
			continue
		}
		if n, ok := f.Nname.(*ir.Name); ok {
			return n.Func
		}
	}
	return nil
}

// replacedCall updates s for call in fn replaced with res, which still
// makes call as its fallback: what was assigned call's results is
// assigned res's, and what res assigns call's results stays unknown.
// (InlinedCall would point both at res's.)
func (s *State) replacedCall(fn *ir.Func, call *ir.CallExpr, res *ir.InlinedCallExpr) {
	if _, ok := s.analyzedFuncs[fn]; !ok {
		return
	}
	refs := s.ifaceCallExprAssigns[call]
	delete(s.ifaceCallExprAssigns, call)
	for _, ref := range refs {
		s.ifaceAssignments[ref.name][ref.assignmentIndex] = res.ReturnVars[ref.returnIndex]
	}
	s.analyze(res.Init())
	s.analyze(res.Body)
}
