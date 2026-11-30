// Copyright 2013 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// allFunctions is golang.org/x/tools/go/ssa/ssautil.AllFunctions for a
// program whose packages are all from source, which spares the tool the
// package loaders ssautil imports.
func allFunctions(prog *ssa.Program) map[*ssa.Function]bool {
	seen := make(map[*ssa.Function]bool)

	var function func(fn *ssa.Function)
	function = func(fn *ssa.Function) {
		if !seen[fn] {
			seen[fn] = true
			var buf [10]*ssa.Value
			for _, b := range fn.Blocks {
				for _, instr := range b.Instrs {
					for _, op := range instr.Operands(buf[:0]) {
						if fn, ok := (*op).(*ssa.Function); ok {
							function(fn)
						}
					}
				}
			}
		}
	}

	methodsOf := func(T types.Type) {
		if !types.IsInterface(T) {
			mset := prog.MethodSets.MethodSet(T)
			for sel := range mset.Methods() {
				if sel.Obj().(*types.Func).Signature().TypeParams() == nil {
					function(prog.MethodValue(sel))
				}
			}
		}
	}

	for _, pkg := range prog.AllPackages() {
		for _, mem := range pkg.Members {
			switch mem := mem.(type) {
			case *ssa.Function:
				function(mem)
			case *ssa.Type:
				// The methods of exported named types, as ssautil visits.
				if pkg.Pkg == types.Unsafe || !ast.IsExported(mem.Name()) || types.IsInterface(mem.Type()) {
					continue
				}
				if named, ok := mem.Type().(*types.Named); ok && named.TypeParams() == nil {
					methodsOf(named)
					methodsOf(types.NewPointer(named))
				}
			}
		}
	}

	for _, T := range prog.RuntimeTypes() {
		methodsOf(T)
	}
	return seen
}

// AllFunctions returns every function of prog, as allFunctions does.
func AllFunctions(prog *ssa.Program) map[*ssa.Function]bool { return allFunctions(prog) }
