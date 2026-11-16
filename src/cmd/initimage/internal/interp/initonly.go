// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

import (
	"go/token"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// initOnlyState lists standard library state that only its package's
// initializer writes, nor anything it points to: tables, error values,
// and pools, of which the census reads only New. Initializers run at
// startup cannot change it, so reads of it need no check that they could.
// "pkg.*" is every global of pkg.
//
// The list is a claim about the standard library, which checkInitOnly
// verifies for direct writes in the whole program: a program that assigns
// one of these variables, or stores into what one points to, removes it.
// What the claim assumes is that no code changes this state through an
// alias, which only unsafe code or reflection on exported table fields
// could do.
var initOnlyState = []string{
	"unicode.*",
	"unicode/utf8.*",
	"unicode/utf16.*",
	"regexp/syntax.*",
	"regexp.*",
	"strconv.*",
	"math.*",
	"math/bits.*",
	"fmt.*",
	"io.*",
	"errors.*",
	"image/color.*",
	"encoding/binary.LittleEndian",
	"encoding/binary.BigEndian",
	"encoding/binary.NativeEndian",
	"crypto/rand.Reader",
	"embed.*",
}

// initOnlyGlobals resolves initOnlyState and drops what the program writes
// outside the owning package's initializer, reporting each.
func initOnlyGlobals(prog *ssa.Program) (map[*ssa.Global]bool, []string) {
	set := map[*ssa.Global]bool{}
	for _, pkg := range prog.AllPackages() {
		path := pkg.Pkg.Path()
		for _, name := range initOnlyState {
			dot := strings.LastIndex(name, ".")
			if name[:dot] != path {
				continue
			}
			for mname, m := range pkg.Members {
				if g, ok := m.(*ssa.Global); ok && (name[dot+1:] == "*" || name[dot+1:] == mname) {
					set[g] = true
				}
			}
		}
	}
	var dropped []string
	drop := func(g *ssa.Global, fn *ssa.Function) {
		if set[g] {
			delete(set, g)
			dropped = append(dropped, g.Pkg.Pkg.Path()+"."+g.Name()+" is written by "+fn.String())
		}
	}
	for fn := range allFunctions(prog) {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				var dst ssa.Value
				switch in := instr.(type) {
				case *ssa.Store:
					dst = in.Addr
				case *ssa.MapUpdate:
					dst = in.Map
				case ssa.CallInstruction:
					c := in.Common()
					if bi, ok := c.Value.(*ssa.Builtin); ok {
						switch bi.Name() {
						case "copy", "append", "clear", "delete":
							dst = c.Args[0]
						}
					} else if !poolCall(c) {
						// The address of the state given to a call.
						for _, a := range c.Args {
							if g := addrOf(a); g != nil && set[g] && !inInit(fn, g.Pkg) {
								drop(g, fn)
							}
						}
					}
				}
				if dst != nil {
					if g := rootGlobal(dst); g != nil && set[g] && !inInit(fn, g.Pkg) {
						drop(g, fn)
					}
				}
			}
		}
	}
	return set, dropped
}

// rootGlobal returns the global whose state v is part of or points into,
// if v derives from one by selecting, indexing, slicing and loading.
func rootGlobal(v ssa.Value) *ssa.Global {
	for {
		switch a := v.(type) {
		case *ssa.Global:
			return a
		case *ssa.FieldAddr:
			v = a.X
		case *ssa.IndexAddr:
			v = a.X
		case *ssa.Field:
			v = a.X
		case *ssa.Index:
			v = a.X
		case *ssa.Slice:
			v = a.X
		case *ssa.Lookup:
			v = a.X
		case *ssa.ChangeType:
			v = a.X
		case *ssa.UnOp:
			if a.Op != token.MUL {
				return nil
			}
			v = a.X
		default:
			return nil
		}
	}
}

// addrOf returns the global v is the address of, or an address in.
func addrOf(v ssa.Value) *ssa.Global {
	for {
		switch a := v.(type) {
		case *ssa.Global:
			return a
		case *ssa.FieldAddr:
			v = a.X
		case *ssa.IndexAddr:
			v = a.X
		case *ssa.Slice:
			v = a.X
		default:
			return nil
		}
	}
}

// poolCall reports whether c is a method call on a sync.Pool.
func poolCall(c *ssa.CallCommon) bool {
	fn := c.StaticCallee()
	if fn == nil || fn.Signature.Recv() == nil || fn.Pkg == nil {
		return false
	}
	return fn.Pkg.Pkg.Path() == "sync" && strings.HasPrefix(fn.Signature.Recv().Type().String(), "*sync.Pool")
}

// inInit reports whether fn is, or is declared in, an initializer of pkg.
func inInit(fn *ssa.Function, pkg *ssa.Package) bool {
	for fn.Parent() != nil {
		fn = fn.Parent()
	}
	return fn.Pkg == pkg && (fn.Synthetic == "package initializer" || strings.HasPrefix(fn.Name(), "init#"))
}
