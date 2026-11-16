// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// Closures: the image holds a closure as the compiler lays it out. The
// linker finds the code and closure struct of a function literal by its
// position (cmd/link/internal/ld/initimage.go), and a method value's code
// by the method's symbol.

import (
	"fmt"
	"go/types"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// ImageClosure says which function literal a closure is of and where the
// variables it captures are.
type ImageClosure struct {
	Pkg, File string // the package's symbol prefix, the file's base name
	Line, Col int
	Vars      []ImageVar `json:",omitempty"`
	// Of a function literal in an instance of a generic function, the
	// shapes of the type arguments, which the instance's code is for, and
	// the symbol of the instance's dictionary.
	Shapes string `json:",omitempty"`
	Dict   string `json:",omitempty"`
}

// ImageVar is a captured variable, at Off in Sym.
type ImageVar struct {
	Name, Sym string
	Off       int64 `json:",omitempty"`
}

// funcLit reports whether fn is a function literal the image can hold:
// one in a function that is not generic or in an instance of a generic
// function.
func funcLit(fn *ssa.Function) bool {
	if fn.Parent() == nil || fn.Synthetic != "" {
		return false
	}
	root := litRoot(fn)
	switch {
	case len(root.TypeArgs()) > 0:
		return instOf(root) != nil
	case root.TypeParams().Len() > 0:
		return false
	}
	return root.Pkg != nil
}

// litRoot returns the function that function literal fn is in.
func litRoot(fn *ssa.Function) *ssa.Function {
	for fn.Parent() != nil {
		fn = fn.Parent()
	}
	return fn
}

type inst struct {
	shapes, dict string
}

// instOf names the shapes of the type arguments of f, an instance of a
// generic function, as the compiler does, and its dictionary.
func instOf(f *ssa.Function) *inst {
	o := f.Origin()
	if o == nil || o.Pkg == nil || f.Signature.Recv() != nil {
		return nil
	}
	var shapes, targs []string
	for i, t := range f.TypeArgs() {
		// The code for a type parameter that a basic interface constrains
		// is the same for all pointers.
		basic := o.TypeParams().At(i).Constraint().Underlying().(*types.Interface).IsMethodSet()
		u := typeSym(t.Underlying())
		if _, ok := t.Underlying().(*types.Pointer); ok && basic {
			u = "*uint8"
		} else if types.Identical(t.Underlying(), types.Universe.Lookup("error").Type().Underlying()) {
			u = "interface { Error() string }"
		}
		s := typeSym(t)
		// The compiler hashes long shapes.
		if u == "" || s == "" || len(u) > 100 {
			return nil
		}
		shapes = append(shapes, "go.shape."+u)
		targs = append(targs, s)
	}
	return &inst{strings.Join(shapes, ","), linkPrefix(o.Pkg.Pkg) + "..dict." + o.Name() + "[" + strings.Join(targs, ",") + "]"}
}

func boundMethod(fn *ssa.Function) bool {
	return strings.HasSuffix(fn.Name(), "$bound") && len(fn.FreeVars) == 1
}

// boundSym returns the symbol of the code of method values that fn, a
// bound method wrapper, makes.
func boundSym(fn *ssa.Function) string {
	obj, ok := fn.Object().(*types.Func)
	if !ok || types.IsInterface(fn.FreeVars[0].Type()) {
		return ""
	}
	meth := fn.Prog.FuncValue(obj)
	if meth == nil {
		return ""
	}
	if s := funcSym(meth); s != "" {
		return s + "-fm"
	}
	return ""
}

func litPos(fn *ssa.Function) *ImageClosure {
	p := fn.Prog.Fset.PositionFor(fn.Pos(), false)
	c := &ImageClosure{File: filepath.Base(p.Filename), Line: p.Line, Col: p.Column}
	root := litRoot(fn)
	if in := instOf(root); in != nil {
		c.Shapes, c.Dict = in.shapes, in.dict
		root = root.Origin()
	}
	c.Pkg = linkPrefix(root.Pkg.Pkg)
	return c
}

// scanClosure visits what closure c holds.
func (m *imager) scanClosure(c *closure) {
	if m.clos[c] {
		return
	}
	m.clos[c] = true
	fn := c.Fn
	switch {
	case boundMethod(fn):
		if boundSym(fn) == "" {
			m.errorf("method value %s", fn)
			return
		}
		m.scan(c.Env[0], fn.FreeVars[0].Type())
	case funcLit(fn):
		for i, fv := range fn.FreeVars {
			pt, ok := fv.Type().(*types.Pointer)
			if !ok {
				m.errorf("closure %s captures %s of type %s", fn, fv.Name(), fv.Type())
				return
			}
			m.scanPtr(c.Env[i].(*value), pt.Elem())
		}
	default:
		m.errorf("closure %s", fn)
	}
}

// closureSym returns the symbol of closure c, or "" if the image cannot
// hold it.
func (m *imager) closureSym(c *closure) string {
	if n, ok := m.cvals[c]; ok {
		return n
	}
	fn := c.Fn
	m.n++
	s := ImageSym{Name: fmt.Sprintf("go:initimage.c%d", m.n), RO: true}
	m.cvals[c] = s.Name
	fail := func(format string, args ...any) string {
		m.errorf(format, args...)
		m.cvals[c] = ""
		return ""
	}
	switch {
	case boundMethod(fn):
		code := boundSym(fn)
		if code == "" {
			return fail("method value %s", fn)
		}
		rt := fn.FreeVars[0].Type()
		off := alignUp(8, m.sizes.Alignof(rt))
		s.Size = alignUp(off+m.sizes.Sizeof(rt), 8)
		s.Data = make([]byte, s.Size)
		s.Relocs = []ImageReloc{{Sym: code, Text: true}}
		m.put(&s, off, c.Env[0], rt)
	case funcLit(fn):
		s.Closure = litPos(fn)
		for i, fv := range fn.FreeVars {
			l, ok := m.locate(c.Env[i].(*value))
			if !ok || !l.obj.emit {
				return fail("closure %s captures %s, which has no image", fn, fv.Name())
			}
			s.Closure.Vars = append(s.Closure.Vars, ImageVar{Name: fv.Name(), Sym: l.obj.name, Off: l.off})
		}
	default:
		return fail("closure %s", fn)
	}
	m.addExtra(s)
	return s.Name
}

func alignUp(n, a int64) int64 {
	return (n + a - 1) &^ (a - 1)
}
