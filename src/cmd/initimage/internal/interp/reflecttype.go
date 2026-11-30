// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// reflect.Type: the interpreter's rtype{t} is a *reflect.rtype, or an
// internal/reflectlite.rtype, for t. An image holds it as t's type
// descriptor, which is what the runtime's *rtype points to.

import (
	"go/types"
	"reflect"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

type reflTypes struct {
	rtype, liteRtype types.Type // *reflect.rtype, internal/reflectlite.rtype
	value            types.Type // reflect.Value
	structField      *types.Struct
}

var refl *reflTypes

func reflInit(prog *ssa.Program) {
	refl = &reflTypes{}
	if p := prog.ImportedPackage("reflect"); p != nil {
		refl.rtype = types.NewPointer(p.Pkg.Scope().Lookup("rtype").Type())
		refl.structField = p.Pkg.Scope().Lookup("StructField").Type().Underlying().(*types.Struct)
		refl.value = p.Pkg.Scope().Lookup("Value").Type()
	}
	if p := prog.ImportedPackage("internal/reflectlite"); p != nil {
		refl.liteRtype = p.Pkg.Scope().Lookup("rtype").Type()
	}
}

// reflType returns t as a reflect.Type, or as an internal/reflectlite.Type.
func reflType(t types.Type, lite bool) value {
	if t == nil {
		return iface{}
	}
	if lite {
		return iface{refl.liteRtype, rtype{t}}
	}
	return iface{refl.rtype, rtype{t}}
}

// typeArg returns the type that reflect.Type v holds.
func typeArg(v value) types.Type {
	r, ok := v.(iface).v.(rtype)
	if !ok {
		abortf("reflect.Type of no type")
	}
	return r.t
}

func init() {
	for name, f := range map[string]func(fr *frame, args []value) value{
		"reflect.TypeOf": func(fr *frame, args []value) value {
			return reflType(args[0].(iface).t, false)
		},
		"internal/reflectlite.TypeOf": func(fr *frame, args []value) value {
			return reflType(args[0].(iface).t, true)
		},
	} {
		externals[name] = f
	}
	for _, recv := range []string{"(*reflect.rtype).", "(internal/reflectlite.rtype)."} {
		lite := strings.Contains(recv, "lite")
		for name, m := range rtypeMethods {
			externals[recv+name] = func(fr *frame, args []value) value {
				return m(args[0].(rtype).t, args[1:], lite)
			}
		}
	}
	genericExternals["reflect.TypeFor"] = func(fr *frame, fn *ssa.Function, args []value) value {
		return reflType(fn.TypeArgs()[0], false)
	}
}

var rtypeMethods = map[string]func(t types.Type, args []value, lite bool) value{
	"Kind": func(t types.Type, _ []value, lite bool) value {
		if lite {
			return uint8(reflectKind(t)) // abi.Kind
		}
		return uint(reflectKind(t))
	},
	"String": func(t types.Type, _ []value, _ bool) value { return rtString(t) },
	"Name":   func(t types.Type, _ []value, _ bool) value { return rtName(t) },
	"PkgPath": func(t types.Type, _ []value, _ bool) value {
		if n, ok := types.Unalias(t).(*types.Named); ok && n.Obj().Pkg() != nil {
			return LinkPath(n.Obj().Pkg())
		}
		return ""
	},
	"Size":       func(t types.Type, _ []value, _ bool) value { return uintptr(cs.i.sizes.Sizeof(t)) },
	"Align":      func(t types.Type, _ []value, _ bool) value { return int(cs.i.sizes.Alignof(t)) },
	"FieldAlign": func(t types.Type, _ []value, _ bool) value { return int(cs.i.sizes.Alignof(t)) },
	"Bits": func(t types.Type, _ []value, _ bool) value {
		switch k := reflectKind(t); {
		case k >= reflect.Int && k <= reflect.Complex128:
			return int(cs.i.sizes.Sizeof(t) * 8)
		}
		abortf("reflect: Bits of non-arithmetic Type %s", t)
		return nil
	},
	"Comparable": func(t types.Type, _ []value, _ bool) value { return types.Comparable(t) },
	"NumMethod": func(t types.Type, _ []value, _ bool) value {
		if it, ok := t.Underlying().(*types.Interface); ok {
			return it.NumMethods()
		}
		n := 0
		ms := types.NewMethodSet(t)
		for k := range ms.Len() {
			if ms.At(k).Obj().Exported() {
				n++
			}
		}
		return n
	},
	"Implements": func(t types.Type, args []value, _ bool) value {
		u, ok := typeArg(args[0]).Underlying().(*types.Interface)
		if !ok {
			abortf("reflect: non-interface type passed to Type.Implements")
		}
		return types.Implements(t, u)
	},
	"AssignableTo":  func(t types.Type, args []value, _ bool) value { return types.AssignableTo(t, typeArg(args[0])) },
	"ConvertibleTo": func(t types.Type, args []value, _ bool) value { return types.ConvertibleTo(t, typeArg(args[0])) },
	"Elem": func(t types.Type, _ []value, lite bool) value {
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			return reflType(u.Elem(), lite)
		case *types.Slice:
			return reflType(u.Elem(), lite)
		case *types.Array:
			return reflType(u.Elem(), lite)
		case *types.Map:
			return reflType(u.Elem(), lite)
		case *types.Chan:
			return reflType(u.Elem(), lite)
		}
		abortf("reflect: Elem of invalid type %s", t)
		return nil
	},
	"Key": func(t types.Type, _ []value, lite bool) value {
		if m, ok := t.Underlying().(*types.Map); ok {
			return reflType(m.Key(), lite)
		}
		abortf("reflect: Key of non-map type %s", t)
		return nil
	},
	"Len": func(t types.Type, _ []value, _ bool) value {
		if a, ok := t.Underlying().(*types.Array); ok {
			return int(a.Len())
		}
		abortf("reflect: Len of non-array type %s", t)
		return nil
	},
	"ChanDir": func(t types.Type, _ []value, _ bool) value {
		if c, ok := t.Underlying().(*types.Chan); ok {
			switch c.Dir() {
			case types.RecvOnly:
				return int(reflect.RecvDir)
			case types.SendOnly:
				return int(reflect.SendDir)
			}
			return int(reflect.BothDir)
		}
		abortf("reflect: ChanDir of non-chan type %s", t)
		return nil
	},
	"NumField": func(t types.Type, _ []value, _ bool) value { return structOf(t).NumFields() },
	"Field": func(t types.Type, args []value, _ bool) value {
		st := structOf(t)
		k := args[0].(int)
		if k < 0 || k >= st.NumFields() {
			abortf("reflect: Field index out of bounds")
		}
		return structField(st, k)
	},
	"NumIn":      func(t types.Type, _ []value, _ bool) value { return sigOf(t).Params().Len() },
	"NumOut":     func(t types.Type, _ []value, _ bool) value { return sigOf(t).Results().Len() },
	"IsVariadic": func(t types.Type, _ []value, _ bool) value { return sigOf(t).Variadic() },
	"In": func(t types.Type, args []value, lite bool) value {
		return reflType(sigOf(t).Params().At(args[0].(int)).Type(), lite)
	},
	"Out": func(t types.Type, args []value, lite bool) value {
		return reflType(sigOf(t).Results().At(args[0].(int)).Type(), lite)
	},
}

func structOf(t types.Type) *types.Struct {
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		abortf("reflect: struct method of non-struct type %s", t)
	}
	return st
}

func sigOf(t types.Type) *types.Signature {
	s, ok := t.Underlying().(*types.Signature)
	if !ok {
		abortf("reflect: func method of non-func type %s", t)
	}
	return s
}

// structField is field k of st as a reflect.StructField.
func structField(st *types.Struct, k int) value {
	f := st.Field(k)
	var fields []*types.Var
	for v := range st.Fields() {
		fields = append(fields, v)
	}
	pkg := ""
	if !f.Exported() {
		pkg = LinkPath(f.Pkg())
	}
	sf := make(structure, refl.structField.NumFields())
	for j := range sf {
		switch refl.structField.Field(j).Name() {
		case "Name":
			sf[j] = f.Name()
		case "PkgPath":
			sf[j] = pkg
		case "Type":
			sf[j] = reflType(f.Type(), false)
		case "Tag":
			sf[j] = st.Tag(k)
		case "Offset":
			sf[j] = uintptr(cs.i.sizes.Offsetsof(fields)[k])
		case "Index":
			sf[j] = []value{k}
		case "Anonymous":
			sf[j] = f.Embedded()
		default:
			sf[j] = zero(refl.structField.Field(j).Type())
		}
	}
	return sf
}

// rtName is t's reflect Name.
func rtName(t types.Type) string {
	switch t := types.Unalias(t).(type) {
	case *types.Named:
		if t.TypeArgs().Len() > 0 {
			abortf("reflect: Name of instance %s", t)
		}
		return t.Obj().Name()
	case *types.Basic:
		if t.Kind() == types.UnsafePointer {
			return "Pointer"
		}
		return types.Typ[t.Kind()].Name()
	}
	return ""
}

// rtString is t's reflect String, as the compiler writes it in t's
// descriptor.
func rtString(t types.Type) string {
	var b strings.Builder
	writeRT(&b, t)
	return b.String()
}

func writeRT(b *strings.Builder, t types.Type) {
	switch t := types.Unalias(t).(type) {
	case *types.Named:
		if t.TypeArgs().Len() > 0 {
			abortf("reflect: String of instance %s", t)
		}
		if p := t.Obj().Pkg(); p != nil {
			if t.Obj().Parent() != p.Scope() {
				abortf("reflect: String of local type %s", t)
			}
			b.WriteString(p.Name())
			b.WriteByte('.')
		}
		b.WriteString(t.Obj().Name())
	case *types.Basic:
		if t.Kind() == types.UnsafePointer {
			b.WriteString("unsafe.Pointer")
			return
		}
		b.WriteString(types.Typ[t.Kind()].Name())
	case *types.Pointer:
		b.WriteByte('*')
		writeRT(b, t.Elem())
	case *types.Slice:
		b.WriteString("[]")
		writeRT(b, t.Elem())
	case *types.Array:
		b.WriteString("[" + strconv.FormatInt(t.Len(), 10) + "]")
		writeRT(b, t.Elem())
	case *types.Map:
		b.WriteString("map[")
		writeRT(b, t.Key())
		b.WriteByte(']')
		writeRT(b, t.Elem())
	case *types.Chan:
		switch t.Dir() {
		case types.RecvOnly:
			b.WriteString("<-chan ")
		case types.SendOnly:
			b.WriteString("chan<- ")
		default:
			b.WriteString("chan ")
			if c, ok := t.Elem().(*types.Chan); ok && c.Dir() == types.RecvOnly {
				b.WriteByte('(')
				writeRT(b, t.Elem())
				b.WriteByte(')')
				return
			}
		}
		writeRT(b, t.Elem())
	case *types.Signature:
		b.WriteString("func")
		writeSig(b, t)
	case *types.Interface:
		if t.NumMethods() == 0 && t.NumEmbeddeds() == 0 {
			b.WriteString("interface {}")
			return
		}
		if t.NumEmbeddeds() > 0 && !t.IsMethodSet() {
			abortf("reflect: String of constraint %s", t)
		}
		b.WriteString("interface {")
		for k := range t.NumMethods() {
			if k > 0 {
				b.WriteByte(';')
			}
			m := t.Method(k)
			b.WriteByte(' ')
			if !m.Exported() {
				b.WriteString(m.Pkg().Path() + ".")
			}
			b.WriteString(m.Name())
			writeSig(b, m.Signature())
		}
		b.WriteString(" }")
	case *types.Struct:
		if t.NumFields() == 0 {
			b.WriteString("struct {}")
			return
		}
		b.WriteString("struct {")
		for k := range t.NumFields() {
			if k > 0 {
				b.WriteByte(';')
			}
			f := t.Field(k)
			b.WriteByte(' ')
			if !f.Embedded() {
				b.WriteString(f.Name() + " ")
			}
			writeRT(b, f.Type())
			if tag := t.Tag(k); tag != "" {
				b.WriteString(" " + strconv.Quote(tag))
			}
		}
		b.WriteString(" }")
	default:
		abortf("reflect: String of %s", t)
	}
}

func writeSig(b *strings.Builder, s *types.Signature) {
	b.WriteByte('(')
	for k := range s.Params().Len() {
		if k > 0 {
			b.WriteString(", ")
		}
		pt := s.Params().At(k).Type()
		if s.Variadic() && k == s.Params().Len()-1 {
			b.WriteString("...")
			pt = pt.(*types.Slice).Elem()
		}
		writeRT(b, pt)
	}
	b.WriteByte(')')
	switch r := s.Results(); r.Len() {
	case 0:
	case 1:
		b.WriteByte(' ')
		writeRT(b, r.At(0).Type())
	default:
		b.WriteString(" (")
		for k := range r.Len() {
			if k > 0 {
				b.WriteString(", ")
			}
			writeRT(b, r.At(k).Type())
		}
		b.WriteByte(')')
	}
}
