// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// reflect.Value: the interpreter's Value is structure{rtype{t}, uptr{p:
// cell}, flags}, a t in cell, which is the variable itself if the Value
// is addressable. The zero Value has no rtype.

import (
	"go/types"
	"math"
	"reflect"

	"golang.org/x/tools/go/ssa"
)

const (
	rvAddr uintptr = 1 << iota // the cell is the variable, as reflect's flagAddr
	rvRO                       // reached through an unexported field
)

type rval struct {
	t    types.Type
	cell *value
	f    uintptr
}

func rvOf(v value) rval {
	s := v.(structure)
	r, ok := s[0].(rtype)
	if !ok {
		return rval{}
	}
	return rval{r.t, s[1].(uptr).p, s[2].(uintptr)}
}

func (r rval) val() value {
	if r.t == nil {
		return zero(refl.value)
	}
	return structure{rtype{r.t}, uptr{p: r.cell}, r.f}
}

// rvNew is a Value holding x, which no variable holds.
func rvNew(t types.Type, x value, f uintptr) rval {
	c := new(value)
	*c = x
	return rval{t, c, f & rvRO}
}

func (r rval) kind() reflect.Kind {
	if r.t == nil {
		return reflect.Invalid
	}
	return reflectKind(r.t)
}

func (r rval) must(ks ...reflect.Kind) {
	k := r.kind()
	for _, x := range ks {
		if k == x {
			return
		}
	}
	abortf("reflect: call of reflect.Value method on %s Value", k)
}

func (r rval) get() value {
	rcell(r.cell)
	return *r.cell
}

func (r rval) copy() value {
	rcell(r.cell)
	return load(r.t, r.cell)
}

func (r rval) set(x value) {
	switch {
	case r.f&rvAddr == 0:
		abortf("reflect: assignment using unaddressable value")
	case r.f&rvRO != 0:
		abortf("reflect: assignment using value obtained using unexported field")
	}
	store(r.t, r.cell, x)
}

// as is x assigned to a variable of type t.
func (x rval) as(t types.Type) value {
	switch {
	case x.t == nil:
		abortf("reflect: use of zero Value")
	case x.f&rvRO != 0:
		abortf("reflect: use of value obtained using unexported field")
	case !types.AssignableTo(x.t, t):
		abortf("reflect: value of type %s is not assignable to type %s", x.t, t)
	}
	if types.IsInterface(t) && !types.IsInterface(x.t) {
		return iface{x.t, x.copy()}
	}
	return x.copy()
}

func (r rval) elem() rval {
	switch r.kind() {
	case reflect.Pointer:
		p := r.get().(*value)
		if p == nil {
			return rval{}
		}
		return rval{r.t.Underlying().(*types.Pointer).Elem(), p, rvAddr | r.f&rvRO}
	case reflect.Interface:
		it := r.get().(iface)
		if it.t == nil {
			return rval{}
		}
		return rvNew(it.t, it.v, r.f)
	}
	abortf("reflect: call of reflect.Value.Elem on %s Value", r.kind())
	return rval{}
}

func (r rval) field(k int) rval {
	r.must(reflect.Struct)
	st := structOf(r.t)
	if k < 0 || k >= st.NumFields() {
		abortf("reflect: Field index out of range")
	}
	f := r.f & (rvAddr | rvRO)
	if !st.Field(k).Exported() {
		f |= rvRO
	}
	return rval{st.Field(k).Type(), &(*r.cell).(structure)[k], f}
}

func (r rval) fieldByIndex(index []value) rval {
	for i, x := range index {
		if i > 0 && r.kind() == reflect.Pointer && reflectKind(elemOf(r.t)) == reflect.Struct {
			if r = r.elem(); r.t == nil {
				abortf("reflect: indirection through nil pointer to embedded struct")
			}
		}
		r = r.field(x.(int))
	}
	return r
}

func (r rval) index(k int) rval {
	switch r.kind() {
	case reflect.Slice:
		s := r.get().([]value)
		if k < 0 || k >= len(s) {
			abortf("reflect: slice index out of range")
		}
		return rval{elemOf(r.t), &s[k], rvAddr | r.f&rvRO}
	case reflect.Array:
		a := (*r.cell).(array)
		if k < 0 || k >= len(a) {
			abortf("reflect: array index out of range")
		}
		return rval{elemOf(r.t), &a[k], r.f & (rvAddr | rvRO)}
	case reflect.String:
		s := r.get().(string)
		if k < 0 || k >= len(s) {
			abortf("reflect: string index out of range")
		}
		return rvNew(types.Typ[types.Uint8], s[k], r.f)
	}
	abortf("reflect: call of reflect.Value.Index on %s Value", r.kind())
	return rval{}
}

func (r rval) length() int {
	switch r.kind() {
	case reflect.Slice:
		return len(r.get().([]value))
	case reflect.Array:
		return int(r.t.Underlying().(*types.Array).Len())
	case reflect.String:
		return len(r.get().(string))
	case reflect.Map:
		m := r.get()
		rmap(m)
		return mapLen(m)
	case reflect.Pointer:
		if a, ok := elemOf(r.t).Underlying().(*types.Array); ok {
			return int(a.Len())
		}
	}
	abortf("reflect: call of reflect.Value.Len on %s Value", r.kind())
	return 0
}

func (r rval) iface() value {
	switch {
	case r.t == nil:
		abortf("reflect: call of reflect.Value.Interface on zero Value")
	case r.f&rvRO != 0:
		abortf("reflect.Value.Interface: cannot return value obtained from unexported field or method")
	case r.kind() == reflect.Interface:
		return r.get()
	}
	return iface{r.t, r.copy()}
}

func (r rval) convert(t types.Type) rval {
	switch {
	case r.t == nil:
		abortf("reflect: call of reflect.Value.Convert on zero Value")
	case types.IsInterface(t):
		if !types.Implements(r.t, t.Underlying().(*types.Interface)) {
			abortf("reflect.Value.Convert: value of type %s cannot be converted to type %s", r.t, t)
		}
		v := r.copy()
		if !types.IsInterface(r.t) {
			v = iface{r.t, v}
		}
		return rvNew(t, v, r.f)
	case types.Identical(r.t.Underlying(), t.Underlying()):
		return rvNew(t, r.copy(), r.f)
	case !types.ConvertibleTo(r.t, t):
		abortf("reflect.Value.Convert: value of type %s cannot be converted to type %s", r.t, t)
	}
	return rvNew(t, conv(t, r.t, r.copy()), r.f)
}

func elemOf(t types.Type) types.Type {
	return t.Underlying().(interface{ Elem() types.Type }).Elem()
}

func mapLen(m value) int {
	switch m := m.(type) {
	case map[value]value:
		return len(m)
	case *hashmap:
		return m.len()
	}
	return 0
}

func isNil(v value) bool {
	switch v := v.(type) {
	case *value:
		return v == nil
	case iface:
		return v.t == nil
	case []value:
		return v == nil
	case map[value]value:
		return v == nil
	case *hashmap:
		return v == nil
	case *closure:
		return v == nil
	case *ssa.Function:
		return v == nil
	case uptr:
		return v.p == nil
	case chan value:
		return v == nil
	}
	abortf("reflect: IsNil of %T", v)
	return false
}

func isZero(t types.Type, v value) bool {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		st := v.(structure)
		for k := range st {
			if !isZero(u.Field(k).Type(), st[k]) {
				return false
			}
		}
		return true
	case *types.Array:
		for _, e := range v.(array) {
			if !isZero(u.Elem(), e) {
				return false
			}
		}
		return true
	case *types.Basic:
		// Negative zero is not the zero value.
		switch x := v.(type) {
		case float32:
			return math.Float32bits(x) == 0
		case float64:
			return math.Float64bits(x) == 0
		case complex64:
			return math.Float32bits(real(x)) == 0 && math.Float32bits(imag(x)) == 0
		case complex128:
			return math.Float64bits(real(x)) == 0 && math.Float64bits(imag(x)) == 0
		case uptr:
			return x.p == nil
		}
		return equals(t, v, zero(t))
	}
	return isNil(v)
}

// growCap is the capacity a slice of capacity old grows to for n
// elements, as the runtime's nextslicecap computes it.
func growCap(old, n int) int {
	if n > 2*old {
		return n
	}
	if old < 256 {
		return 2 * old
	}
	c := old
	for c < n {
		c += (c + 3*256) >> 2
	}
	return c
}

// grown is s with room for n more elements of type et.
func grown(s []value, et types.Type, n int) []value {
	if len(s)+n <= cap(s) {
		return s
	}
	ns := make([]value, len(s), growCap(cap(s), len(s)+n))
	rcells(s)
	for k := range s {
		ns[k] = load(et, &s[k])
	}
	rest := ns[len(s):cap(ns)]
	for k := range rest {
		rest[k] = zero(et)
	}
	return ns
}

func appendCells(s []value, et types.Type, vs []value) []value {
	s = grown(s, et, len(vs))
	wtail(s, len(vs))
	n := len(s)
	s = s[:n+len(vs)]
	copy(s[n:], vs)
	return s
}

func overflowInt(t types.Type, x int64) bool {
	b := uint(cs.i.sizes.Sizeof(t) * 8)
	return x != (x<<(64-b))>>(64-b)
}

func overflowUint(t types.Type, x uint64) bool {
	b := uint(cs.i.sizes.Sizeof(t) * 8)
	return x != (x<<(64-b))>>(64-b)
}

func init() {
	i64, u64, f64 := types.Typ[types.Int64], types.Typ[types.Uint64], types.Typ[types.Float64]
	ints := []reflect.Kind{reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64}
	uints := []reflect.Kind{reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr}
	floats := []reflect.Kind{reflect.Float32, reflect.Float64}
	has := func(ks []reflect.Kind, k reflect.Kind) bool {
		for _, x := range ks {
			if x == k {
				return true
			}
		}
		return false
	}
	fns := map[string]func(args []value) value{
		"reflect.ValueOf": func(args []value) value {
			it := args[0].(iface)
			if it.t == nil {
				return rval{}.val()
			}
			return rvNew(it.t, it.v, 0).val()
		},
		"reflect.New": func(args []value) value {
			t := typeArg(args[0])
			c := new(value)
			*c = zero(t)
			return rvNew(types.NewPointer(t), c, 0).val()
		},
		"reflect.Zero": func(args []value) value {
			t := typeArg(args[0])
			return rvNew(t, zero(t), 0).val()
		},
		"reflect.Indirect": func(args []value) value {
			r := rvOf(args[0])
			if r.kind() != reflect.Pointer {
				return args[0]
			}
			return r.elem().val()
		},
		"reflect.Append": func(args []value) value {
			r := rvOf(args[0])
			r.must(reflect.Slice)
			et := elemOf(r.t)
			xs := args[1].([]value)
			vs := make([]value, len(xs))
			for k, x := range xs {
				vs[k] = rvOf(x).as(et)
			}
			return rvNew(r.t, appendCells(r.get().([]value), et, vs), 0).val()
		},
		"reflect.AppendSlice": func(args []value) value {
			r, x := rvOf(args[0]), rvOf(args[1])
			r.must(reflect.Slice)
			x.must(reflect.Slice)
			et := elemOf(r.t)
			if !types.Identical(et, elemOf(x.t)) {
				abortf("reflect.AppendSlice: %s != %s", r.t, x.t)
			}
			src := x.get().([]value)
			rcells(src)
			vs := make([]value, len(src))
			for k := range src {
				vs[k] = load(et, &src[k])
			}
			return rvNew(r.t, appendCells(r.get().([]value), et, vs), 0).val()
		},
		"reflect.MakeSlice": func(args []value) value {
			t := typeArg(args[0])
			n, c := args[1].(int), args[2].(int)
			if n < 0 || c < n {
				abortf("reflect.MakeSlice: bad length or capacity")
			}
			s := make([]value, c)
			for k := range s {
				s[k] = zero(elemOf(t))
			}
			return rvNew(t, s[:n], 0).val()
		},
		"reflect.MakeMap": func(args []value) value {
			t := typeArg(args[0])
			return rvNew(t, makeMap(t.Underlying().(*types.Map).Key(), 0), 0).val()
		},
		"reflect.MakeMapWithSize": func(args []value) value {
			t := typeArg(args[0])
			return rvNew(t, makeMap(t.Underlying().(*types.Map).Key(), int64(args[1].(int))), 0).val()
		},
		"reflect.PointerTo": func(args []value) value { return reflType(types.NewPointer(typeArg(args[0])), false) },
		"reflect.PtrTo":     func(args []value) value { return reflType(types.NewPointer(typeArg(args[0])), false) },
		"reflect.SliceOf":   func(args []value) value { return reflType(types.NewSlice(typeArg(args[0])), false) },
		"reflect.MapOf": func(args []value) value {
			return reflType(types.NewMap(typeArg(args[0]), typeArg(args[1])), false)
		},
		"(reflect.StructTag).Get": func(args []value) value {
			return reflect.StructTag(args[0].(string)).Get(args[1].(string))
		},
		"(reflect.StructTag).Lookup": func(args []value) value {
			v, ok := reflect.StructTag(args[0].(string)).Lookup(args[1].(string))
			return tuple{v, ok}
		},
		"(reflect.Kind).String":    func(args []value) value { return reflect.Kind(args[0].(uint)).String() },
		"(reflect.ChanDir).String": func(args []value) value { return reflect.ChanDir(args[0].(int)).String() },
		"(reflect.StructField).IsExported": func(args []value) value {
			return args[0].(structure)[fieldIndex(refl.structField, "PkgPath")] == ""
		},
	}
	methods := map[string]func(r rval, args []value) value{
		"Kind":    func(r rval, _ []value) value { return uint(r.kind()) },
		"IsValid": func(r rval, _ []value) value { return r.t != nil },
		"Type": func(r rval, _ []value) value {
			if r.t == nil {
				abortf("reflect: call of reflect.Value.Type on zero Value")
			}
			return reflType(r.t, false)
		},
		"IsNil": func(r rval, _ []value) value {
			r.must(reflect.Chan, reflect.Func, reflect.Map, reflect.Pointer, reflect.UnsafePointer, reflect.Interface, reflect.Slice)
			return isNil(r.get())
		},
		"IsZero": func(r rval, _ []value) value {
			if r.t == nil {
				abortf("reflect: call of reflect.Value.IsZero on zero Value")
			}
			return isZero(r.t, r.get())
		},
		"Elem":         func(r rval, _ []value) value { return r.elem().val() },
		"Field":        func(r rval, args []value) value { return r.field(args[0].(int)).val() },
		"FieldByIndex": func(r rval, args []value) value { return r.fieldByIndex(args[0].([]value)).val() },
		"NumField": func(r rval, _ []value) value {
			r.must(reflect.Struct)
			return structOf(r.t).NumFields()
		},
		"Index": func(r rval, args []value) value { return r.index(args[0].(int)).val() },
		"Len":   func(r rval, _ []value) value { return r.length() },
		"Cap": func(r rval, _ []value) value {
			switch r.kind() {
			case reflect.Slice:
				return cap(r.get().([]value))
			case reflect.Array:
				return r.length()
			}
			abortf("reflect: call of reflect.Value.Cap on %s Value", r.kind())
			return nil
		},
		"Set": func(r rval, args []value) value {
			r.set(rvOf(args[0]).as(r.t))
			return nil
		},
		"SetZero": func(r rval, _ []value) value {
			r.set(zero(r.t))
			return nil
		},
		"SetBool": func(r rval, args []value) value {
			r.must(reflect.Bool)
			r.set(args[0])
			return nil
		},
		"SetString": func(r rval, args []value) value {
			r.must(reflect.String)
			r.set(args[0])
			return nil
		},
		"SetInt": func(r rval, args []value) value {
			r.must(ints...)
			r.set(conv(r.t, i64, args[0]))
			return nil
		},
		"SetUint": func(r rval, args []value) value {
			r.must(uints...)
			r.set(conv(r.t, u64, args[0]))
			return nil
		},
		"SetFloat": func(r rval, args []value) value {
			r.must(floats...)
			r.set(conv(r.t, f64, args[0]))
			return nil
		},
		"SetBytes": func(r rval, args []value) value {
			r.must(reflect.Slice)
			if reflectKind(elemOf(r.t)) != reflect.Uint8 {
				abortf("reflect.Value.SetBytes of non-byte slice")
			}
			r.set(args[0])
			return nil
		},
		"SetLen": func(r rval, args []value) value {
			r.must(reflect.Slice)
			s, n := r.get().([]value), args[0].(int)
			if n < 0 || n > cap(s) {
				abortf("reflect: slice length out of range in SetLen")
			}
			full := s[:n]
			for k := len(s); k < n; k++ {
				if full[k] == nil {
					wcell(&full[k])
					full[k] = zero(elemOf(r.t))
				}
			}
			r.set(full)
			return nil
		},
		"Grow": func(r rval, args []value) value {
			r.must(reflect.Slice)
			n := args[0].(int)
			if n < 0 {
				abortf("reflect.Value.Grow: negative len")
			}
			s := r.get().([]value)
			if g := grown(s, elemOf(r.t), n); cap(g) != cap(s) {
				r.set(g)
			}
			return nil
		},
		"Interface":    func(r rval, _ []value) value { return r.iface() },
		"CanInterface": func(r rval, _ []value) value { return r.t != nil && r.f&rvRO == 0 },
		"CanAddr":      func(r rval, _ []value) value { return r.f&rvAddr != 0 },
		"CanSet":       func(r rval, _ []value) value { return r.f&(rvAddr|rvRO) == rvAddr },
		"Addr": func(r rval, _ []value) value {
			if r.f&rvAddr == 0 {
				abortf("reflect.Value.Addr of unaddressable value")
			}
			return rvNew(types.NewPointer(r.t), r.cell, r.f).val()
		},
		"Int": func(r rval, _ []value) value {
			r.must(ints...)
			return conv(i64, r.t, r.get())
		},
		"Uint": func(r rval, _ []value) value {
			r.must(uints...)
			return conv(u64, r.t, r.get())
		},
		"Float": func(r rval, _ []value) value {
			r.must(floats...)
			return conv(f64, r.t, r.get())
		},
		"Bool": func(r rval, _ []value) value {
			r.must(reflect.Bool)
			return r.get()
		},
		"String": func(r rval, _ []value) value {
			switch r.kind() {
			case reflect.Invalid:
				return "<invalid Value>"
			case reflect.String:
				return r.get()
			}
			return "<" + rtString(r.t) + " Value>"
		},
		"Bytes": func(r rval, _ []value) value {
			r.must(reflect.Slice)
			if reflectKind(elemOf(r.t)) != reflect.Uint8 {
				abortf("reflect.Value.Bytes of non-byte slice")
			}
			return r.get()
		},
		"CanInt":   func(r rval, _ []value) value { return has(ints, r.kind()) },
		"CanUint":  func(r rval, _ []value) value { return has(uints, r.kind()) },
		"CanFloat": func(r rval, _ []value) value { return has(floats, r.kind()) },
		"OverflowInt": func(r rval, args []value) value {
			r.must(ints...)
			return overflowInt(r.t, args[0].(int64))
		},
		"OverflowUint": func(r rval, args []value) value {
			r.must(uints...)
			return overflowUint(r.t, args[0].(uint64))
		},
		"OverflowFloat": func(r rval, args []value) value {
			r.must(floats...)
			x := args[0].(float64)
			if r.kind() == reflect.Float32 {
				if x < 0 {
					x = -x
				}
				return math.MaxFloat32 < x && x <= math.MaxFloat64
			}
			return false
		},
		"UnsafePointer": func(r rval, _ []value) value {
			switch r.kind() {
			case reflect.Pointer:
				return uptr{r.get().(*value), r.t}
			case reflect.UnsafePointer:
				return r.get()
			}
			abortf("reflect: UnsafePointer of %s Value", r.kind())
			return nil
		},
		"Convert": func(r rval, args []value) value { return r.convert(typeArg(args[0])).val() },
		"NumMethod": func(r rval, _ []value) value {
			if r.t == nil {
				abortf("reflect: call of reflect.Value.NumMethod on zero Value")
			}
			return rtypeMethods["NumMethod"](r.t, nil, false)
		},
		"MapIndex": func(r rval, args []value) value {
			r.must(reflect.Map)
			m := r.get()
			rmap(m)
			mt := r.t.Underlying().(*types.Map)
			k := rvOf(args[0]).as(mt.Key())
			var v value
			switch m := m.(type) {
			case map[value]value:
				v = m[k]
			case *hashmap:
				v = m.lookup(k.(hashable))
			}
			if v == nil {
				return rval{}.val()
			}
			return rvNew(mt.Elem(), v, r.f).val()
		},
		"SetMapIndex": func(r rval, args []value) value {
			r.must(reflect.Map)
			if r.f&rvRO != 0 {
				abortf("reflect: SetMapIndex using value obtained using unexported field")
			}
			m := r.get()
			mt := r.t.Underlying().(*types.Map)
			k, e := rvOf(args[0]).as(mt.Key()), rvOf(args[1])
			if e.t != nil && isNilMap(m) {
				abortf("assignment to entry in nil map")
			}
			wmap(m, k)
			switch m := m.(type) {
			case map[value]value:
				if e.t == nil {
					delete(m, k)
				} else {
					m[k] = e.as(mt.Elem())
				}
			case *hashmap:
				if e.t == nil {
					m.delete(k.(hashable))
				} else {
					m.insert(k.(hashable), e.as(mt.Elem()))
				}
			}
			return nil
		},
		"MapKeys": func(r rval, _ []value) value {
			r.must(reflect.Map)
			m := r.get()
			rmap(m)
			if cs != nil {
				cs.mapit = true
			}
			kt := r.t.Underlying().(*types.Map).Key()
			keys := []value{}
			switch m := m.(type) {
			case map[value]value:
				for k := range m {
					keys = append(keys, rvNew(kt, k, r.f).val())
				}
			case *hashmap:
				for _, e := range m.entries() {
					for ; e != nil; e = e.next {
						keys = append(keys, rvNew(kt, e.key, r.f).val())
					}
				}
			}
			return keys
		},
	}
	genericExternals["reflect.TypeAssert"] = func(fr *frame, fn *ssa.Function, args []value) value {
		t := fn.TypeArgs()[0]
		x := rvOf(args[0]).iface().(iface)
		switch u := t.Underlying().(type) {
		case *types.Interface:
			if x.t != nil && types.Implements(x.t, u) {
				return tuple{x, true}
			}
		default:
			if x.t != nil && types.Identical(x.t, t) {
				return tuple{x.v, true}
			}
		}
		return tuple{zero(t), false}
	}
	for name, f := range fns {
		externals[name] = func(fr *frame, args []value) value { return f(args) }
	}
	for name, m := range methods {
		externals["(reflect.Value)."+name] = func(fr *frame, args []value) value {
			return m(rvOf(args[0]), args[1:])
		}
	}
}
