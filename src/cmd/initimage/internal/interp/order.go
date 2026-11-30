// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// The census ranges over maps in an order of their keys, so that every
// build of a program evaluates its initializers alike and writes the same
// image. The language leaves the order unspecified, so any order is one
// the program could see.

import (
	"cmp"
	"go/types"
	"math"
	"slices"
)

// keyCompare orders map keys. It reports false for keys whose order would
// differ from build to build, such as pointers.
func keyCompare(a, b value) (int, bool) {
	switch a := a.(type) {
	case bool:
		b := b.(bool)
		switch {
		case a == b:
			return 0, true
		case !a:
			return -1, true
		}
		return 1, true
	case int:
		return cmp.Compare(a, b.(int)), true
	case int8:
		return cmp.Compare(a, b.(int8)), true
	case int16:
		return cmp.Compare(a, b.(int16)), true
	case int32:
		return cmp.Compare(a, b.(int32)), true
	case int64:
		return cmp.Compare(a, b.(int64)), true
	case uint:
		return cmp.Compare(a, b.(uint)), true
	case uint8:
		return cmp.Compare(a, b.(uint8)), true
	case uint16:
		return cmp.Compare(a, b.(uint16)), true
	case uint32:
		return cmp.Compare(a, b.(uint32)), true
	case uint64:
		return cmp.Compare(a, b.(uint64)), true
	case uintptr:
		return cmp.Compare(a, b.(uintptr)), true
	case float32:
		return cmp.Compare(math.Float32bits(a), math.Float32bits(b.(float32))), true
	case float64:
		return cmp.Compare(math.Float64bits(a), math.Float64bits(b.(float64))), true
	case complex64:
		b := b.(complex64)
		if c := cmp.Compare(math.Float32bits(real(a)), math.Float32bits(real(b))); c != 0 {
			return c, true
		}
		return cmp.Compare(math.Float32bits(imag(a)), math.Float32bits(imag(b))), true
	case complex128:
		b := b.(complex128)
		if c := cmp.Compare(math.Float64bits(real(a)), math.Float64bits(real(b))); c != 0 {
			return c, true
		}
		return cmp.Compare(math.Float64bits(imag(a)), math.Float64bits(imag(b))), true
	case string:
		return cmp.Compare(a, b.(string)), true
	case array:
		return compareElems(a, b.(array))
	case structure:
		return compareElems(a, b.(structure))
	case iface:
		b := b.(iface)
		switch {
		case a.t == nil && b.t == nil:
			return 0, true
		case a.t == nil:
			return -1, true
		case b.t == nil:
			return 1, true
		}
		if !types.Identical(a.t, b.t) {
			sa, sb := types.TypeString(a.t, nil), types.TypeString(b.t, nil)
			if sa == sb {
				return 0, false
			}
			return cmp.Compare(sa, sb), true
		}
		return keyCompare(a.v, b.v)
	}
	return 0, false
}

func compareElems(a, b []value) (int, bool) {
	for i := range a {
		if c, ok := keyCompare(a[i], b[i]); !ok || c != 0 {
			return c, ok
		}
	}
	return 0, true
}

// sortKeys sorts keys, or reports false if their order is not fixed.
func sortKeys(keys []value) bool {
	ok := true
	slices.SortFunc(keys, func(a, b value) int {
		c, o := keyCompare(a, b)
		ok = ok && o
		return c
	})
	return ok
}

// mapKeys returns the keys of m, a map[value]value or *hashmap, in order,
// or false if their order is not fixed.
func mapKeys(m value) ([]value, bool) {
	var keys []value
	switch m := m.(type) {
	case map[value]value:
		for k := range m {
			keys = append(keys, k)
		}
	case *hashmap:
		for _, e := range m.entries() {
			for ; e != nil; e = e.next {
				keys = append(keys, e.key)
			}
		}
	}
	return keys, sortKeys(keys)
}

// sortedMapIter ranges over a map in the order of the keys it held when
// the range began. A key deleted since is skipped, and one added is not
// visited, as the language allows.
type sortedMapIter struct {
	m    value
	keys []value
}

func (it *sortedMapIter) next() tuple {
	for len(it.keys) > 0 {
		k := it.keys[0]
		it.keys = it.keys[1:]
		switch m := it.m.(type) {
		case map[value]value:
			if v, ok := m[k]; ok {
				return []value{true, k, v}
			}
		case *hashmap:
			for e := m.table[k.(hashable).hash(m.keyType)]; e != nil; e = e.next {
				if k.(hashable).eq(m.keyType, e.key) {
					return []value{true, e.key, e.value}
				}
			}
		}
	}
	return []value{false, nil, nil}
}
