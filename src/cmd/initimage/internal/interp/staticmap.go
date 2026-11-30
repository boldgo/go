// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// Static maps: the image holds a map as the runtime's static map
// (internal/runtime/maps/static.go), a header marked static and a
// read-only table of its entries in hash buckets.

import (
	"encoding/binary"
	"fmt"
	"go/types"
	"math/bits"
	"sort"
	"unsafe"
)

const (
	staticWriting = 0x80
	staticWide    = 1 << 16
	mapHeaderSize = 48
)

const (
	staticKey0 = 0x243f6a8885a308d3
	staticKey1 = 0x13198a2e03707344
	staticKey2 = 0xa4093822299f31d0
	staticKey3 = 0x082efa98ec4e6c89
	staticKey4 = 0x452821e638d01377
)

type imgMap struct {
	name        string
	t           *types.Map
	keys, elems []value
	own         int32
	why         string // why the image cannot hold the map
}

// staticKey reports whether non-empty maps keyed by t can be static: the
// runtime hashes keys made of strings, integers and bools.
func staticKey(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch u.Kind() {
		case types.String, types.Bool, types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
			types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr:
			return true
		}
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() != "_" && !staticKey(f.Type()) {
				return false
			}
		}
		return true
	case *types.Array:
		return staticKey(u.Elem())
	}
	return false
}

// regularMemory reports whether the gc compiler compares and hashes
// values of t as plain memory, as abi.TFlagRegularMemory says.
func (m *imager) regularMemory(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch u.Kind() {
		case types.Bool, types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
			types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr, types.UnsafePointer:
			return true
		}
	case *types.Pointer, *types.Chan:
		return true
	case *types.Struct:
		n := u.NumFields()
		if n == 1 && u.Field(0).Name() != "_" {
			return m.regularMemory(u.Field(0).Type())
		}
		var fields []*types.Var
		for f := range u.Fields() {
			fields = append(fields, f)
		}
		offs := m.sizes.Offsetsof(fields)
		size := m.sizes.Sizeof(u)
		for i, f := range fields {
			end := size
			if i+1 < n {
				end = offs[i+1]
			}
			if f.Name() == "_" || !m.regularMemory(f.Type()) || offs[i]+m.sizes.Sizeof(f.Type()) != end {
				return false
			}
		}
		return true
	case *types.Array:
		return u.Len() == 0 || m.regularMemory(u.Elem())
	}
	return false
}

// keyHash is the runtime's staticTypeHash of key k, of type t. A struct
// of one field and an array of one element hash as that field or element.
func (m *imager) keyHash(k value, t types.Type) uint64 {
	if m.regularMemory(t) {
		tmp := ImageSym{Data: make([]byte, m.sizes.Sizeof(t))}
		m.put(&tmp, 0, k, t)
		return staticHash(tmp.Data)
	}
	h := uint64(staticKey2)
	switch u := t.Underlying().(type) {
	case *types.Basic:
		s, _ := k.(string)
		return staticHash([]byte(s))
	case *types.Struct:
		st, _ := k.(structure)
		if u.NumFields() == 1 && u.Field(0).Name() != "_" {
			var f value
			if st != nil {
				f = st[0]
			}
			return m.keyHash(f, u.Field(0).Type())
		}
		for i := range u.NumFields() {
			if u.Field(i).Name() != "_" {
				var f value
				if st != nil {
					f = st[i]
				}
				h = staticMix(h^staticKey1, m.keyHash(f, u.Field(i).Type())^staticKey3)
			}
		}
	case *types.Array:
		a, _ := k.(array)
		if u.Len() == 1 {
			var e value
			if a != nil {
				e = a[0]
			}
			return m.keyHash(e, u.Elem())
		}
		for i := range int(u.Len()) {
			var e value
			if a != nil {
				e = a[i]
			}
			h = staticMix(h^staticKey1, m.keyHash(e, u.Elem())^staticKey3)
		}
	}
	return h
}

// scanMap visits map v, of type t, and what its entries reach.
func (m *imager) scanMap(v value, t *types.Map) {
	p := mapPtr(v)
	if p == nil || isNilMap(v) {
		return
	}
	if _, ok := m.maps[p]; ok {
		return
	}
	o, owned := cs.maps[p]
	if owned {
		if op := m.pkgs[o>>ownShift]; !m.emitted[op] {
			m.foreign(op, "a map")
			m.maps[p] = &imgMap{why: fmt.Sprintf("refers to a map of %s, which has no image", op.Pkg.Path())}
			return
		}
	}
	im := &imgMap{t: t, own: -1}
	// In key order, so that the image names what the map holds alike
	// at every build.
	im.keys, _ = mapKeys(v)
	for _, k := range im.keys {
		switch v := v.(type) {
		case map[value]value:
			im.elems = append(im.elems, v[k])
		case *hashmap:
			im.elems = append(im.elems, v.lookup(k.(hashable)))
		}
	}
	// An empty static map has no table to hash its keys into: lookups in
	// it end at its length, and the first write makes an ordinary map.
	if len(im.keys) > 0 && !staticKey(t.Key()) {
		m.reject(p, fmt.Sprintf("map of type %s", t))
		return
	}
	m.n++
	im.name = fmt.Sprintf("go:initimage.m%d", m.n)
	if owned {
		im.own = o >> ownShift
	}
	m.maps[p] = im
	m.mapList = append(m.mapList, im)
	for i := range im.keys {
		m.scan(im.keys[i], t.Key())
		m.scan(im.elems[i], t.Elem())
	}
}

func (m *imager) reject(p unsafe.Pointer, why string) {
	m.errorf("%s", why)
	m.maps[p] = &imgMap{why: why}
}

// putMap writes a pointer to map v's header at off in s.
func (m *imager) putMap(s *ImageSym, off int64, v value) {
	p := mapPtr(v)
	if p == nil || isNilMap(v) {
		return
	}
	im := m.maps[p]
	switch {
	case im == nil:
		m.errorf("unscanned map")
		return
	case im.why != "":
		// The package that scanned the map first need not be the one
		// whose state holds it.
		m.errorf("%s", im.why)
		return
	}
	m.reloc(s, off, im.name, 0)
}

// emitMaps lays out the maps the image refers to.
func (m *imager) emitMaps() {
	le := binary.LittleEndian
	for _, im := range m.mapList {
		m.cur = nil
		if im.own >= 0 {
			m.cur = m.pkgs[im.own]
		}
		n := len(im.keys)
		hdr := ImageSym{Name: im.name, Size: mapHeaderSize, Data: make([]byte, mapHeaderSize), Type: im.t.String()}
		le.PutUint64(hdr.Data, uint64(n))
		hdr.Data[34] = staticWriting
		// The first write makes dirPtr point to the heap.
		hdr.Ptrs = []int64{16}
		if n == 0 {
			m.addExtra(hdr)
			continue
		}
		kt, et := im.t.Key(), im.t.Elem()
		ks, es := m.sizes.Sizeof(kt), m.sizes.Sizeof(et)
		type entry struct {
			k, e value
			h    uint64
			enc  string
		}
		ents := make([]entry, 0, n)
		for i, k := range im.keys {
			ents = append(ents, entry{k, im.elems[i], m.keyHash(k, kt), fmt.Sprint(k)})
		}
		buckets := uint64(1)
		for buckets < uint64(n) {
			buckets <<= 1
		}
		mask := buckets - 1
		sort.Slice(ents, func(a, b int) bool {
			ba, bb := ents[a].h&mask, ents[b].h&mask
			if ba != bb {
				return ba < bb
			}
			if ents[a].h != ents[b].h {
				return ents[a].h < ents[b].h
			}
			return ents[a].enc < ents[b].enc
		})
		keys := ImageSym{Name: im.name + ".k", Type: im.t.String(), Size: int64(n) * ks, RO: true, Align: m.sizes.Alignof(kt)}
		keys.Data = make([]byte, keys.Size)
		elems := ImageSym{Name: im.name + ".e", Type: im.t.String(), Size: int64(n) * es, RO: true, Align: m.sizes.Alignof(et)}
		elems.Data = make([]byte, elems.Size)
		tags := ImageSym{Name: im.name + ".t", Type: im.t.String(), Size: int64(n), Data: make([]byte, n), RO: true, Align: 1}
		w := int64(2)
		if n >= staticWide {
			w = 4
		}
		off := ImageSym{Name: im.name + ".o", Type: im.t.String(), Size: int64(buckets+1) * w, RO: true, Align: w}
		off.Data = make([]byte, off.Size)
		count := make([]uint64, buckets+1)
		for i, e := range ents {
			m.put(&keys, int64(i)*ks, e.k, kt)
			m.put(&elems, int64(i)*es, e.e, et)
			tags.Data[i] = byte(e.h >> 56)
			count[e.h&mask+1]++
		}
		for b := range buckets {
			count[b+1] += count[b]
		}
		for b, c := range count {
			if w == 2 {
				le.PutUint16(off.Data[int64(b)*w:], uint16(c))
			} else {
				le.PutUint32(off.Data[int64(b)*w:], uint32(c))
			}
		}
		tab := ImageSym{Name: im.name + ".s", Type: im.t.String(), Size: 48, Data: make([]byte, 48), RO: true}
		le.PutUint64(tab.Data, uint64(n))
		le.PutUint64(tab.Data[8:], mask)
		m.reloc(&tab, 16, keys.Name, 0)
		if es > 0 {
			m.reloc(&tab, 24, elems.Name, 0)
		} else {
			m.reloc(&tab, 24, keys.Name, 0)
		}
		m.reloc(&tab, 32, tags.Name, 0)
		m.reloc(&tab, 40, off.Name, 0)
		hdr.Relocs = append(hdr.Relocs, ImageReloc{Off: 16, Sym: tab.Name})
		m.addExtra(hdr, tab, keys, tags, off)
		if es > 0 {
			m.addExtra(elems)
		}
	}
}

// staticHash is the runtime's hash of a static map's key bytes.
func staticHash(p []byte) uint64 {
	const (
		key0 = staticKey0
		key1 = staticKey1
		key2 = staticKey2
		key3 = staticKey3
		key4 = staticKey4
	)
	mix := staticMix
	le := binary.LittleEndian
	r4 := func(b []byte) uint64 { return uint64(le.Uint32(b)) }
	r8 := le.Uint64
	n := len(p)
	seed := uint64(key0)
	var a, b uint64
	switch {
	case n == 0:
		return seed
	case n < 4:
		a = uint64(p[0]) | uint64(p[n>>1])<<8 | uint64(p[n-1])<<16
	case n < 8:
		a, b = r4(p), r4(p[n-4:])
	case n <= 16:
		a, b = r8(p), r8(p[n-8:])
	default:
		off, l := 0, n
		if l > 48 {
			seed1, seed2 := seed, seed
			for ; l > 48; l -= 48 {
				seed = mix(r8(p[off:])^key1, r8(p[off+8:])^seed)
				seed1 = mix(r8(p[off+16:])^key2, r8(p[off+24:])^seed1)
				seed2 = mix(r8(p[off+32:])^key3, r8(p[off+40:])^seed2)
				off += 48
			}
			seed ^= seed1 ^ seed2
		}
		for ; l > 16; l -= 16 {
			seed = mix(r8(p[off:])^key1, r8(p[off+8:])^seed)
			off += 16
		}
		a, b = r8(p[off+l-16:]), r8(p[off+l-8:])
	}
	return mix(key4^uint64(n), mix(a^key1, b^seed))
}

func staticMix(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	return hi ^ lo
}
