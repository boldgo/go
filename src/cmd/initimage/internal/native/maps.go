// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

// Maps: the image holds a map as the runtime's static map
// (internal/runtime/maps/static.go), a header marked static and a
// read-only table of its entries in hash buckets, since a map's hashes
// depend on keys the runtime picks at startup.

import (
	"encoding/binary"
	"fmt"
	"internal/abi"
	"math/bits"
	"slices"
	"sort"
)

const (
	staticWriting = 0x80
	staticWide    = 1 << 16
	mapHeaderSize = 48
	slotsPerGroup = 8
	// maxTableGroups is the most groups a table has (the runtime's
	// maxTableCapacity).
	maxTableGroups = 1024 / slotsPerGroup

	staticKey0 = 0x243f6a8885a308d3
	staticKey1 = 0x13198a2e03707344
	staticKey2 = 0xa4093822299f31d0
	staticKey3 = 0x082efa98ec4e6c89
	staticKey4 = 0x452821e638d01377
)

// mapSym returns the name of the image's map for the map header at p,
// of type t, which the word at at points to.
func (c *conv) mapSym(at, p uint64, t *rtype) (string, bool) {
	if name, ok := c.maps[p]; ok {
		return name, name != ""
	}
	c.maps[p] = ""
	o, _ := c.in.object(p)
	switch {
	case o == nil || o.addr != p:
		c.reject(at, "a map outside the objects the initializers allocated")
		return "", false
	case c.in.fns[o.fn].kept:
		c.reject(at, "a map of "+c.fnName(o.fn)+", which runs at startup")
		return "", false
	}
	hdr := c.bytes(p, mapHeaderSize)
	le := binary.LittleEndian
	used := le.Uint64(hdr)
	dirPtr := le.Uint64(hdr[16:])
	dirLen := le.Uint64(hdr[24:])
	if hdr[34] != 0 {
		c.reject(p+34, "a map being written")
		return "", false
	}
	canHash := staticKey(t.key)
	if used > 0 && !canHash && t.name == "" {
		c.reject(at, "a map of a type made at run time")
		return "", false
	}
	type entry struct{ k, e uint64 }
	var ents []entry
	m := &t.m
	group := func(g uint64) bool {
		ctrl, ok := c.word(g)
		if !ok {
			return false
		}
		for i := range uint64(slotsPerGroup) {
			if byte(ctrl>>(8*i))&0x80 != 0 {
				continue
			}
			k := g + m.keysOff + i*m.keyStride
			e := g + m.elemsOff + i*m.elemStride
			if m.flags&abi.MapIndirectKey != 0 {
				k, _ = c.word(k)
			}
			if m.flags&abi.MapIndirectElem != 0 {
				e, _ = c.word(e)
			}
			ents = append(ents, entry{k, e})
		}
		return true
	}
	// A table or directory that is not one of the objects is memory the
	// map does not own.
	bad := ""
	switch {
	case m.groupSize == 0:
		bad = "of a type the tool cannot read"
	case dirPtr == 0:
	case dirLen == 0:
		if !c.covers(dirPtr, m.groupSize) || !group(dirPtr) {
			bad = fmt.Sprintf("with a group at %#x the tool cannot read", dirPtr)
		}
	case dirLen&(dirLen-1) != 0 || !c.covers(dirPtr, 8*dirLen):
		bad = fmt.Sprintf("with a directory of %d tables at %#x", dirLen, dirPtr)
	default:
		seen := map[uint64]bool{}
		for i := range dirLen {
			tp, _ := c.word(dirPtr + 8*i)
			if tp == 0 || seen[tp] {
				continue
			}
			seen[tp] = true
			data, _ := c.word(tp + 16)
			mask, _ := c.word(tp + 24)
			if !c.covers(tp, 32) || mask >= maxTableGroups || mask&(mask+1) != 0 || !c.covers(data, (mask+1)*m.groupSize) {
				bad = fmt.Sprintf("with a table at %#x of %d groups at %#x", tp, mask+1, data)
				break
			}
			for g := range mask + 1 {
				if !group(data + g*m.groupSize) {
					bad = fmt.Sprintf("with a group at %#x the tool cannot read", data+g*m.groupSize)
					break
				}
			}
			if bad != "" {
				break
			}
		}
	}
	if bad != "" {
		c.reject(at, "a map "+bad)
		return "", false
	}
	if uint64(len(ents)) != used {
		c.reject(at, fmt.Sprintf("a map of %d entries with %d found", used, len(ents)))
		return "", false
	}
	c.n++
	name := fmt.Sprintf("go:initimage.%d", c.n)
	c.maps[p] = name
	n := uint64(len(ents))
	pkg := c.in.fns[o.fn].pkg
	tname := "map[" + t.key.name + "]" + t.elem.name
	hdrSym := &ImageSym{Name: name, Size: mapHeaderSize, Data: make([]byte, mapHeaderSize), Pkg: pkg, Type: tname}
	le.PutUint64(hdrSym.Data, n)
	hdrSym.Data[34] = staticWriting
	// The first write makes dirPtr point to the heap.
	hdrSym.Ptrs = []int64{16}
	c.add(hdrSym)
	if n == 0 {
		return name, true
	}
	kt, et := t.key, t.elem
	ks, es := kt.size, et.size
	type hashed struct {
		entry
		h   uint64
		enc string
	}
	hs := make([]hashed, len(ents))
	buckets := uint64(1)
	if canHash {
		for i, e := range ents {
			hs[i] = hashed{e, c.keyHash(e.k, kt), string(c.bytes(e.k, ks))}
		}
		for buckets < n {
			buckets <<= 1
		}
	} else {
		// The program makes the map ordinary before its initializers
		// run, from its entries in one bucket.
		for i, e := range ents {
			hs[i] = hashed{entry: e, enc: string(c.bytes(e.k, ks))}
		}
		c.unhashed = append(c.unhashed, [2]string{name, "type:" + t.name})
	}
	mask := buckets - 1
	sort.Slice(hs, func(a, b int) bool {
		ba, bb := hs[a].h&mask, hs[b].h&mask
		if ba != bb {
			return ba < bb
		}
		if hs[a].h != hs[b].h {
			return hs[a].h < hs[b].h
		}
		return hs[a].enc < hs[b].enc
	})
	keys := &ImageSym{Name: name + ".k", Size: int64(n * ks), RO: true, Align: int64(max(kt.align(), 1)), Pkg: pkg, Type: tname}
	keys.Data = make([]byte, keys.Size)
	elems := &ImageSym{Name: name + ".e", Size: int64(n * es), RO: true, Align: int64(max(et.align(), 1)), Pkg: pkg, Type: tname}
	elems.Data = make([]byte, elems.Size)
	tags := &ImageSym{Name: name + ".t", Size: int64(n), Data: make([]byte, n), RO: true, Align: 1, Pkg: pkg, Type: tname}
	w := uint64(2)
	if n >= staticWide {
		w = 4
	}
	off := &ImageSym{Name: name + ".o", Size: int64((buckets + 1) * w), RO: true, Align: int64(w), Pkg: pkg, Type: tname}
	off.Data = make([]byte, off.Size)
	count := make([]uint64, buckets+1)
	for i, e := range hs {
		i := uint64(i)
		copy(keys.Data[i*ks:], c.bytes(e.k, ks))
		copy(elems.Data[i*es:], c.bytes(e.e, es))
		tags.Data[i] = byte(e.h >> 56)
		count[e.h&mask+1]++
	}
	for b := range buckets {
		count[b+1] += count[b]
	}
	for b, n := range count {
		if w == 2 {
			le.PutUint16(off.Data[uint64(b)*w:], uint16(n))
		} else {
			le.PutUint32(off.Data[uint64(b)*w:], uint32(n))
		}
	}
	tab := &ImageSym{Name: name + ".s", Size: 48, Data: make([]byte, 48), RO: true, Pkg: pkg, Type: tname}
	le.PutUint64(tab.Data, n)
	le.PutUint64(tab.Data[8:], mask)
	reloc(tab, 16, keys.Name, 0, "")
	if es > 0 {
		reloc(tab, 24, elems.Name, 0, "")
	} else {
		reloc(tab, 24, keys.Name, 0, "")
	}
	reloc(tab, 32, tags.Name, 0, "")
	reloc(tab, 40, off.Name, 0, "")
	reloc(hdrSym, 16, tab.Name, 0, "")
	c.add(tab, keys, tags, off)
	if es > 0 {
		c.add(elems)
	}
	// What the keys and elements point to.
	for i, e := range hs {
		i := uint64(i)
		c.fix(keys, i*ks, e.k, kt)
		c.fix(elems, i*es, e.e, et)
	}
	return name, true
}

// covers reports whether the object at a, one the initializers allocated,
// holds n bytes.
func (c *conv) covers(a, n uint64) bool {
	o, end := c.in.object(a)
	return o != nil && o.addr == a && a+n <= end
}

// keyHash is the runtime's staticTypeHash of the key at a, of type t. A
// struct of one field and an array of one element hash as that field or
// element.
func (c *conv) keyHash(a uint64, t *rtype) uint64 {
	if t.tflag&abi.TFlagRegularMemory != 0 {
		return staticHash(c.bytes(a, t.size))
	}
	h := uint64(staticKey2)
	switch t.kind {
	case abi.String:
		p, _ := c.word(a)
		n, _ := c.word(a + 8)
		if n == 0 {
			return staticHash(nil)
		}
		return staticHash(c.bytes(p, n))
	case abi.Struct:
		if len(t.fields) == 1 && t.fields[0].name != "_" {
			return c.keyHash(a+t.fields[0].off, t.fields[0].typ)
		}
		for _, f := range t.fields {
			if f.name != "_" {
				h = staticMix(h^staticKey1, c.keyHash(a+f.off, f.typ)^staticKey3)
			}
		}
	case abi.Array:
		if t.len == 1 {
			return c.keyHash(a, t.elem)
		}
		for i := range t.len {
			h = staticMix(h^staticKey1, c.keyHash(a+i*t.elem.size, t.elem)^staticKey3)
		}
	}
	return h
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

// listUnhashed writes runtime.imageMaps, the maps whose keys static maps
// cannot hash and their types, which the program makes ordinary before
// its initializers run.
func (c *conv) listUnhashed() {
	if len(c.unhashed) == 0 {
		return
	}
	n := int64(len(c.unhashed))
	list := &ImageSym{Name: "go:initimage.unhashed", Size: 16 * n, Data: make([]byte, 16*n), Pkg: "runtime", Type: "[]runtime.imageMap"}
	for i, m := range c.unhashed {
		reloc(list, uint64(16*i), m[0], 0, "")
		reloc(list, uint64(16*i+8), m[1], 0, "")
		list.Ptrs = append(list.Ptrs, int64(16*i), int64(16*i+8))
	}
	g := &ImageSym{Name: "runtime.imageMaps", Global: true, Size: 24, Data: make([]byte, 24)}
	binary.LittleEndian.PutUint64(g.Data[8:], uint64(n))
	binary.LittleEndian.PutUint64(g.Data[16:], uint64(n))
	reloc(g, 0, list.Name, 0, "")
	c.add(list, g)
}

// hashTrieMap writes into s at off the internal/sync.HashTrieMap at a, of
// type t. Where its entries go in its trie depends on the hash of the run
// that built it: the image holds the trie, but not the map's hash, seed
// or that it is set up, so that the program's first use of the map puts
// the trie's entries in a trie of its own.
func (c *conv) hashTrieMap(s *ImageSym, off, a uint64, t *rtype) {
	for _, f := range t.fields {
		switch f.name {
		case "root":
			c.fix(s, off+f.off, a+f.off, f.typ)
		case "initMu":
			if b := c.bytes(a+f.off, f.typ.size); b == nil || slices.ContainsFunc(b, func(x byte) bool { return x != 0 }) {
				c.reject(a, "an internal/sync.HashTrieMap being set up")
				return
			}
		default:
			clear(s.Data[off+f.off : off+f.off+f.typ.size])
		}
	}
}
