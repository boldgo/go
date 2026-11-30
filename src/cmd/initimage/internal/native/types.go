// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

import (
	"encoding/binary"
	"fmt"
	"internal/abi"
	"strings"
	"unsafe"
)

// The tool runs on the machine the capture ran on, so the runtime's
// type descriptors are laid out as this one's.

// An rtype is a type descriptor of the capture's binary.
type rtype struct {
	addr     uint64
	name     string // its symbol's, without "type:"; "" if made at run time
	size     uint64
	ptrBytes uint64
	tflag    abi.TFlag
	algn     uint8
	kind     abi.Kind
	elem     *rtype // pointer, slice, array, chan and map
	key      *rtype // map
	len      uint64 // array
	fields   []field
	iface    bool // a non-empty interface
	m        mapInfo
	// ptrs are the offsets of its pointer words; ints whether it holds
	// a uintptr.
	ptrs    []uint64
	ints    bool
	closure bool
	done    bool
}

type field struct {
	name string
	typ  *rtype
	off  uint64
}

type mapInfo struct {
	group                                               *rtype
	groupSize, keysOff, keyStride, elemsOff, elemStride uint64
	flags                                               uint32
}

var (
	offSize     = uint64(unsafe.Offsetof(abi.Type{}.Size_))
	offPtrBytes = uint64(unsafe.Offsetof(abi.Type{}.PtrBytes))
	offTFlag    = uint64(unsafe.Offsetof(abi.Type{}.TFlag))
	offAlign    = uint64(unsafe.Offsetof(abi.Type{}.Align_))
	offKind     = uint64(unsafe.Offsetof(abi.Type{}.Kind_))
	typeSize    = uint64(unsafe.Sizeof(abi.Type{}))
)

func (c *conv) typeAt(a uint64) (*rtype, error) {
	if t, ok := c.types[a]; ok {
		return t, nil
	}
	t := &rtype{addr: a}
	c.types[a] = t
	if err := c.decode(t); err != nil {
		delete(c.types, a)
		return nil, err
	}
	return t, nil
}

func (c *conv) decode(t *rtype) error {
	a := t.addr
	b := c.bytes(a, typeSize)
	if b == nil {
		return fmt.Errorf("no type at %#x", a)
	}
	le := binary.LittleEndian
	t.size = le.Uint64(b[offSize:])
	t.ptrBytes = le.Uint64(b[offPtrBytes:])
	t.tflag = abi.TFlag(b[offTFlag])
	t.algn = b[offAlign]
	t.kind = abi.Kind(b[offKind])
	if s, off := c.in.symAt(a); s != nil && off == 0 && strings.HasPrefix(s.name, "type:") {
		t.name = s.name[len("type:"):]
	}
	ptr := func(off uint64) (*rtype, error) {
		p, ok := c.word(a + off)
		if !ok || p == 0 {
			return nil, fmt.Errorf("type at %#x: no element", a)
		}
		return c.typeAt(p)
	}
	var err error
	switch t.kind {
	case abi.Pointer, abi.Slice, abi.Chan:
		t.elem, err = ptr(typeSize)
	case abi.Array:
		if t.elem, err = ptr(typeSize); err == nil {
			l, _ := c.word(a + uint64(unsafe.Offsetof(abi.ArrayType{}.Len)))
			t.len = l
		}
	case abi.Map:
		var mt abi.MapType
		if t.key, err = ptr(uint64(unsafe.Offsetof(mt.Key))); err != nil {
			return err
		}
		if t.elem, err = ptr(uint64(unsafe.Offsetof(mt.Elem))); err != nil {
			return err
		}
		if t.m.group, err = ptr(uint64(unsafe.Offsetof(mt.Group))); err != nil {
			return err
		}
		w := func(off uintptr) uint64 { v, _ := c.word(a + uint64(off)); return v }
		t.m.groupSize = w(unsafe.Offsetof(mt.GroupSize))
		t.m.keysOff = w(unsafe.Offsetof(mt.KeysOff))
		t.m.keyStride = w(unsafe.Offsetof(mt.KeyStride))
		t.m.elemsOff = w(unsafe.Offsetof(mt.ElemsOff))
		t.m.elemStride = w(unsafe.Offsetof(mt.ElemStride))
		t.m.flags = uint32(w(unsafe.Offsetof(mt.Flags)))
	case abi.Struct:
		var st abi.StructType
		fp, _ := c.word(a + uint64(unsafe.Offsetof(st.Fields)))
		n, _ := c.word(a + uint64(unsafe.Offsetof(st.Fields)) + 8)
		var sf abi.StructField
		fs := uint64(unsafe.Sizeof(sf))
		for i := range n {
			p := fp + i*fs
			np, _ := c.word(p + uint64(unsafe.Offsetof(sf.Name)))
			tp, _ := c.word(p + uint64(unsafe.Offsetof(sf.Typ)))
			off, _ := c.word(p + uint64(unsafe.Offsetof(sf.Offset)))
			ft, err := c.typeAt(tp)
			if err != nil {
				return err
			}
			t.fields = append(t.fields, field{name: c.nameAt(np), typ: ft, off: off})
		}
		t.closure = t.tflag&abi.TFlagNamed == 0 && len(t.fields) > 0 &&
			t.fields[0].name == "F" && t.fields[0].off == 0 && t.fields[0].typ.kind == abi.Uintptr
	case abi.Interface:
		var it abi.InterfaceType
		n, _ := c.word(a + uint64(unsafe.Offsetof(it.Methods)) + 8)
		t.iface = n > 0
	}
	return err
}

func (t *rtype) align() uint64 { return uint64(t.algn) }

// nameAt reads an abi.Name: a byte of flags, the length as a varint,
// then the bytes.
func (c *conv) nameAt(a uint64) string {
	if a == 0 {
		return ""
	}
	b := c.bytes(a, 1+binary.MaxVarintLen64)
	if b == nil {
		return ""
	}
	n, k := binary.Uvarint(b[1:])
	s := c.bytes(a+1+uint64(k), n)
	return string(s)
}

// layout fills in t's pointer words, as the compiler's ptrmask has them,
// and whether it holds a uintptr.
func (c *conv) layout(t *rtype) {
	if t.done {
		return
	}
	t.done = true
	switch t.kind {
	case abi.Pointer, abi.UnsafePointer, abi.Func, abi.Chan, abi.Map, abi.String, abi.Slice:
		t.ptrs = []uint64{0}
	case abi.Interface:
		// The type or itab word is not one: it points to static data.
		t.ptrs = []uint64{8}
	case abi.Uintptr:
		t.ints = true
	case abi.Array:
		c.layout(t.elem)
		t.ints = t.elem.ints && t.len > 0
		if len(t.elem.ptrs) > 0 {
			for i := range t.len {
				for _, p := range t.elem.ptrs {
					t.ptrs = append(t.ptrs, i*t.elem.size+p)
				}
			}
		}
	case abi.Struct:
		for _, f := range t.fields {
			c.layout(f.typ)
			t.ints = t.ints || f.typ.ints
			for _, p := range f.typ.ptrs {
				t.ptrs = append(t.ptrs, f.off+p)
			}
		}
	}
}

// staticKey reports whether non-empty maps keyed by t can be static: the
// runtime hashes keys made of strings, integers and bools.
func staticKey(t *rtype) bool {
	switch t.kind {
	case abi.String, abi.Bool, abi.Int, abi.Int8, abi.Int16, abi.Int32, abi.Int64,
		abi.Uint, abi.Uint8, abi.Uint16, abi.Uint32, abi.Uint64, abi.Uintptr:
		return true
	case abi.Struct:
		for _, f := range t.fields {
			if f.name != "_" && !staticKey(f.typ) {
				return false
			}
		}
		return true
	case abi.Array:
		return staticKey(t.elem)
	}
	return false
}
