// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import (
	"internal/abi"
	"internal/goarch"
	"internal/runtime/atomic"
	"internal/runtime/sys"
	"unsafe"
)

// A module linked with -compactpclntab holds its function names sorted
// and front-coded, in blocks of abi.CompactNameBlock. The table is the
// number of names and the offset of each block, uint32s, then the blocks:
// for each name the length of the prefix it shares with the name before it
// (0 for a block's first), the length of the rest, both varints, and the
// rest's bytes. A function's nameOff is its name's index, from 1.
//
// The runtime decodes a block on the first use of one of its names into
// memory of its own outside the heap and keeps it, so funcName still
// returns a string without allocating, and a name costs a load after that.
// Decoding takes no locks and does not allocate from the heap, so a
// traceback can decode from any context; racing decoders each write a
// copy, and the first to publish a name wins.

// compactNames records the decoded names of a module.
type compactNames struct {
	_     sys.NotInHeap
	datap *moduledata
	next  *compactNames
	n     uintptr
	// names is the address of a uintptr for each name: the address of
	// its NUL-terminated bytes, or 0 until it is decoded.
	names uintptr
}

func (t *compactNames) name(i uintptr) *uintptr {
	return (*uintptr)(unsafe.Pointer(t.names + i*goarch.PtrSize))
}

// compactNamesList is the list of modules whose names have been decoded.
var compactNamesList atomic.UnsafePointer // *compactNames

func (md *moduledata) compactTabs() bool {
	return md.pcHeader.magic == abi.CompactPCLnTabMagic
}

// compactFuncName returns the name of index nameOff. md must have compact
// tables.
func (md *moduledata) compactFuncName(nameOff int32) string {
	t := md.compactNames()
	if t == nil || nameOff <= 0 || uintptr(nameOff) > t.n {
		return ""
	}
	i := uintptr(nameOff) - 1
	if p := atomic.Loaduintptr(t.name(i)); p != 0 {
		return gostringnocopy((*byte)(unsafe.Pointer(p)))
	}
	t.decode(md.funcnametab, i/abi.CompactNameBlock)
	if p := atomic.Loaduintptr(t.name(i)); p != 0 {
		return gostringnocopy((*byte)(unsafe.Pointer(p)))
	}
	return ""
}

// compactNames returns md's decoded names, or nil if there is no memory
// for them.
func (md *moduledata) compactNames() *compactNames {
	for t := (*compactNames)(compactNamesList.Load()); t != nil; t = t.next {
		if t.datap == md {
			return t
		}
	}
	tab := md.funcnametab
	if len(tab) < 4 {
		return nil
	}
	n := uintptr(compactUint32(tab, 0))
	size := unsafe.Sizeof(compactNames{}) + n*goarch.PtrSize
	mem := sysAlloc(size, &memstats.other_sys, "pclntab")
	if mem == nil {
		return nil
	}
	t := (*compactNames)(mem)
	t.datap, t.n = md, n
	t.names = uintptr(mem) + unsafe.Sizeof(compactNames{})
	for {
		head := compactNamesList.Load()
		for o := (*compactNames)(head); o != nil; o = o.next {
			if o.datap == md {
				// Another thread finished first.
				sysFree(mem, size, &memstats.other_sys)
				return o
			}
		}
		t.next = (*compactNames)(head)
		if compactNamesList.CompareAndSwapNoWB(head, mem) {
			return t
		}
	}
}

// decode decodes block b of tab, the module's name table, and publishes
// the names no one has yet. It gives up on a table it cannot read.
func (t *compactNames) decode(tab []byte, b uintptr) {
	first := b * abi.CompactNameBlock
	last := min(first+abi.CompactNameBlock, t.n)
	if 4+4*b+4 > uintptr(len(tab)) {
		return
	}
	start := uintptr(compactUint32(tab, 4+4*b))
	// Size the names first.
	size, prev, p := uintptr(0), uintptr(0), start
	for k := first; k < last; k++ {
		shared, rest, q, ok := compactEntry(tab, p)
		if !ok || shared > prev {
			return
		}
		prev = shared + rest
		size += prev + 1
		p = q + rest
	}
	mem := compactAlloc(size)
	if mem == 0 {
		return
	}
	w, last0, p := mem, uintptr(0), start
	for k := first; k < last; k++ {
		shared, rest, q, _ := compactEntry(tab, p)
		if shared > 0 {
			memmove(unsafe.Pointer(w), unsafe.Pointer(last0), shared)
		}
		memmove(unsafe.Pointer(w+shared), unsafe.Pointer(&tab[q]), rest)
		*(*byte)(unsafe.Pointer(w + shared + rest)) = 0
		atomic.Casuintptr(t.name(k), 0, w)
		last0 = w
		w += shared + rest + 1
		p = q + rest
	}
}

// compactEntry reads the entry at p of tab: the lengths of the shared
// prefix and the rest, and where the rest starts.
func compactEntry(tab []byte, p uintptr) (shared, rest, q uintptr, ok bool) {
	if shared, p, ok = compactVarint(tab, p); !ok {
		return 0, 0, 0, false
	}
	if rest, p, ok = compactVarint(tab, p); !ok || rest > uintptr(len(tab))-p {
		return 0, 0, 0, false
	}
	return shared, rest, p, true
}

func compactVarint(tab []byte, p uintptr) (v, q uintptr, ok bool) {
	for shift := uintptr(0); p < uintptr(len(tab)) && shift <= 28; shift += 7 {
		c := tab[p]
		p++
		v |= uintptr(c&0x7f) << shift
		if c&0x80 == 0 {
			return v, p, true
		}
	}
	return 0, 0, false
}

func compactUint32(tab []byte, off uintptr) uint32 {
	return *(*uint32)(unsafe.Pointer(&tab[off]))
}

// compactChunk is the memory decoded names come from, in chunks of
// compactChunkSize that are never freed.
const compactChunkSize = 64 << 10

type compactChunk struct {
	_    sys.NotInHeap
	used atomic.Uintptr // bytes handed out, past the header
}

var compactCur atomic.UnsafePointer // *compactChunk

// compactAlloc returns size bytes for decoded names, or 0 if there is no
// memory.
func compactAlloc(size uintptr) uintptr {
	hdr := alignUp(unsafe.Sizeof(compactChunk{}), goarch.PtrSize)
	if size > compactChunkSize-hdr {
		mem := sysAlloc(size, &memstats.other_sys, "pclntab")
		return uintptr(mem)
	}
	for {
		c := (*compactChunk)(compactCur.Load())
		if c != nil {
			if end := c.used.Add(size); end <= compactChunkSize-hdr {
				return uintptr(unsafe.Pointer(c)) + hdr + end - size
			}
		}
		mem := sysAlloc(compactChunkSize, &memstats.other_sys, "pclntab")
		if mem == nil {
			return 0
		}
		if !compactCur.CompareAndSwapNoWB(unsafe.Pointer(c), mem) {
			sysFree(mem, compactChunkSize, &memstats.other_sys)
		}
	}
}
