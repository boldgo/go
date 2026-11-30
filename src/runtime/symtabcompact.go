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
// returns a string without allocating, and a name costs a load after that;
// the table below holds the addresses of the decoded names. Decoding takes
// no locks and does not allocate from the heap, so a traceback can decode
// from any context; racing decoders each write a copy, and the first to
// publish a name wins.

// The function records are compact too. The pc-to-function table is as
// usual, but a function's offset there is that of its record in this
// form, entryOff left out:
//
//	nameOff      uvarint
//	args         zigzag varint
//	deferreturn  uvarint
//	pcsp         uvarint
//	pcfile       zigzag varint, from pcsp
//	pcln         zigzag varint, from pcfile
//	npcdata      uvarint
//	pcdata       uvarint each: 0 for none, else 1 + the zigzag of its
//	             distance from the last one present, or from pcln
//	cuOffset     uvarint, plus 1
//	startLine    zigzag varint
//	funcID, flag a byte each
//	nfuncdata    uvarint
//	present      uvarint, a bit for each funcdata that is not ^0
//	funcdata     uint32 each present one
//
// findfunc decodes a function's record into an _func of the usual layout
// the first time it is asked for it, in memory outside the heap that it
// keeps, so a lookup after that costs about what it does in other modules.
// The word before a decoded record holds its module.
//
// The linker leaves a table in .noptrbss for the addresses of the decoded
// records and names: a uintptr for each function, at funcsOffset from the
// start of .noptrbss, and one for each name, at namesOffset; 0 until
// decoded. An external linker moves .noptrbss as a whole.

// pcHeaderCompact is the header of a module whose magic is
// abi.CompactPCLnTabMagic. Keep in sync with cmd/link and debug/gosym.
type pcHeaderCompact struct {
	pcHeader
	funcsOffset uintptr // offset to the decoded records from moduledata.noptrbss
	namesOffset uintptr // offset to the decoded names from moduledata.noptrbss
	nnames      uintptr // number of names
}

// decodeFunc decodes the record of function idx of md, which has compact
// tables, and publishes it in slot, unless another decoder has. It returns
// the record, or nil if it cannot be decoded.
func (md *moduledata) decodeFunc(idx uint32, slot *uintptr) *_func {
	r := compactReader{b: md.pclntable, p: uintptr(md.ftab[idx].funcoff)}
	nameOff := int32(r.uvarint())
	args := r.varint()
	deferreturn := r.uvarint()
	pcsp := r.uvarint()
	pcfile := pcsp + uint32(r.varint())
	pcln := pcfile + uint32(r.varint())
	npcdata := r.uvarint()
	if r.bad || npcdata > 1<<10 {
		return nil
	}
	pcdata := r.p
	for range npcdata {
		r.uvarint()
	}
	cuOffset := r.uvarint() - 1
	startLine := r.varint()
	funcID := abi.FuncID(r.byte())
	flag := abi.FuncFlag(r.byte())
	nfuncdata := r.uvarint()
	present := r.uvarint()
	if r.bad || nfuncdata > 32 {
		return nil
	}

	const hdr = goarch.PtrSize
	size := alignUp(hdr+unsafe.Sizeof(_func{})+4*uintptr(npcdata+nfuncdata), goarch.PtrSize)
	mem := compactAlloc(size)
	if mem == 0 {
		return nil
	}
	*(*uintptr)(unsafe.Pointer(mem)) = uintptr(unsafe.Pointer(md))
	f := (*_func)(unsafe.Pointer(mem + hdr))
	f.entryOff = md.ftab[idx].entryoff
	f.nameOff = nameOff
	f.args = args
	f.deferreturn = deferreturn
	f.pcsp, f.pcfile, f.pcln = pcsp, pcfile, pcln
	f.npcdata = npcdata
	f.cuOffset = cuOffset
	f.startLine = startLine
	f.funcID, f.flag = funcID, flag
	f.nfuncdata = uint8(nfuncdata)
	w := mem + hdr + unsafe.Sizeof(_func{})
	funcdata := r.p
	r.p = pcdata
	prev := pcln
	for range npcdata {
		v := uint32(0)
		if d := r.uvarint(); d != 0 {
			d--
			v = prev + uint32(int32(d>>1)^-int32(d&1))
			prev = v
		}
		*(*uint32)(unsafe.Pointer(w)) = v
		w += 4
	}
	r.p = funcdata
	for i := range nfuncdata {
		v := ^uint32(0)
		if present&(1<<i) != 0 {
			v = r.uint32()
		}
		*(*uint32)(unsafe.Pointer(w)) = v
		w += 4
	}
	if r.bad {
		return nil
	}
	if !atomic.Casuintptr(slot, 0, uintptr(unsafe.Pointer(f))) {
		// Another thread finished first; the copy stays unused.
		return (*_func)(unsafe.Pointer(atomic.Loaduintptr(slot)))
	}
	return f
}

// compactModule returns the module of a record decodeFunc decoded.
func compactModule(f *_func) *moduledata {
	return *(**moduledata)(unsafe.Add(unsafe.Pointer(f), -goarch.PtrSize))
}

// compactReader reads a compact table; bad records that it ran off it.
type compactReader struct {
	b   []byte
	p   uintptr
	bad bool
}

func (r *compactReader) uvarint() uint32 {
	v, q, ok := compactVarint(r.b, r.p)
	if !ok {
		r.bad = true
		return 0
	}
	r.p = q
	return uint32(v)
}

func (r *compactReader) varint() int32 {
	u := r.uvarint()
	return int32(u>>1) ^ -int32(u&1)
}

func (r *compactReader) byte() byte {
	if r.p >= uintptr(len(r.b)) {
		r.bad = true
		return 0
	}
	r.p++
	return r.b[r.p-1]
}

func (r *compactReader) uint32() uint32 {
	if r.p+4 > uintptr(len(r.b)) {
		r.bad = true
		return 0
	}
	var v uint32
	if goarch.BigEndian {
		v = uint32(r.b[r.p])<<24 | uint32(r.b[r.p+1])<<16 | uint32(r.b[r.p+2])<<8 | uint32(r.b[r.p+3])
	} else {
		v = uint32(r.b[r.p]) | uint32(r.b[r.p+1])<<8 | uint32(r.b[r.p+2])<<16 | uint32(r.b[r.p+3])<<24
	}
	r.p += 4
	return v
}

func (md *moduledata) compactTabs() bool {
	return md.pcHeader.magic == abi.CompactPCLnTabMagic
}

// compactFuncName returns the name of index nameOff. md must have compact
// tables.
func (md *moduledata) compactFuncName(nameOff int32) string {
	h := (*pcHeaderCompact)(unsafe.Pointer(md.pcHeader))
	i := uintptr(nameOff - 1)
	if i >= h.nnames {
		return ""
	}
	if p := atomic.Loaduintptr((*uintptr)(unsafe.Pointer(md.noptrbss + h.namesOffset + i*goarch.PtrSize))); p != 0 {
		return gostringnocopy((*byte)(unsafe.Pointer(p)))
	}
	return md.decodeName(i)
}

// decodeName decodes the block of name i of md, publishes the names in it
// no one has yet, and returns name i, or "" for a table it cannot read.
func (md *moduledata) decodeName(i uintptr) string {
	h := (*pcHeaderCompact)(unsafe.Pointer(md.pcHeader))
	tab := md.funcnametab
	slots := md.noptrbss + h.namesOffset
	b := i / abi.CompactNameBlock
	first := b * abi.CompactNameBlock
	last := min(first+abi.CompactNameBlock, h.nnames)
	if 4+4*b+4 > uintptr(len(tab)) {
		return ""
	}
	start := uintptr(compactUint32(tab, 4+4*b))
	// Size the names first.
	size, prev, p := uintptr(0), uintptr(0), start
	for k := first; k < last; k++ {
		shared, rest, q, ok := compactEntry(tab, p)
		if !ok || shared > prev {
			return ""
		}
		prev = shared + rest
		size += prev + 1
		p = q + rest
	}
	mem := compactAlloc(alignUp(size, goarch.PtrSize))
	if mem == 0 {
		return ""
	}
	w, last0, p := mem, uintptr(0), start
	for k := first; k < last; k++ {
		shared, rest, q, _ := compactEntry(tab, p)
		if shared > 0 {
			memmove(unsafe.Pointer(w), unsafe.Pointer(last0), shared)
		}
		memmove(unsafe.Pointer(w+shared), unsafe.Pointer(&tab[q]), rest)
		*(*byte)(unsafe.Pointer(w + shared + rest)) = 0
		atomic.Casuintptr((*uintptr)(unsafe.Pointer(slots+k*goarch.PtrSize)), 0, w)
		last0 = w
		w += shared + rest + 1
		p = q + rest
	}
	return gostringnocopy((*byte)(unsafe.Pointer(atomic.Loaduintptr((*uintptr)(unsafe.Pointer(slots + i*goarch.PtrSize))))))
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
