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
// The runtime decodes a name on its first use into memory of its own
// outside the heap, after a word that holds its length, and keeps it, so funcName still returns a string without
// allocating, and a name costs a load after that; the table below holds the
// addresses of the decoded names. Decoding takes no locks and does not
// allocate from the heap, so a traceback can decode from any context;
// racing decoders each write a copy, and the first to publish a name wins.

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
//	funcdata     each present one: the first a uvarint, the others the
//	             zigzag varint of their distance from the one before
//
// findfunc decodes a function's record into an _func of the usual layout
// the first time it is asked for it, in memory outside the heap that it
// keeps, so a lookup after that costs about what it does in other modules.
// The word before a decoded record holds its module, and the one before
// that its decoded inline tree, 0 until decoded.
//
// An inline tree is the number of entries, a uvarint, then for each entry
// a uvarint v: if v&1, the entry calls the function an earlier entry,
// v>>1, calls; otherwise v>>2 is the nameOff of the function it calls,
// a funcID byte follows if v&2, then its startLine, a zigzag varint.
// The parentPc follows, the zigzag varint of its distance from the last
// entry's. newInlineUnwinder decodes a tree on first use, as findfunc
// does a record.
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

	const hdr = 2 * goarch.PtrSize
	size := alignUp(hdr+unsafe.Sizeof(_func{})+4*uintptr(npcdata+nfuncdata), goarch.PtrSize)
	mem := compactAlloc(size)
	if mem == 0 {
		return nil
	}
	*(*uintptr)(unsafe.Pointer(mem)) = 0
	*(*uintptr)(unsafe.Pointer(mem + goarch.PtrSize)) = uintptr(unsafe.Pointer(md))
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
	first := true
	for i := range nfuncdata {
		v := ^uint32(0)
		if present&(1<<i) != 0 {
			if first {
				v = r.uvarint()
				first = false
			} else {
				v = prev + uint32(r.varint())
			}
			prev = v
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

// compactInlTree returns the inline tree of f, whose module has compact
// tables and whose encoded tree is at p, or nil if it cannot be decoded.
func compactInlTree(f funcInfo, p unsafe.Pointer) *[1 << 20]inlinedCall {
	slot := (*uintptr)(unsafe.Add(unsafe.Pointer(f._func), -2*goarch.PtrSize))
	if t := atomic.Loaduintptr(slot); t != 0 {
		return (*[1 << 20]inlinedCall)(unsafe.Pointer(t))
	}
	md := f.datap
	if uintptr(p) < md.gofunc || uintptr(p) >= md.epclntab {
		return nil
	}
	r := compactReader{b: unsafe.Slice((*byte)(unsafe.Pointer(md.gofunc)), md.epclntab-md.gofunc), p: uintptr(p) - md.gofunc}
	n := r.uvarint()
	if r.bad || n == 0 || n > 1<<20 {
		return nil
	}
	mem := compactAlloc(uintptr(n) * unsafe.Sizeof(inlinedCall{}))
	if mem == 0 {
		return nil
	}
	t := (*[1 << 20]inlinedCall)(unsafe.Pointer(mem))
	var pc int32
	for i := range n {
		c := &t[i]
		v := r.uvarint()
		if v&1 != 0 {
			k := v >> 1
			if k >= i {
				return nil
			}
			c.funcID, c.nameOff, c.startLine = t[k].funcID, t[k].nameOff, t[k].startLine
		} else {
			c.nameOff = int32(v >> 2)
			if v&2 != 0 {
				c.funcID = abi.FuncID(r.byte())
			}
			c.startLine = r.varint()
		}
		pc += r.varint()
		c.parentPc = pc
	}
	if r.bad {
		return nil
	}
	if !atomic.Casuintptr(slot, 0, mem) {
		return (*[1 << 20]inlinedCall)(unsafe.Pointer(atomic.Loaduintptr(slot)))
	}
	return t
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

// compactPclntab reports whether any module may have compact tables. The
// linker sets it in a program linked with -compactpclntab, and
// moduledataverify1 when it meets a module that has them, so lookups in
// other programs test no more than it.
var compactPclntab bool

func (md *moduledata) compactTabs() bool {
	return compactPclntab && md.pcHeader.magic == abi.CompactPCLnTabMagic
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
		return compactName(p)
	}
	return md.decodeName(i)
}

// decodeName decodes name i of md, publishes it unless another decoder has,
// and returns it, or "" for a table it cannot read.
func (md *moduledata) decodeName(i uintptr) string {
	h := (*pcHeaderCompact)(unsafe.Pointer(md.pcHeader))
	tab := md.funcnametab
	b := i / abi.CompactNameBlock
	first := b * abi.CompactNameBlock
	if 4+4*b+4 > uintptr(len(tab)) {
		return ""
	}
	// Find where the shared prefix and the rest of each name up to i
	// start, then copy name i's bytes from the rests that hold them.
	var shared, rest [abi.CompactNameBlock]uintptr
	n, p := uintptr(0), uintptr(compactUint32(tab, 4+4*b))
	for k := uintptr(0); k <= i-first; k++ {
		s, r, q, ok := compactEntry(tab, p)
		if !ok || s > n {
			return ""
		}
		shared[k], rest[k] = s, q
		n = s + r
		p = q + r
	}
	mem := compactAlloc(alignUp(goarch.PtrSize+n+1, goarch.PtrSize))
	if mem == 0 {
		return ""
	}
	*(*uintptr)(unsafe.Pointer(mem)) = n
	mem += goarch.PtrSize
	for k, need := int(i-first), n; need > 0; k-- {
		if s := shared[k]; s < need {
			memmove(unsafe.Pointer(mem+s), unsafe.Pointer(&tab[rest[k]]), need-s)
			need = s
		}
	}
	slot := (*uintptr)(unsafe.Pointer(md.noptrbss + h.namesOffset + i*goarch.PtrSize))
	atomic.Casuintptr(slot, 0, mem)
	return compactName(atomic.Loaduintptr(slot))
}

// compactName returns the decoded name at p, whose length is in the word
// before it.
func compactName(p uintptr) string {
	return unsafe.String((*byte)(unsafe.Pointer(p)), *(*uintptr)(unsafe.Pointer(p - goarch.PtrSize)))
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

// compactChunk is the memory decoded tables come from, in chunks of
// compactChunkSize that are never freed.
const compactChunkSize = 64 << 10

type compactChunk struct {
	_    sys.NotInHeap
	used atomic.Uintptr // bytes handed out, past the header
}

var compactCur atomic.UnsafePointer // *compactChunk

// compactAlloc returns size bytes of zeroed memory for decoded tables, or 0
// if there is none.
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
