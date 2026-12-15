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

// The filetab holds the file names in the same form, sorted, and the
// cutab the index there of each file, decoded on first use too.
//
// The function records are compact too. The pc-to-function table holds
// only the functions' entry offsets, uint32s, and one past the last, then
// the offset of the record of every abi.CompactFuncGroup'th function;
// the records follow one another, each in this form, entryOff left out:
//
//	nameOff      uvarint
//	h            a byte: npcdata, or 7 for a uvarint npcdata after h, in
//	             bits 0-2; if bit 3, deferreturn is not 0; if bits 4 and
//	             5, funcID and flag are not 0; cuOffset is 0 if bit 6,
//	             else ^0; if bit 7, the pc-line table is joint (below)
//	args         zigzag varint
//	deferreturn  uvarint, if h says
//	pcsp         uvarint
//	file         uvarint v: if v&1, the function has no pc-file table
//	             and v>>1 is its file; otherwise v>>1 is the zigzag of
//	             pcfile's distance from pcsp
//	pcln         zigzag varint, from pcfile, or from pcsp if no pcfile
//	pcdata       uvarint each: 0 for none, else 1 + the zigzag of its
//	             distance from the last one present, or from pcln
//	startLine    zigzag varint
//	funcID, flag a byte each, if h says
//	present      uvarint, a bit for each funcdata that is not ^0, the
//	             last of which is the last funcdata
//	funcdata     each present one: the first a uvarint, the others the
//	             zigzag varint of their distance from the one before
//
// The linker lays out a function's pc-value tables in the order of these
// fields, so their distances are short. It numbers files across the
// program, the most used first, rather than in each CU: the cutab holds
// the offset in the filetab of each file, and functions have the one CU.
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
// a funcID byte follows if v&2, then its startLine, a zigzag varint, and
// if the function has no pc-file table, the file of the function it
// calls, a uvarint. The parentPc follows, the zigzag varint of its
// distance from the last entry's. newInlineUnwinder decodes a tree on
// first use, as findfunc does a record, into the usual layout, after the
// files of its entries in reverse order.
//
// The value of the pc-line table at a pc is the line relative to the
// start line of the function the pc is in: the innermost function
// inlined there, by the pc-inline table, or the function itself. A
// function without a pc-file table has its code, at every pc, in the file
// of the function the pc is in. Most do, and their lines vary less this
// way.
//
// A function with an inline tree has a joint pc-line table, which holds
// its pc-inline table too, so that the two share the pcs where values
// change: for each change a uvarint w, the zigzag of the line's change
// shifted left 1 and ORed with 1 if the inline index changes too, then if
// it does the zigzag varint of that change, then the uvarint length of the
// run, as in other tables; the line and the index start at -1, and w is 0
// only at the start or the end. Its decoded record has pcdata
// PCDATA_InlTreeIndex equal to pcln, and pcdatavalue1 reads the index from
// the joint table.
//
// The linker leaves a table in .noptrbss for the addresses of the decoded
// records and names: a uintptr for each function, at funcsOffset from the
// start of .noptrbss, one for each name, at namesOffset, and one for each
// file name after them; 0 until decoded. An external linker moves
// .noptrbss as a whole.

// pcHeaderCompact is the header of a module whose magic is
// abi.CompactPCLnTabMagic. Keep in sync with cmd/link and debug/gosym.
type pcHeaderCompact struct {
	pcHeader
	funcsOffset    uintptr // offset to the decoded records from moduledata.noptrbss
	namesOffset    uintptr // offset to the decoded names from moduledata.noptrbss
	nnames         uintptr // number of names
	funcdataOffset uintptr // offset to the funcdata from pcHeader, for debug/gosym
}

// compactOwnFile marks the pcfile of a decoded record whose function has
// no pc-file table; the rest of it is the function's file.
const compactOwnFile = 1 << 31

// decodeFunc decodes the record of function idx of md, which has compact
// tables, and publishes it in slot, unless another decoder has. It returns
// the record, or nil if it cannot be decoded.
func (md *moduledata) decodeFunc(idx uint32, slot *uintptr) *_func {
	r := compactReader{b: md.pclntable, p: uintptr(compactUint32(md.pclntable, 4*uintptr(uint32(md.pcHeader.nfunc)+1+idx/abi.CompactFuncGroup)))}
	for range idx % abi.CompactFuncGroup {
		r.skipRecord()
	}
	nameOff := int32(r.uvarint())
	h := r.byte()
	npcdata := uint32(h & 7)
	if npcdata == 7 {
		npcdata = r.uvarint()
	}
	args := r.varint()
	var deferreturn uint32
	if h&(1<<3) != 0 {
		deferreturn = r.uvarint()
	}
	pcsp := r.uvarint()
	pcfile, prevTab := pcsp, pcsp
	if v := r.uvarint(); v&1 != 0 {
		pcfile = compactOwnFile | v>>1
	} else {
		pcfile += uint32(int32(v>>2) ^ -int32(v>>1&1))
		prevTab = pcfile
	}
	pcln := prevTab + uint32(r.varint())
	if r.bad || npcdata > 1<<10 {
		return nil
	}
	pcdata := r.p
	for range npcdata {
		r.uvarint()
	}
	cuOffset := ^uint32(0)
	if h&(1<<6) != 0 {
		cuOffset = 0
	}
	startLine := r.varint()
	var funcID abi.FuncID
	if h&(1<<4) != 0 {
		funcID = abi.FuncID(r.byte())
	}
	var flag abi.FuncFlag
	if h&(1<<5) != 0 {
		flag = abi.FuncFlag(r.byte())
	}
	present := r.uvarint()
	nfuncdata := uint32(sys.Len64(uint64(present)))
	if r.bad {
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
	e, _ := md.entryOffs()
	f.entryOff = e[idx]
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
	for i := range npcdata {
		v := uint32(0)
		if d := r.uvarint(); d != 0 {
			d--
			v = prev + uint32(int32(d>>1)^-int32(d&1))
			prev = v
		}
		if i == abi.PCDATA_InlTreeIndex && h&(1<<7) != 0 {
			v = pcln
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

// skipRecord moves r past the record at it.
func (r *compactReader) skipRecord() {
	r.skip(1)
	h := r.byte()
	n := uint32(h & 7)
	if n == 7 {
		n = r.uvarint()
	}
	// args, deferreturn, pcsp, file, pcln, the pcdata and startLine
	r.skip(n + uint32(h>>3&1) + 5)
	r.p += uintptr(h>>4&1 + h>>5&1)
	r.skip(uint32(sys.OnesCount64(uint64(r.uvarint()))))
}

// skip moves r past n varints.
func (r *compactReader) skip(n uint32) {
	for ; n > 0; r.p++ {
		if r.p >= uintptr(len(r.b)) {
			r.bad = true
			return
		}
		if r.b[r.p] < 0x80 {
			n--
		}
	}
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
	files := f.pcfile&compactOwnFile != 0
	var filesSize uintptr
	if files {
		filesSize = uintptr(n) * 4
	}
	mem := compactAlloc(filesSize + uintptr(n)*unsafe.Sizeof(inlinedCall{}))
	if mem == 0 {
		return nil
	}
	t := (*[1 << 20]inlinedCall)(unsafe.Pointer(mem + filesSize))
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
			if files {
				*compactInlFile(t, int32(i)) = *compactInlFile(t, int32(k))
			}
		} else {
			c.nameOff = int32(v >> 2)
			if v&2 != 0 {
				c.funcID = abi.FuncID(r.byte())
			}
			c.startLine = r.varint()
			if files {
				*compactInlFile(t, int32(i)) = int32(r.uvarint())
			}
		}
		pc += r.varint()
		c.parentPc = pc
	}
	if r.bad {
		return nil
	}
	if !atomic.Casuintptr(slot, 0, uintptr(unsafe.Pointer(t))) {
		return (*[1 << 20]inlinedCall)(unsafe.Pointer(atomic.Loaduintptr(slot)))
	}
	return t
}

// compactInlFile returns the file of entry i of t, a decoded inline tree
// of a function without a pc-file table.
func compactInlFile(t *[1 << 20]inlinedCall, i int32) *int32 {
	return (*int32)(unsafe.Add(unsafe.Pointer(t), -4*(int(i)+1)))
}

// compactFuncline is funcline1 for a module with compact tables.
func compactFuncline(f funcInfo, targetpc uintptr, strict bool) (file string, line int32) {
	rel, idx, ok := compactLineInl(f, targetpc, strict)
	if !ok {
		return "?", 0
	}
	base := f.startLine
	ownFile := f.pcfile&compactOwnFile != 0
	fileno := int32(f.pcfile &^ compactOwnFile)
	if idx >= 0 {
		t := compactInlTree(f, funcdata(f, abi.FUNCDATA_InlTree))
		if t == nil {
			return "?", 0
		}
		base = t[idx].startLine
		if ownFile {
			fileno = *compactInlFile(t, idx)
		}
	}
	if !ownFile {
		fileno, _ = pcvalue(f, f.pcfile, targetpc, strict)
	}
	if fileno < 0 {
		return "?", 0
	}
	return funcfile(f, fileno), base + rel
}

// compactLineInl returns the values of the pc-line and pc-inline tables
// of f, whose module has compact tables, at targetpc, and whether the
// pc-line table has a value there.
func compactLineInl(f funcInfo, targetpc uintptr, strict bool) (line, inl int32, ok bool) {
	if f.npcdata <= abi.PCDATA_InlTreeIndex || f.pcln == 0 || pcdatastart(f, abi.PCDATA_InlTreeIndex) != f.pcln {
		line, pc := pcvalue(f, f.pcln, targetpc, strict)
		return line, pcdatavalue1(f, abi.PCDATA_InlTreeIndex, targetpc, false), pc != 0
	}
	p := f.datap.pctab[f.pcln:]
	pc := f.entry()
	line, inl = -1, -1
	for first := true; ; first = false {
		n, w := readvarint(p)
		if w == 0 && !first {
			return 0, -1, false
		}
		p = p[n:]
		line += int32(-(w >> 1 & 1) ^ (w >> 2))
		if w&1 != 0 {
			n, d := readvarint(p)
			p = p[n:]
			inl += int32(-(d & 1) ^ (d >> 1))
		}
		n, d := readvarint(p)
		p = p[n:]
		pc += uintptr(d * sys.PCQuantum)
		if targetpc < pc {
			return line, inl, true
		}
	}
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

// compactSlots returns the bounds of md's slots of decoded records and
// names, empty if md has no compact tables.
func (md *moduledata) compactSlots() (lo, hi uintptr) {
	if !md.compactTabs() {
		return 0, 0
	}
	h := (*pcHeaderCompact)(unsafe.Pointer(md.pcHeader))
	return md.noptrbss + h.funcsOffset, md.noptrbss + h.namesOffset + (h.nnames+uintptr(h.nfiles))*goarch.PtrSize
}

// compactFuncName returns the name of index nameOff. md must have compact
// tables.
func (md *moduledata) compactFuncName(nameOff int32) string {
	h := (*pcHeaderCompact)(unsafe.Pointer(md.pcHeader))
	i := uintptr(nameOff - 1)
	if i >= h.nnames {
		return ""
	}
	slot := (*uintptr)(unsafe.Pointer(md.noptrbss + h.namesOffset + i*goarch.PtrSize))
	if p := atomic.Loaduintptr(slot); p != 0 {
		return compactName(p)
	}
	return decodeName(md.funcnametab, i, slot)
}

// compactFile returns the name of file fileno of md, which has compact
// tables, or "?" if it has none.
func (md *moduledata) compactFile(fileno uint32) string {
	h := (*pcHeaderCompact)(unsafe.Pointer(md.pcHeader))
	if fileno >= uint32(len(md.cutab)) {
		return "?"
	}
	i := uintptr(md.cutab[fileno])
	if i >= uintptr(h.nfiles) {
		return "?"
	}
	slot := (*uintptr)(unsafe.Pointer(md.noptrbss + h.namesOffset + (h.nnames+i)*goarch.PtrSize))
	if p := atomic.Loaduintptr(slot); p != 0 {
		return compactName(p)
	}
	if s := decodeName(md.filetab, i, slot); s != "" {
		return s
	}
	return "?"
}

// decodeName decodes name i of tab, a table of names in the form of the
// function names, publishes it in slot unless another decoder has, and
// returns it, or "" for a table it cannot read.
func decodeName(tab []byte, i uintptr, slot *uintptr) string {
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

	prev *compactChunk // the chunk before, for an init capture's dump
}

var compactCur atomic.UnsafePointer // *compactChunk

// compactAlloc returns size bytes of zeroed memory for decoded tables, or 0
// if there is none. The memory is pointer-aligned: records start with
// slots read atomically, which must be aligned on arm64.
func compactAlloc(size uintptr) uintptr {
	size = alignUp(size, goarch.PtrSize)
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
		(*compactChunk)(mem).prev = c
		if !compactCur.CompareAndSwapNoWB(unsafe.Pointer(c), mem) {
			sysFree(mem, compactChunkSize, &memstats.other_sys)
		}
	}
}
