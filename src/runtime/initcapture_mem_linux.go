// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import (
	"internal/abi"
	"internal/goarch"
	"internal/runtime/syscall/linux"
	"internal/stringslite"
	"unsafe"
)

// A capture also records what each initializer function writes and
// allocates: the words it changes in memory that existed before it ran,
// with the values they held, which the kernel's soft-dirty bits find
// against a shadow copy of the program's data and heap; and the objects
// allocated, with their types. At the end it writes them, with the data,
// the heap and the itabs the runtime made, to the report's file plus
// ".mem", for the image tool, which reads the types and symbols from the
// binary.

type captureWriteRec struct {
	task, fn      uint32
	addr, old, nw uintptr
}

type captureAllocRec struct {
	addr, size uintptr
	typ        *_type
	task, fn   uint32
}

// captureTable is an array, outside the heap, of n elements of size
// bytes, which add grows.
type captureTable struct {
	p            unsafe.Pointer
	n, cap, size uintptr
}

func (t *captureTable) add() unsafe.Pointer {
	if t.n == t.cap {
		c := max(2*t.cap, 1<<14)
		p := sysAlloc(c*t.size, &memstats.other_sys, "init capture")
		if p == nil {
			throw("initcapture: out of memory")
		}
		if t.p != nil {
			memmove(p, t.p, t.n*t.size)
			sysFree(t.p, t.cap*t.size, &memstats.other_sys)
		}
		t.p, t.cap = p, c
	}
	t.n++
	return t.at(t.n - 1)
}

func (t *captureTable) at(i uintptr) unsafe.Pointer {
	return add(t.p, i*t.size)
}

// A captureShadow holds a copy of the n bytes at base, as the last sync
// found them.
type captureShadow struct {
	base, n uintptr
	copy    unsafe.Pointer
}

type captureMemState struct {
	on            bool
	pagemap, refs int32
	// shadows holds the data's range, ndata of them, then the heap's
	// arenas.
	shadows  [1 + 64]captureShadow
	nshadows int
	ndata    int
	pm       *[1 << 14]uint64
	allocs   captureTable // of captureAllocRec
	writes   captureTable // of captureWriteRec
	// fnAllocs is allocs.n when the running function started; news
	// holds the [start, end) of the objects it allocated, sorted.
	fnAllocs uintptr
	news     captureTable
}

var captureMem captureMemState

const (
	pagemapPresent   = 1 << 63
	pagemapSoftDirty = 1 << 55
)

// captureMemBegin starts the tracking, if the kernel can.
func captureMemBegin() {
	m := &captureMem
	m.allocs.size = unsafe.Sizeof(captureAllocRec{})
	m.writes.size = unsafe.Sizeof(captureWriteRec{})
	m.news.size = 2 * goarch.PtrSize
	if goarch.PtrSize != 8 || gogetenv("GOINITCAPTUREMEM") == "0" {
		return
	}
	m.pagemap = open(&[]byte("/proc/self/pagemap\x00")[0], _O_RDONLY, 0)
	m.refs = open(&[]byte("/proc/self/clear_refs\x00")[0], _O_WRONLY, 0)
	if m.pagemap < 0 || m.refs < 0 {
		return
	}
	m.pm = (*[1 << 14]uint64)(sysAlloc(unsafe.Sizeof(*m.pm), &memstats.other_sys, "init capture"))
	// The data's sections are next to each other; their pages, one range.
	md := &firstmoduledata
	lo := alignDown(min(md.noptrdata, md.data, md.bss, md.noptrbss), physPageSize)
	hi := alignUp(max(md.enoptrdata, md.edata, md.ebss, md.enoptrbss), physPageSize)
	// A page of them not touched yet holds the binary's contents, not
	// zeros: copy every one, which maps those.
	memmove(m.shadow(lo, hi-lo, false).copy, unsafe.Pointer(lo), hi-lo)
	m.ndata = m.nshadows
	for _, ai := range mheap_.heapArenas {
		m.shadow(arenaBase(ai), heapArenaBytes, true)
	}
	m.on = true
	m.clear()
}

// shadow adds a shadow copy of the n bytes at base, of the pages present
// there now if fill, or zero.
func (m *captureMemState) shadow(base, n uintptr, fill bool) *captureShadow {
	if m.nshadows == len(m.shadows) {
		throw("initcapture: too many arenas")
	}
	s := &m.shadows[m.nshadows]
	m.nshadows++
	s.base, s.n = base, n
	s.copy = sysAlloc(n, &memstats.other_sys, "init capture")
	if s.copy == nil {
		throw("initcapture: out of memory")
	}
	for off := uintptr(0); fill && off < s.n; {
		pm := m.read(s.base+off, (s.n-off)/physPageSize)
		for k, e := range pm {
			if e&pagemapPresent != 0 {
				p := off + uintptr(k)*physPageSize
				memmove(add(s.copy, p), unsafe.Pointer(s.base+p), physPageSize)
			}
		}
		off += uintptr(len(pm)) * physPageSize
	}
	return s
}

// read returns the pagemap entries of up to n pages from p.
func (m *captureMemState) read(p, n uintptr) []uint64 {
	n = min(n, uintptr(len(m.pm)))
	r, _, errno := linux.Syscall6(linux.SYS_PREAD64, uintptr(m.pagemap), uintptr(unsafe.Pointer(m.pm)), n*8, p/physPageSize*8, 0, 0)
	if errno != 0 {
		r = 0
	}
	clear(m.pm[r/8 : n])
	return m.pm[:n]
}

// clear clears the soft-dirty bits.
func (m *captureMemState) clear() {
	four := byte('4')
	write1(uintptr(m.refs), unsafe.Pointer(&four), 1)
}

// sync brings the shadow copies up to date with the pages written since
// the last clear, and if log, records the words changed in what existed
// before the running function did, for it.
func (m *captureMemState) sync(log bool) {
	for _, ai := range mheap_.heapArenas {
		if m.find(arenaBase(ai)) == nil {
			// Fresh from the system: zero before.
			m.shadow(arenaBase(ai), heapArenaBytes, false)
		}
	}
	if log {
		m.sortNews()
	}
	for i := 0; i < m.nshadows; i++ {
		s := &m.shadows[i]
		heap := i >= m.ndata
		for off := uintptr(0); off < s.n; {
			pm := m.read(s.base+off, (s.n-off)/physPageSize)
			for k, e := range pm {
				if e&pagemapSoftDirty == 0 || e&pagemapPresent == 0 {
					continue
				}
				p := s.base + off + uintptr(k)*physPageSize
				if captureFrozenAt(p) {
					// Closed since the last clear, so not written; the
					// kernel may still say it was, for the whole of a
					// mapping changed since.
					continue
				}
				sh := add(s.copy, p-s.base)
				var sp *mspan
				if heap {
					if sp = spanOfHeap(p); sp == nil {
						// Stacks and free pages: not program state.
						memmove(sh, unsafe.Pointer(p), physPageSize)
						continue
					}
				}
				m.diff(p, sh, sp, log)
			}
			off += uintptr(len(pm)) * physPageSize
		}
	}
}

func (m *captureMemState) find(base uintptr) *captureShadow {
	for i := m.ndata; i < m.nshadows; i++ {
		if m.shadows[i].base == base {
			return &m.shadows[i]
		}
	}
	return nil
}

// diff compares the page at p, of the span sp if in the heap, with its
// shadow copy sh, and updates it.
func (m *captureMemState) diff(p uintptr, sh unsafe.Pointer, sp *mspan, log bool) {
	for k := uintptr(0); k < physPageSize; k += goarch.PtrSize {
		nw := *(*uintptr)(unsafe.Pointer(p + k))
		old := (*uintptr)(add(sh, k))
		if nw == *old {
			continue
		}
		if log && !m.isNew(p+k) && (sp == nil && captureGoData(p+k) || sp != nil && captureHeld(sp, p+k)) {
			w := (*captureWriteRec)(m.writes.add())
			w.task, w.fn = uint32(len(capture.tasks)-1), capture.fn
			w.addr, w.old, w.nw = p+k, *old, nw
		}
		*old = nw
	}
}

// captureGoData reports whether a is in the program's data. The pages of
// its sections hold the dynamic linker's tables too, which it fills as it
// binds a C function on its first call. The slots of decoded function
// records are a cache the runtime fills as it needs them, not state.
func captureGoData(a uintptr) bool {
	md := &firstmoduledata
	if lo, hi := md.compactSlots(); lo <= a && a < hi {
		return false
	}
	return md.noptrdata <= a && a < md.enoptrdata || md.data <= a && a < md.edata ||
		md.bss <= a && a < md.ebss || md.noptrbss <= a && a < md.enoptrbss
}

// captureHeld reports whether the word at a, in the span sp, is in an
// object allocated from it. The others hold what the pages held before
// the span took them, such as a freed stack's frames.
func captureHeld(sp *mspan, a uintptr) bool {
	if a >= sp.limit {
		return false
	}
	// A large object's span holds it alone.
	return sp.spanclass.sizeclass() == 0 || !sp.isFree(sp.objIndex(a))
}

// sortNews fills news with the objects the running function allocated.
func (m *captureMemState) sortNews() {
	m.news.n = 0
	for i := m.fnAllocs; i < m.allocs.n; i++ {
		a := (*captureAllocRec)(m.allocs.at(i))
		r := (*[2]uintptr)(m.news.add())
		r[0], r[1] = a.addr, a.addr+a.size
		if a.size == 0 {
			// A tiny object: to the end of its block at most.
			r[1] = alignUp(a.addr+1, maxTinySize)
		}
	}
	// Heapsort by start.
	n := int(m.news.n)
	at := func(i int) *[2]uintptr { return (*[2]uintptr)(m.news.at(uintptr(i))) }
	down := func(i, n int) {
		for {
			c := 2*i + 1
			if c >= n {
				return
			}
			if c+1 < n && at(c + 1)[0] > at(c)[0] {
				c++
			}
			if at(i)[0] >= at(c)[0] {
				return
			}
			*at(i), *at(c) = *at(c), *at(i)
			i = c
		}
	}
	for i := n/2 - 1; i >= 0; i-- {
		down(i, n)
	}
	for i := n - 1; i > 0; i-- {
		*at(0), *at(i) = *at(i), *at(0)
		down(0, i)
	}
}

// isNew reports whether the word at a is in an object the running
// function allocated.
func (m *captureMemState) isNew(a uintptr) bool {
	lo, hi := 0, int(m.news.n)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if (*[2]uintptr)(m.news.at(uintptr(mid)))[0] <= a {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo > 0 && a < (*[2]uintptr)(m.news.at(uintptr(lo - 1)))[1]
}

// captureAlloc records an object allocated while an initializer function
// runs; size is 0 for a tiny one.
func captureAlloc(x unsafe.Pointer, size uintptr, typ *_type) {
	if captureFreeze.shadow {
		captureFreeze.shadowSize = size
		return
	}
	if !captureMem.on || !captureOwnAlloc(typ) {
		return
	}
	a := (*captureAllocRec)(captureMem.allocs.add())
	a.addr, a.size, a.typ = uintptr(x), size, typ
	a.task, a.fn = uint32(len(capture.tasks)-1), capture.fn
}

// captureOwnAlloc reports whether an allocation of typ is the running
// initializer's own, which the capture numbers in the order it makes them:
// one its goroutine makes, of a type the runtime does not define but the
// boxes of values converted to interfaces. Others' and the runtime's, as
// when it has no free g or sudog to reuse, vary in number from run to run,
// with the timing of what else runs.
func captureOwnAlloc(typ *_type) bool {
	if capture.cur == nil || getg() != capture.g {
		return false
	}
	if typ == nil {
		return true
	}
	for k := typ.Kind(); k == abi.Pointer || k == abi.Slice || k == abi.Array; k = typ.Kind() {
		typ = typ.Elem()
	}
	t := toRType(typ)
	u := t.uncommon()
	return u == nil || t.nameOff(u.PkgPath).Name() != "runtime" || stringslite.HasSuffix(t.string(), "InterfacePtr")
}

// captureMemFn starts tracking an initializer function.
func captureMemFn() {
	m := &captureMem
	if !m.on {
		return
	}
	m.sync(false)
	m.clear()
	m.fnAllocs = m.allocs.n
}

// captureMemFnDone records what the initializer function wrote.
func captureMemFnDone() {
	m := &captureMem
	if !m.on {
		return
	}
	m.sync(true)
	m.clear()
}

// captureDecoded is the object size of a dumped chunk of decoded function
// tables, which is neither data nor heap.
const captureDecoded = ^uint64(0)

// captureMemDump writes the program's data, its heap, the objects the
// initializers allocated and what they wrote.
func captureMemDump() {
	m := &captureMem
	if !m.on {
		return
	}
	name := append([]byte(initCapture), ".mem\x00"...)
	fd := open(&name[0], _O_WRONLY|_O_CREAT|_O_TRUNC, 0o644)
	if fd < 0 {
		throw("initcapture: cannot create the memory dump")
	}
	write := func(p unsafe.Pointer, n uintptr) {
		for n > 0 {
			k := write1(uintptr(fd), p, int32(min(n, 1<<20)))
			if k <= 0 {
				throw("initcapture: cannot write the memory dump")
			}
			p, n = add(p, uintptr(k)), n-uintptr(k)
		}
	}
	const bufSize = 1 << 20
	buf := (*[bufSize]byte)(sysAlloc(bufSize, &memstats.other_sys, "init capture"))
	nbuf := uintptr(0)
	flush := func() {
		write(unsafe.Pointer(buf), nbuf)
		nbuf = 0
	}
	out := func(p unsafe.Pointer, n uintptr) {
		if nbuf+n > bufSize {
			flush()
		}
		if n > bufSize {
			write(p, n)
			return
		}
		memmove(unsafe.Pointer(&buf[nbuf]), p, n)
		nbuf += n
	}
	u64 := func(v uint64) { out(unsafe.Pointer(&v), 8) }
	magic := "initcapture mem 3\n"
	out(unsafe.Pointer(unsafe.StringData(magic)), uintptr(len(magic)))
	// Ranges of memory, the data's, the heap's spans in use with the
	// size of their objects, then the chunks of decoded function tables,
	// whose names strings can hold, up to a zero length.
	for i := 0; i < m.ndata; i++ {
		s := &m.shadows[i]
		u64(uint64(s.base))
		u64(uint64(s.n))
		u64(0)
		out(unsafe.Pointer(s.base), s.n)
	}
	for _, ai := range mheap_.heapArenas {
		base := arenaBase(ai)
		for p := base; p < base+heapArenaBytes; {
			sp := spanOf(p)
			if sp == nil || sp.state.get() != mSpanInUse || sp.base() != p {
				p += pageSize
				continue
			}
			n := sp.npages * pageSize
			u64(uint64(p))
			u64(uint64(n))
			u64(uint64(sp.elemsize))
			out(unsafe.Pointer(p), n)
			p += n
		}
	}
	hdr := alignUp(unsafe.Sizeof(compactChunk{}), goarch.PtrSize)
	for c := (*compactChunk)(compactCur.Load()); c != nil; c = c.prev {
		n := hdr + min(c.used.Load(), compactChunkSize-hdr)
		u64(uint64(uintptr(unsafe.Pointer(c))))
		u64(uint64(n))
		u64(captureDecoded)
		out(unsafe.Pointer(c), n)
	}
	u64(0)
	u64(0)
	u64(0)
	t := itabTable
	u64(uint64(t.count))
	for i := uintptr(0); i < t.size; i++ {
		if it := *(**itab)(add(unsafe.Pointer(&t.entries), i*goarch.PtrSize)); it != nil {
			u64(uint64(uintptr(unsafe.Pointer(it))))
			u64(uint64(uintptr(unsafe.Pointer(it.Inter))))
			u64(uint64(uintptr(unsafe.Pointer(it.Type))))
		}
	}
	u64(uint64(m.allocs.n))
	for i := uintptr(0); i < m.allocs.n; i++ {
		a := (*captureAllocRec)(m.allocs.at(i))
		u64(uint64(a.addr))
		u64(uint64(a.size))
		u64(uint64(uintptr(unsafe.Pointer(a.typ))))
		u64(uint64(a.task)<<32 | uint64(a.fn))
	}
	u64(uint64(m.writes.n))
	for i := uintptr(0); i < m.writes.n; i++ {
		w := (*captureWriteRec)(m.writes.at(i))
		u64(uint64(w.task)<<32 | uint64(w.fn))
		u64(uint64(w.addr))
		u64(uint64(w.old))
		u64(uint64(w.nw))
	}
	flush()
	closefd(fd)
}
