// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import (
	"internal/runtime/gc"
	"internal/runtime/syscall/linux"
	"internal/stringslite"
	"unsafe"
)

// A capture run can also find which initializer functions read state an
// earlier one that runs at startup can reach, which the image must not
// hold what they did with. The image tool writes that state to a plan,
// which GOINITCAPTUREFREEZE names: each frozen object by its place in the
// order of allocation, and the function from which on it is frozen. The
// linker lays out the frozen globals the plan names on pages of their own,
// by the function from which they are frozen, and sets captureFrozen to
// their ranges; the run allocates each frozen object on pages of its own.
// While a function the image holds runs, the pages of what is frozen by
// then are closed, and its first touch of them is what it did.
//
// The plan's lines are "n allocations", "a from seq size hash" for each
// frozen object, by seq, with the hash of its type, "k fn ..." for each
// function that runs at startup, in order, and "g from name" for the
// linker. Functions are numbered in the order they run.

// captureFrozen, which the linker sets, holds triples: from, start, end.
var captureFrozen []uintptr

type captureFrozenObj struct {
	seq, from, size, hash uintptr
}

type captureFrozenRange struct {
	lo, hi, from uintptr
	closed       bool
}

var captureFreeze struct {
	on      bool
	closed  bool    // some range is closed
	idx     uintptr // the running function's number
	nallocs uintptr
	objs    captureTable // of captureFrozenObj, by seq
	next    uintptr      // the next of objs to allocate
	kept    captureTable // of uintptr, in order
	kpos    uintptr
	ranges  captureTable // of captureFrozenRange
	// bad is one more than the first frozen object whose size or type is
	// not the plan's: this run went another way. badSize and badHash are
	// what this run has for it.
	bad, badSize, badHash uintptr
}

// captureFreezeBegin reads the plan, if there is one.
func captureFreezeBegin() {
	f := &captureFreeze
	f.objs.size = unsafe.Sizeof(captureFrozenObj{})
	f.kept.size = unsafe.Sizeof(uintptr(0))
	f.ranges.size = unsafe.Sizeof(captureFrozenRange{})
	path := gogetenv("GOINITCAPTUREFREEZE")
	if path == "" {
		return
	}
	// The program sees the environment of the run the plan came from.
	for i, kv := range envs {
		if stringslite.HasPrefix(kv, "GOINITCAPTUREFREEZE=") {
			copy(envs[i:], envs[i+1:])
			envs = envs[:len(envs)-1]
			break
		}
	}
	if physPageSize > pageSize || !captureMem.on {
		throw("initcapture: cannot freeze on this system")
	}
	plan := captureReadFile(path)
	for len(plan) > 0 {
		var line []byte
		line, plan = captureCut(plan, '\n')
		kind, rest := captureCut(line, ' ')
		if len(kind) != 1 {
			continue
		}
		a, rest := captureCut(rest, ' ')
		b, rest := captureCut(rest, ' ')
		c, rest := captureCut(rest, ' ')
		d, _ := captureCut(rest, ' ')
		switch kind[0] {
		case 'n':
			f.nallocs = captureAtou(a)
		case 'a':
			o := (*captureFrozenObj)(f.objs.add())
			o.from, o.seq, o.size, o.hash = captureAtou(a), captureAtou(b), captureAtou(c), captureAtou(d)
		case 'k':
			*(*uintptr)(f.kept.add()) = captureAtou(a)
		}
	}
	for i := 0; i+2 < len(captureFrozen); i += 3 {
		r := (*captureFrozenRange)(f.ranges.add())
		r.from, r.lo, r.hi = captureFrozen[i], captureFrozen[i+1], alignUp(captureFrozen[i+2], physPageSize)
	}
	f.on = true
}

// captureReadFile returns the contents of the named file, in memory
// outside the heap.
func captureReadFile(path string) []byte {
	name := append([]byte(path), 0)
	fd := open(&name[0], _O_RDONLY, 0)
	if fd < 0 {
		throw("initcapture: cannot open the plan")
	}
	var t captureTable
	t.size = 1
	for {
		if t.n == t.cap {
			t.add()
			t.n--
		}
		n := read(fd, t.at(t.n), int32(t.cap-t.n))
		if n < 0 {
			throw("initcapture: cannot read the plan")
		}
		if n == 0 {
			break
		}
		t.n += uintptr(n)
	}
	closefd(fd)
	if t.n == 0 {
		return nil
	}
	return unsafe.Slice((*byte)(t.p), t.n)
}

func captureCut(b []byte, sep byte) (before, after []byte) {
	for i, c := range b {
		if c == sep {
			return b[:i], b[i+1:]
		}
	}
	return b, nil
}

func captureAtou(b []byte) uintptr {
	var v uintptr
	for _, c := range b {
		if c < '0' || c > '9' {
			throw("initcapture: bad plan")
		}
		v = v*10 + uintptr(c-'0')
	}
	return v
}

// captureFrozenAlloc allocates, if the allocation about to be made is of
// a frozen object, a span for it alone, and records it as the allocator
// would have.
func captureFrozenAlloc(size uintptr, typ *_type) unsafe.Pointer {
	f := &captureFreeze
	if !f.on || f.next >= f.objs.n || !captureOwnAlloc(typ) {
		return nil
	}
	o := (*captureFrozenObj)(f.objs.at(f.next))
	if o.seq != captureMem.allocs.n {
		return nil
	}
	f.next++
	noscan := typ == nil || !typ.Pointers()
	rec := roundupsize(size, noscan)
	if !noscan && !heapBitsInSpan(size) && size <= maxSmallSize-gc.MallocHeaderSize {
		// The allocator records the slot, header and all.
		rec += gc.MallocHeaderSize
	}
	if noscan && size < maxTinySize {
		// The tiny allocator records a new block's size, and nothing
		// for an object in one it has.
		rec = 0
		if o.size == maxTinySize {
			rec = o.size
		}
	}
	var hash uintptr
	if typ != nil {
		hash = uintptr(typ.Hash)
	}
	if (rec != o.size || hash != o.hash) && f.bad == 0 {
		f.bad, f.badSize, f.badHash = o.seq+1, rec, hash
	}
	// The object's span is its own, which heap profile sampling would count
	// whole, drawing random numbers at other points than for the object in
	// its size class, and what draws them after, like the caches type
	// assertions grow, would go another way. Sampling goes on as it would
	// have for the object in its class.
	mp := getg().m
	c := getMCache(mp)
	next, rate, seed := c.nextSample, c.memProfRate, mp.cheaprand
	x, n := mallocgcLarge(size, typ, true)
	c.nextSample, c.memProfRate, mp.cheaprand = next, rate, seed
	if rec != 0 {
		c.nextSample -= int64(rec)
		if c.nextSample < 0 || MemProfileRate != c.memProfRate {
			profilealloc(mp, x, rec)
		}
	}
	captureAlloc(x, rec, typ)
	r := (*captureFrozenRange)(f.ranges.add())
	r.lo, r.hi, r.from = uintptr(x), uintptr(x)+n, o.from
	return x
}

// captureFreezeFn, as the next function starts, opens what is frozen if
// it runs at startup, and else closes what is frozen by then.
func captureFreezeFn() {
	f := &captureFreeze
	if !f.on {
		return
	}
	i := f.idx
	f.idx++
	for f.kpos < f.kept.n && *(*uintptr)(f.kept.at(f.kpos)) < i {
		f.kpos++
	}
	if f.kpos < f.kept.n && *(*uintptr)(f.kept.at(f.kpos)) == i {
		captureFreezeOpen()
		return
	}
	for k := uintptr(0); k < f.ranges.n; k++ {
		r := (*captureFrozenRange)(f.ranges.at(k))
		if r.from <= i && !r.closed {
			linux.Syscall6(linux.SYS_MPROTECT, r.lo, r.hi-r.lo, _PROT_NONE, 0, 0, 0)
			r.closed = true
			f.closed = true
		}
	}
}

//go:nosplit
func captureFreezeOpen() {
	f := &captureFreeze
	if !f.closed {
		return
	}
	f.closed = false
	for k := uintptr(0); k < f.ranges.n; k++ {
		r := (*captureFrozenRange)(f.ranges.at(k))
		if r.closed {
			linux.Syscall6(linux.SYS_MPROTECT, r.lo, r.hi-r.lo, _PROT_READ|_PROT_WRITE, 0, 0, 0)
			r.closed = false
		}
	}
}

// captureFrozenAt reports whether a is in a closed range.
//
//go:nosplit
func captureFrozenAt(a uintptr) bool {
	f := &captureFreeze
	if !f.closed {
		return false
	}
	for k := uintptr(0); k < f.ranges.n; k++ {
		r := (*captureFrozenRange)(f.ranges.at(k))
		if r.closed && a >= r.lo && a < r.hi {
			return true
		}
	}
	return false
}

// captureFreezeReport appends what the report says of the run's plan.
func captureFreezeReport(b []byte) []byte {
	f := &captureFreeze
	if !f.on {
		return b
	}
	var sbuf [24]byte
	num := func(v uint64) {
		b = append(b, itoa(sbuf[:], v)...)
	}
	captureFreezeOpen()
	b = append(b, "frozen\t"...)
	num(uint64(f.ranges.n))
	b = append(b, '\t')
	num(uint64(f.next))
	b = append(b, '\n')
	if f.bad != 0 {
		b = append(b, "diverged\tobject\t"...)
		num(uint64(f.bad - 1))
		b = append(b, "\tsize\t"...)
		num(uint64(f.badSize))
		b = append(b, "\ttype\t"...)
		num(uint64(f.badHash))
		b = append(b, '\n')
	} else if f.next != f.objs.n || captureMem.allocs.n != f.nallocs {
		b = append(b, "diverged\tallocations\t"...)
		num(uint64(captureMem.allocs.n))
		b = append(b, '\n')
	}
	return b
}
