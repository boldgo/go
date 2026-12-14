// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime_test

import (
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
)

// Large copies, clears and appends run in chunks (see runtime.ptrChunk).
// These tests check that the result is the same as a single move, for
// overlapping slices in both directions and element sizes that do not
// divide the chunk size, while collections run so the write barrier is
// on for some chunks and off for others.

type chunkElem struct {
	p *int
	x [3]int
	q *int
}

func withGCs(t *testing.T, f func()) {
	var stop atomic.Bool
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for !stop.Load() {
			runtime.GC()
		}
	}()
	defer func() {
		stop.Store(true)
		wg.Wait()
	}()
	f()
}

func newChunkElems(n int) []chunkElem {
	s := make([]chunkElem, n)
	for i := range s {
		p, q := new(int), new(int)
		*p, *q = i, -i
		s[i] = chunkElem{p: p, x: [3]int{i, i, i}, q: q}
	}
	return s
}

func checkChunkElem(t *testing.T, what string, i int, e chunkElem, want int) {
	t.Helper()
	if e.p == nil || e.q == nil || *e.p != want || *e.q != -want || e.x != [3]int{want, want, want} {
		t.Fatalf("%s: element %d is %v, want %d", what, i, e, want)
	}
}

func TestLargeCopyChunks(t *testing.T) {
	n := 100003
	if testing.Short() {
		n = 20011
	}
	withGCs(t, func() {
		for _, k := range []int{1, 7, 4099} {
			s := newChunkElems(n)
			copy(s[k:], s)
			for i := range s {
				want := i
				if i >= k {
					want = i - k
				}
				checkChunkElem(t, "copy to a later position", i, s[i], want)
			}
			s = newChunkElems(n)
			copy(s, s[k:])
			for i := range s {
				want := i + k
				if i >= n-k {
					want = i
				}
				checkChunkElem(t, "copy to an earlier position", i, s[i], want)
			}
			d := make([]chunkElem, n-k)
			copy(d, s[k:])
			s = nil
			runtime.GC()
			for i := range d {
				want := i + 2*k
				if i+k >= n-k {
					want = i + k
				}
				checkChunkElem(t, "copy to another slice", i, d[i], want)
			}
		}

		ps := make([]*int, 3*n)
		for i := range ps {
			ps[i] = new(int)
			*ps[i] = i
		}
		pc := make([]*int, len(ps))
		copy(pc, ps)
		clear(ps)
		for i := range ps {
			if ps[i] != nil {
				t.Fatalf("clear left element %d", i)
			}
		}
		runtime.GC()
		for i, p := range pc {
			if *p != i {
				t.Fatalf("copy of pointers: element %d points to %d", i, *p)
			}
		}
	})
}

func TestLargeAppendChunks(t *testing.T) {
	n := 200003
	if testing.Short() {
		n = 80021
	}
	withGCs(t, func() {
		var s []chunkElem
		var b []byte
		for i := range n {
			p, q := new(int), new(int)
			*p, *q = i, -i
			s = append(s, chunkElem{p: p, x: [3]int{i, i, i}, q: q})
			b = append(b, byte(i), byte(i>>8), byte(i>>16), byte(i*7))
		}
		runtime.GC()
		for i := range s {
			checkChunkElem(t, "append", i, s[i], i)
			if got := [4]byte(b[4*i:]); got != [4]byte{byte(i), byte(i >> 8), byte(i >> 16), byte(i * 7)} {
				t.Fatalf("append of bytes: element %d is %v", i, got)
			}
		}
		// make followed by copy is one runtime call, makeslicecopy.
		c := make([]chunkElem, len(s)+5)
		copy(c, s)
		cb := make([]byte, len(b))
		copy(cb, b)
		s, b = nil, nil
		runtime.GC()
		for i := range n {
			checkChunkElem(t, "make and copy", i, c[i], i)
			if got := [4]byte(cb[4*i:]); got != [4]byte{byte(i), byte(i >> 8), byte(i >> 16), byte(i * 7)} {
				t.Fatalf("make and copy of bytes: element %d is %v", i, got)
			}
		}
		for i := n; i < len(c); i++ {
			if c[i] != (chunkElem{}) {
				t.Fatalf("make and copy: element %d past the copy is %v", i, c[i])
			}
		}
	})
}

// The compiler's copies, appends and clears of memory without pointers
// call memmovePreemptible and memclrNoHeapPointersPreemptible, which move
// large blocks a chunk at a time.
func TestLargeByteCopyChunks(t *testing.T) {
	const n = 3<<20 + 12345
	fill := func(b []byte) {
		for i := range b {
			b[i] = byte(i*7 + i>>16)
		}
	}
	want := func(i int) byte { return byte(i*7 + i>>16) }
	withGCs(t, func() {
		for _, k := range []int{1, 4099, 300 << 10} {
			b := make([]byte, n)
			fill(b)
			copy(b[k:], b)
			for i := range b {
				w := want(i)
				if i >= k {
					w = want(i - k)
				}
				if b[i] != w {
					t.Fatalf("copy to a later position by %d: byte %d is %d, want %d", k, i, b[i], w)
				}
			}
			fill(b)
			copy(b, b[k:])
			for i := range b {
				w := want(i)
				if i < n-k {
					w = want(i + k)
				}
				if b[i] != w {
					t.Fatalf("copy to an earlier position by %d: byte %d is %d, want %d", k, i, b[i], w)
				}
			}
		}

		b := make([]byte, n)
		fill(b)
		c := append([]byte(nil), b...)
		c = append(c, b...)
		for i := range c {
			if c[i] != want(i%n) {
				t.Fatalf("append: byte %d is %d, want %d", i, c[i], want(i%n))
			}
		}
		c = append(c[:5], make([]byte, n)...)
		for i := 5; i < len(c); i++ {
			if c[i] != 0 {
				t.Fatalf("append of make: byte %d is %d", i, c[i])
			}
		}
		clear(b[3:])
		for i := range b {
			if (b[i] != 0) != (i < 3 && want(i) != 0) {
				t.Fatalf("clear: byte %d is %d", i, b[i])
			}
		}
		var a [1 << 20]uint64
		big := &a
		for i := range big {
			big[i] = uint64(i) + 1
		}
		clear(big[:])
		for i, v := range big {
			if v != 0 {
				t.Fatalf("clear of an array: element %d is %d", i, v)
			}
		}
	})
}
