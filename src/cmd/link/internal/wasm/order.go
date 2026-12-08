// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package wasm

import (
	"cmd/internal/objabi"
	"cmd/link/internal/ld"
	"cmd/link/internal/loader"
	"container/heap"
	"math"
	"math/bits"
	"sort"
)

// orderText orders the functions to make the code section small. A call
// names its target by an unsigned LEB128 of the target's position plus the
// number of imports, and passes its return address as a signed LEB128 of
// the caller's position and resume point (see R_WASMRETADDR). Both grow a
// byte at a few positions, which cut the text into ranges of positions
// that cost the same. orderText assigns the functions to the ranges at the
// least total cost, which puts first the functions called most and those
// that make the most calls.
//
// textaddress keeps the functions of a symbol type together, so the
// functions of each type are ordered among the positions they take.
func orderText(ctxt *ld.Link, ldr *loader.Loader) {
	textp := ctxt.Textp
	sort.SliceStable(textp, func(i, j int) bool {
		return ldr.SymType(textp[i]) < ldr.SymType(textp[j])
	})

	index := make(map[loader.Sym]int, len(textp))
	for i, s := range textp {
		index[s] = i
	}
	calls := make([]int, len(textp))
	rets := make([][]int64, len(textp))
	imports := 0
	for _, s := range textp {
		relocs := ldr.Relocs(s)
		for ri := 0; ri < relocs.Count(); ri++ {
			r := relocs.At(ri)
			switch r.Type() {
			case objabi.R_WASMIMPORT:
				imports++
			case objabi.R_CALL:
				if i, ok := index[r.Sym()]; ok {
					calls[i]++
				}
			case objabi.R_WASMRETADDR:
				if i, ok := index[r.Sym()]; ok && !leafCall(ldr, relocs, ri) {
					rets[i] = append(rets[i], r.Add())
				}
			}
		}
	}

	retAddr := func(p int, add int64) int64 {
		return int64(bits.RotateLeft64(uint64(pcBase+int64(p)<<16+add), 1))
	}
	cost := func(i, p int) int {
		c := calls[i] * ulebSize(uint64(imports+p))
		for _, add := range rets[i] {
			c += slebSize(retAddr(p, add))
		}
		return c
	}
	// Positions with the same sizes of call index and of the least and
	// greatest return address cost the same for any function.
	sizes := func(p int) [3]int {
		return [3]int{ulebSize(uint64(imports + p)), slebSize(retAddr(p, 0)), slebSize(retAddr(p, 1<<16-1))}
	}

	order := make([]loader.Sym, 0, len(textp))
	for lo := 0; lo < len(textp); {
		hi := lo + 1
		for hi < len(textp) && ldr.SymType(textp[hi]) == ldr.SymType(textp[lo]) {
			hi++
		}
		var bounds []int
		for p := lo; p < hi; p++ {
			if p == lo || sizes(p) != sizes(p-1) {
				bounds = append(bounds, p)
			}
		}
		bounds = append(bounds, hi)
		w := make([][]int, hi-lo)
		for f := range w {
			w[f] = make([]int, len(bounds)-1)
			for t := range w[f] {
				w[f][t] = cost(lo+f, bounds[t])
			}
		}
		for _, fs := range assignRanges(w, bounds) {
			for _, f := range fs {
				order = append(order, textp[lo+f])
			}
		}
		lo = hi
	}
	copy(textp, order)
}

// assignRanges assigns n functions to ranges of positions, range t holding
// bounds[t+1]-bounds[t] of them, at the least total cost, function f
// costing w[f][t] in range t. It returns the functions of each range in
// increasing order.
//
// All functions start in the last range, and each step moves one more out
// of it along a cheapest path, by successive shortest paths in the
// network of ranges: the edge from range t to u is the function of t that
// costs least more, or saves most, in u.
func assignRanges(w [][]int, bounds []int) [][]int {
	nt := len(bounds) - 1
	rest := nt - 1
	in := make([]int, len(w))
	for f := range in {
		in[f] = rest
	}
	count := make([]int, nt)
	count[rest] = len(w)
	moves := make([]moveHeap, nt*nt)
	for u := 0; u < rest; u++ {
		h := make(moveHeap, len(w))
		for f := range w {
			h[f] = move{w[f][u] - w[f][rest], f}
		}
		heap.Init(&h)
		moves[rest*nt+u] = h
	}

	edge := make([]move, nt*nt)
	dist := make([]int, nt)
	prev := make([]int, nt)
	for range bounds[rest] - bounds[0] {
		for t := range nt {
			for u := range nt {
				h := &moves[t*nt+u]
				for h.Len() > 0 && in[(*h)[0].f] != t {
					heap.Pop(h)
				}
				edge[t*nt+u] = move{f: -1}
				if h.Len() > 0 {
					edge[t*nt+u] = (*h)[0]
				}
			}
		}
		for t := range dist {
			dist[t] = math.MaxInt
		}
		dist[rest] = 0
		for range nt {
			changed := false
			for t := range nt {
				if dist[t] == math.MaxInt {
					continue
				}
				for u := 0; u < rest; u++ {
					e := edge[t*nt+u]
					if e.f >= 0 && dist[t]+e.d < dist[u] {
						dist[u] = dist[t] + e.d
						prev[u] = t
						changed = true
					}
				}
			}
			if !changed {
				break
			}
		}
		to := -1
		for t := 0; t < rest; t++ {
			if count[t] < bounds[t+1]-bounds[t] && dist[t] != math.MaxInt && (to < 0 || dist[t] < dist[to]) {
				to = t
			}
		}
		count[to]++
		count[rest]--
		for u := to; u != rest; {
			t := prev[u]
			f := edge[t*nt+u].f
			in[f] = u
			for v := range nt {
				if v != u {
					heap.Push(&moves[u*nt+v], move{w[f][v] - w[f][u], f})
				}
			}
			u = t
		}
	}

	ranges := make([][]int, nt)
	for f, t := range in {
		ranges[t] = append(ranges[t], f)
	}
	return ranges
}

type move struct {
	d int // change in cost
	f int // function
}

type moveHeap []move

func (h moveHeap) Len() int { return len(h) }
func (h moveHeap) Less(i, j int) bool {
	return h[i].d < h[j].d || h[i].d == h[j].d && h[i].f < h[j].f
}
func (h moveHeap) Swap(i, j int) { h[i], h[j] = h[j], h[i] }
func (h *moveHeap) Push(x any)   { *h = append(*h, x.(move)) }
func (h *moveHeap) Pop() any {
	x := (*h)[len(*h)-1]
	*h = (*h)[:len(*h)-1]
	return x
}

func ulebSize(v uint64) int {
	n := 1
	for v >= 0x80 {
		v >>= 7
		n++
	}
	return n
}

func slebSize(v int64) int {
	n := 1
	for v < -0x40 || v >= 0x40 {
		v >>= 7
		n++
	}
	return n
}
