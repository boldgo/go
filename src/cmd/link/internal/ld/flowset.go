// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"math/bits"
	"slices"
)

// A labelSet holds the labels of a node with many. Most such nodes hold
// a few hundred of a program's hundreds of thousands of labels, so the
// set keeps only the blocks of 64 labels that have some, and a bit per
// block saying which those are, until half the blocks have some; then it
// is a bitset over all labels. Either way it gives its labels in order:
// the solver meets R's and top's, made first, before those they subsume.
type labelSet struct {
	sum   []uint64 // a bit per block that has labels
	rank  []int32  // per word of sum, the blocks with labels before it
	words []uint64 // the labels of those blocks, in order
	bits  []uint64 // or a bitset over all labels
}

func (ls *labelSet) has(l int32) bool {
	if ls.bits != nil {
		w := int(l >> 6)
		return w < len(ls.bits) && ls.bits[w]&(1<<(l&63)) != 0
	}
	b := l >> 6
	w := int(b >> 6)
	if w >= len(ls.sum) || ls.sum[w]&(1<<(b&63)) == 0 {
		return false
	}
	i := ls.rank[w] + int32(bits.OnesCount64(ls.sum[w]&(1<<(b&63)-1)))
	return ls.words[i]&(1<<(l&63)) != 0
}

// add adds l, of a program that has nlabels labels so far.
func (ls *labelSet) add(l int32, nlabels int) {
	if ls.bits != nil {
		ls.setBit(l, nlabels)
		return
	}
	b := l >> 6
	w := int(b >> 6)
	for w >= len(ls.sum) {
		ls.sum = append(ls.sum, 0)
		ls.rank = append(ls.rank, int32(len(ls.words)))
	}
	i := ls.rank[w] + int32(bits.OnesCount64(ls.sum[w]&(1<<(b&63)-1)))
	if ls.sum[w]&(1<<(b&63)) != 0 {
		ls.words[i] |= 1 << (l & 63)
		return
	}
	if (len(ls.words)+1)*128 > nlabels {
		ls.dense(nlabels)
		ls.setBit(l, nlabels)
		return
	}
	ls.sum[w] |= 1 << (b & 63)
	for j := w + 1; j < len(ls.rank); j++ {
		ls.rank[j]++
	}
	ls.words = slices.Insert(ls.words, int(i), 1<<(l&63))
}

// dense makes the set a bitset.
func (ls *labelSet) dense(nlabels int) {
	ls.bits = make([]uint64, nlabels/64+1+nlabels/64/4)
	i := 0
	for w, x := range ls.sum {
		for x != 0 {
			ls.bits[w*64+bits.TrailingZeros64(x)] = ls.words[i]
			i++
			x &= x - 1
		}
	}
	ls.sum, ls.rank, ls.words = nil, nil, nil
}

func (ls *labelSet) setBit(l int32, nlabels int) {
	w := int(l >> 6)
	if w >= len(ls.bits) {
		ls.bits = append(ls.bits, make([]uint64, w+1-len(ls.bits)+nlabels/64/4)...)
	}
	ls.bits[w] |= 1 << (l & 63)
}

// appendTo appends the labels, in order, to out.
func (ls *labelSet) appendTo(out []int32) []int32 {
	if ls.bits != nil {
		for w, x := range ls.bits {
			for x != 0 {
				out = append(out, int32(w*64+bits.TrailingZeros64(x)))
				x &= x - 1
			}
		}
		return out
	}
	i := 0
	for w, x := range ls.sum {
		for x != 0 {
			base := int32(w*64+bits.TrailingZeros64(x)) * 64
			x &= x - 1
			for y := ls.words[i]; y != 0; y &= y - 1 {
				out = append(out, base+int32(bits.TrailingZeros64(y)))
			}
			i++
		}
	}
	return out
}
