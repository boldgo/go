// Copyright 2015 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssacompile

import (
	"container/heap"

	"cmd/compile/internal/ssa"
	"cmd/compile/internal/ssa/block"
)

// layout orders basic blocks in f with the goal of minimizing control flow instructions.
// After this phase returns, the order of f.Blocks matters and is the order
// in which those blocks will appear in the assembly output.
func layout(f *ssa.Func) {
	f.Blocks = layoutOrder(f)
	if f.Config.Arch == "wasm" {
		f.Blocks = wasmLayoutOrder(f, f.Blocks)
	}
}

// wasmLayoutOrder reorders the blocks of f for WebAssembly, where a jump
// back enters its target through the BrTable at the start of the
// function, unless it is the jump back of a loop that the assembler puts
// a WebAssembly loop around. It puts each block after its predecessors,
// except a loop header after those in its loop, and the blocks of a loop
// together after its header, so that only loops jump back. Otherwise it
// keeps the order of layoutOrder.
func wasmLayoutOrder(f *ssa.Func, order []*ssa.Block) []*ssa.Block {
	ln := f.Loopnest()
	if ln.HasIrreducible {
		return order
	}
	in := func(b *ssa.Block, l *ssa.Loop) bool {
		for x := ln.B2L[b.ID]; x != nil; x = x.Outer {
			if x == l {
				return true
			}
		}
		return false
	}
	back := func(b, c *ssa.Block) bool { // whether b to c is a jump back
		l := ln.B2L[c.ID]
		return l != nil && l.Header == c && in(b, l)
	}
	// region is the loop that b goes in: its loop, or the loop around it
	// for a header.
	region := func(b *ssa.Block) *ssa.Loop {
		l := ln.B2L[b.ID]
		if l != nil && l.Header == b {
			return l.Outer
		}
		return l
	}

	prio := f.Cache.AllocIntSlice(f.NumBlocks())
	defer f.Cache.FreeIntSlice(prio)
	for i, b := range order {
		prio[b.ID] = i
	}
	waiting := f.Cache.AllocIntSlice(f.NumBlocks()) // predecessors to place first
	defer f.Cache.FreeIntSlice(waiting)
	left := make(map[*ssa.Loop]int) // blocks of a loop to place
	for _, b := range order {
		for x := ln.B2L[b.ID]; x != nil; x = x.Outer {
			left[x]++
		}
		for _, e := range b.Succs {
			if !back(b, e.B) {
				waiting[e.B.ID]++
			}
		}
	}
	ready := make(map[*ssa.Loop]*blocksByPrio) // by region
	add := func(b *ssa.Block) {
		r := region(b)
		if ready[r] == nil {
			ready[r] = &blocksByPrio{prio: prio}
		}
		heap.Push(ready[r], b)
	}

	for _, b := range order[1:] {
		if waiting[b.ID] == 0 {
			add(b)
		}
	}

	out := make([]*ssa.Block, 0, len(order))
	placed := f.Cache.AllocBoolSlice(f.NumBlocks())
	defer f.Cache.FreeBoolSlice(placed)
	loops := []*ssa.Loop{nil} // the loops being placed
	next := order[0]
	for {
		out = append(out, next)
		placed[next.ID] = true
		b := next
		if l := ln.B2L[b.ID]; l != nil && l.Header == b {
			loops = append(loops, l)
		}
		for x := ln.B2L[b.ID]; x != nil; x = x.Outer {
			left[x]--
		}
		for len(loops) > 1 && left[loops[len(loops)-1]] == 0 {
			loops = loops[:len(loops)-1]
		}
		var likely *ssa.Block
		switch {
		case b.Likely == ssa.BranchLikely:
			likely = b.Succs[0].B
		case b.Likely == ssa.BranchUnlikely:
			likely = b.Succs[1].B
		case len(b.Succs) == 1:
			likely = b.Succs[0].B
		}
		for _, e := range b.Succs {
			if c := e.B; !back(b, c) {
				waiting[c.ID]--
				if waiting[c.ID] == 0 {
					add(c)
				}
			}
		}
		if len(out) == len(order) {
			break
		}
		r := loops[len(loops)-1]
		if likely != nil && region(likely) == r && waiting[likely.ID] == 0 && !placed[likely.ID] {
			next = likely // left in ready, which skips placed blocks
			continue
		}
		next = nil
		for h := ready[r]; next == nil && h != nil && h.Len() > 0; {
			if b := heap.Pop(h).(*ssa.Block); !placed[b.ID] {
				next = b
			}
		}
		if next == nil {
			return order // not a loop nest after all
		}
	}
	return out
}

// blocksByPrio is a heap of blocks, the one of least prio first.
type blocksByPrio struct {
	a    []*ssa.Block
	prio []int // by block ID
}

func (h *blocksByPrio) Len() int           { return len(h.a) }
func (h *blocksByPrio) Less(i, j int) bool { return h.prio[h.a[i].ID] < h.prio[h.a[j].ID] }
func (h *blocksByPrio) Swap(i, j int)      { h.a[i], h.a[j] = h.a[j], h.a[i] }
func (h *blocksByPrio) Push(x any)         { h.a = append(h.a, x.(*ssa.Block)) }
func (h *blocksByPrio) Pop() any {
	b := h.a[len(h.a)-1]
	h.a = h.a[:len(h.a)-1]
	return b
}

// Register allocation may use a different order which has constraints
// imposed by the linear-scan algorithm.
func layoutRegallocOrder(f *ssa.Func) []*ssa.Block {
	// remnant of an experiment; perhaps there will be another.
	return f.Blocks
}

func layoutOrder(f *ssa.Func) []*ssa.Block {
	order := make([]*ssa.Block, 0, f.NumBlocks())
	scheduled := f.Cache.AllocBoolSlice(f.NumBlocks())
	defer f.Cache.FreeBoolSlice(scheduled)
	idToBlock := f.Cache.AllocBlockSlice(f.NumBlocks())
	defer f.Cache.FreeBlockSlice(idToBlock)
	indegree := f.Cache.AllocIntSlice(f.NumBlocks())
	defer f.Cache.FreeIntSlice(indegree)
	posdegree := f.NewSparseSet(f.NumBlocks()) // blocks with positive remaining degree
	defer f.RetSparseSet(posdegree)
	// blocks with zero remaining degree. Use slice to simulate a LIFO queue to implement
	// the depth-first topology sorting algorithm.
	var zerodegree []ssa.ID
	// LIFO queue. Track the successor blocks of the scheduled block so that when we
	// encounter loops, we choose to schedule the successor block of the most recently
	// scheduled block.
	var succs []ssa.ID
	exit := f.NewSparseSet(f.NumBlocks()) // exit blocks
	defer f.RetSparseSet(exit)

	// Populate idToBlock and find exit blocks.
	for _, b := range f.Blocks {
		idToBlock[b.ID] = b
		if b.Kind == block.BlockExit {
			exit.Add(b.ID)
		}
	}

	// Expand exit to include blocks post-dominated by exit blocks.
	for {
		changed := false
		for _, id := range exit.Contents() {
			b := idToBlock[id]
		NextPred:
			for _, pe := range b.Preds {
				p := pe.B
				if exit.Contains(p.ID) {
					continue
				}
				for _, s := range p.Succs {
					if !exit.Contains(s.B.ID) {
						continue NextPred
					}
				}
				// All Succs are in exit; add p.
				exit.Add(p.ID)
				changed = true
			}
		}
		if !changed {
			break
		}
	}

	// Initialize indegree of each block
	for _, b := range f.Blocks {
		if exit.Contains(b.ID) {
			// exit blocks are always scheduled last
			continue
		}
		indegree[b.ID] = len(b.Preds)
		if len(b.Preds) == 0 {
			// Push an element to the tail of the queue.
			zerodegree = append(zerodegree, b.ID)
		} else {
			posdegree.Add(b.ID)
		}
	}

	bid := f.Entry.ID
blockloop:
	for {
		// add block to schedule
		b := idToBlock[bid]
		order = append(order, b)
		scheduled[bid] = true
		if len(order) == len(f.Blocks) {
			break
		}

		// Here, the order of traversing the b.Succs affects the direction in which the topological
		// sort advances in depth. Take the following cfg as an example, regardless of other factors.
		//           b1
		//         0/ \1
		//        b2   b3
		// Traverse b.Succs in order, the right child node b3 will be scheduled immediately after
		// b1, traverse b.Succs in reverse order, the left child node b2 will be scheduled
		// immediately after b1. The test results show that reverse traversal performs a little
		// better.
		// Note: You need to consider both layout and register allocation when testing performance.
		for i := len(b.Succs) - 1; i >= 0; i-- {
			c := b.Succs[i].B
			indegree[c.ID]--
			if indegree[c.ID] == 0 {
				posdegree.Remove(c.ID)
				zerodegree = append(zerodegree, c.ID)
			} else {
				succs = append(succs, c.ID)
			}
		}

		// Pick the next block to schedule
		// Pick among the successor blocks that have not been scheduled yet.

		// Use likely direction if we have it.
		var likely *ssa.Block
		switch b.Likely {
		case ssa.BranchLikely:
			likely = b.Succs[0].B
		case ssa.BranchUnlikely:
			likely = b.Succs[1].B
		}
		if likely != nil && !scheduled[likely.ID] {
			bid = likely.ID
			continue
		}

		// Use degree for now.
		bid = 0
		// TODO: improve this part
		// No successor of the previously scheduled block works.
		// Pick a zero-degree block if we can.
		for len(zerodegree) > 0 {
			// Pop an element from the tail of the queue.
			cid := zerodegree[len(zerodegree)-1]
			zerodegree = zerodegree[:len(zerodegree)-1]
			if !scheduled[cid] {
				bid = cid
				continue blockloop
			}
		}

		// Still nothing, pick the unscheduled successor block encountered most recently.
		for len(succs) > 0 {
			// Pop an element from the tail of the queue.
			cid := succs[len(succs)-1]
			succs = succs[:len(succs)-1]
			if !scheduled[cid] {
				bid = cid
				continue blockloop
			}
		}

		// Still nothing, pick any non-exit block.
		for posdegree.Size() > 0 {
			cid := posdegree.Pop()
			if !scheduled[cid] {
				bid = cid
				continue blockloop
			}
		}
		// Pick any exit block.
		// TODO: Order these to minimize jump distances?
		for {
			cid := exit.Pop()
			if !scheduled[cid] {
				bid = cid
				continue blockloop
			}
		}
	}
	f.Laidout = true
	return order
	//f.Blocks = order
}
