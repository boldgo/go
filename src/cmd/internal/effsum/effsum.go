// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package effsum is the format of the effect summaries the compiler
// writes for each function (cmd/compile/internal/effects) and the init
// image tool reads: what memory a function can write, in terms of where
// its pointers come from.
//
// Memory is named by depth from a root's storage. A root is a place
// pointers come from: a global, a param (the receiver first), the closure
// context, or a call's result. Depth 0 is the root's own storage (the
// global itself, the variable holding the param); depth k+1 is what a
// pointer at depth k points to. Every cell of an object is at the same
// depth: the analysis does not tell fields or elements apart.
//
// A sink is where a value leaves the function: a result, a call's
// argument, or the func value a call calls. A Rel relates a sink's memory
// to a root's.
//
// Exposed memory is reachable from where the function cannot follow it:
// stored through a pointer the function cannot resolve, into a global, or
// panicked with. Every depth from an exposed one on counts as written,
// and a pointer of unknown provenance (made from an integer, or
// recovered) can only point to exposed memory, so writes through it add
// nothing.
//
// A summary is the data of the function's AuxEffects symbol:
//
//	version flags nparam nresult plain flat sig mname msig
//	ncall {kind [sym | name sig | sig] narg nresult}
//	nroot {kind a b writes exposes nflow {kind a b mask*NFloor over overx}}
//	nsyms, then one zero byte per symbol
//
// The symbols are the relocations of the AuxEffects symbol, one at each
// of the trailing bytes. Numbers are unsigned varints, strings a length
// then the bytes. sig is the function's type as a func value, a method's
// receiver first; mname and msig are a method's name and type without
// the receiver, else empty. Types are their link names.
package effsum

import (
	"encoding/binary"
	"errors"
	"math/bits"
)

const Version = 7

// Flags.
const (
	FlagClosure = 1 << iota // the function has a closure context
	FlagOpaque              // the function does something the analysis does not follow
)

// Call kinds.
const (
	CallStatic = 1 + iota
	CallMethod
	CallFunc
)

// Root kinds; A and B are, for RootParam the param, for RootGlobal the
// global's symbol, for RootResult the call and the result, for RootType
// the symbol of the type a conversion to an interface converts from (a
// value related to it at offset 0 is an interface holding that type), for
// RootLocal the number of a local variable or allocation a call can store
// into, or what is stored in a param's memory can point to, for RootFunc
// the symbol of a function whose value the root is, or with B 1 any
// function's, from code the analysis does not follow. A RootFunc flows,
// at offset 0, into each sink of a call's callee, and of an arg of func
// type, whose value can be that function.
const (
	RootParam = 1 + iota
	RootContext
	RootGlobal
	RootResult
	RootType
	RootLocal
	RootFunc
)

// Sink kinds; A and B are, for SinkResult the result, for SinkArg the
// call and the arg, for SinkCallee the call, for SinkStore the global
// (its symbol) and the depth from it of the memory the value is stored
// in (0: the global's own storage), for SinkStoreParam the param and the
// depth, for SinkStoreContext the depth in B, for SinkStoreLocal the
// local's number and the depth, for SinkClosure the symbol of the
// function of a closure made, whose value flows there, for
// SinkStoreResult the call and, in B, the result times 32 plus the depth.
const (
	SinkResult = 1 + iota
	SinkArg
	SinkCallee
	SinkStore
	SinkStoreParam
	SinkStoreContext
	SinkStoreLocal
	SinkClosure
	SinkStoreResult
)

// Depths is a set of depths: bit i is depth i, and bit 31 every depth
// from 31 on.
type Depths uint32

const satBit = 31

// Add adds depth d.
func (s *Depths) Add(d int) {
	if d >= 0 {
		*s |= 1 << min(d, satBit)
	}
}

// AddFrom adds every depth from d on.
func (s *Depths) AddFrom(d int) {
	d = max(d, 0)
	if d <= satBit {
		*s |= ^Depths(0) << d
	} else {
		*s |= 1 << satBit
	}
}

// Has reports whether s holds depth d.
func (s Depths) Has(d int) bool {
	return d >= 0 && s&(1<<min(d, satBit)) != 0
}

// Least returns the least depth in s, or -1.
func (s Depths) Least() int {
	if s == 0 {
		return -1
	}
	return bits.TrailingZeros32(uint32(s))
}

// Each calls f for each depth of s below 31; it reports whether s holds
// every depth from 31 on.
func (s Depths) Each(f func(d int)) (sat bool) {
	for m := uint32(s) &^ (1 << satBit); m != 0; m &= m - 1 {
		f(bits.TrailingZeros32(m))
	}
	return s&(1<<satBit) != 0
}

// Widen adds every depth deeper than the least of s.
func (s *Depths) Widen() {
	if *s != 0 {
		*s = ^Depths(0) << bits.TrailingZeros32(uint32(*s))
	}
}

// NFloor is the largest floor a Rel holds, and MinX its least offset.
// With NFloor 1-MinX, a pair held at NFloor claims none of the root's own
// memory: only one that takes its address does.
const (
	NFloor = 4
	MinX   = -3
	MaxX   = satBit - 1 + MinX
)

// A Rel holds pairs (x, f), each meaning that memory at depth j from the
// sink is the root's at depth j+x, for every j >= f (f >= 1). Mask[f-1]
// bit x-MinX holds (x, f) for x <= MaxX, and bit 31 every x > MaxX. A
// pair of a floor above NFloor is held at NFloor, which claims more. Over,
// when not 0, means that the sink's memory at depth j can be the root's
// at every depth from Over-1 to j+OverX, by paths too long to follow:
// those of x < MinX, which a cycle that goes back up each time round
// makes, or any x if OverX is NoBound.
type Rel struct {
	Mask  [NFloor]uint32
	Over  int
	OverX int
}

// NoBound is the OverX of paths too long to follow that can reach every
// depth from Over-1 on.
const NoBound = satBit

// top returns the index of m's highest bit.
func top(m uint32) int {
	return 31 - bits.LeadingZeros32(m)
}

// sumX returns a+b, NoBound if either is.
func sumX(a, b int) int {
	if a >= NoBound || b >= NoBound {
		return NoBound
	}
	return a + b
}

// Empty reports whether r holds nothing.
func (r *Rel) Empty() bool {
	return r.Mask == [NFloor]uint32{} && r.Over == 0
}

// Add adds (x, f); x > MaxX stands for every larger x.
func (r *Rel) Add(x, f int) {
	f = max(f, 1)
	if x < MinX {
		r.AddOver(f+x, x)
		return
	}
	f = min(f, NFloor)
	r.Mask[f-1] |= 1 << min(x-MinX, satBit)
}

// AddOver adds, for the sink's memory at each depth j, the root's at
// every depth from d to j+x; x NoBound or more bounds nothing.
func (r *Rel) AddOver(d, x int) {
	d = max(d, 0)
	x = min(max(x, -satBit), NoBound)
	if r.Over == 0 {
		r.Over, r.OverX = d+1, x
		return
	}
	r.Over = min(r.Over, d+1)
	r.OverX = max(r.OverX, x)
}

// Drop removes the pairs of offset x, at every floor.
func (r *Rel) Drop(x int) {
	if x >= MinX && x <= MaxX {
		for i := range r.Mask {
			r.Mask[i] &^= 1 << (x - MinX)
		}
	}
}

// Widen adds, at each floor, every offset larger than the least of r's:
// all that a relation that goes deeper each time round a cycle reaches.
func (r *Rel) Widen() {
	for i, m := range r.Mask {
		if m != 0 {
			r.Mask[i] = ^uint32(0) << bits.TrailingZeros32(m)
		}
	}
	if r.Over != 0 {
		r.OverX = NoBound
	}
}

// Union adds o to r and reports whether r changed.
func (r *Rel) Union(o *Rel) bool {
	changed := false
	for i := range r.Mask {
		if m := r.Mask[i] | o.Mask[i]; m != r.Mask[i] {
			r.Mask[i] = m
			changed = true
		}
	}
	if o.Over != 0 {
		switch {
		case r.Over == 0:
			r.Over, r.OverX = o.Over, o.OverX
			changed = true
		default:
			if o.Over < r.Over {
				r.Over = o.Over
				changed = true
			}
			if o.OverX > r.OverX {
				r.OverX = o.OverX
				changed = true
			}
		}
	}
	return changed
}

// most returns the largest offset of r's, NoBound if none bounds them.
func (r *Rel) most() int {
	most := -NoBound
	if r.Over != 0 {
		most = r.OverX
	}
	for _, m := range r.Mask {
		switch {
		case m&(1<<satBit) != 0:
			return NoBound
		case m != 0:
			most = max(most, top(m)+MinX)
		}
	}
	return most
}

// Each calls f for each pair of r; sat pairs stand for every x > MaxX.
func (r *Rel) Each(f func(x, floor int, sat bool)) {
	for fl := 1; fl <= NFloor; fl++ {
		m := r.Mask[fl-1]
		for m != 0 {
			i := bits.TrailingZeros32(m)
			m &^= 1 << i
			f(i+MinX, fl, i == satBit)
		}
	}
}

// Then returns the relation of r's sink to the root of o, where r
// relates the sink to a node and o relates that node to the root.
func (r *Rel) Then(o *Rel) Rel {
	var out Rel
	if o.Over != 0 && !r.Empty() {
		// The sink's memory at depth j is the node's at most at j plus
		// r's largest offset.
		out.AddOver(o.Over-1, sumX(r.most(), o.OverX))
	}
	for f2 := 1; f2 <= NFloor; f2++ {
		m2 := o.Mask[f2-1]
		if m2 == 0 {
			continue
		}
		if r.Over != 0 {
			// The node's memory from depth max(r.Over-1, f2) to
			// j+r.OverX is the root's shifted by o's offsets.
			most := NoBound
			if m2&(1<<satBit) == 0 {
				most = top(m2) + MinX
			}
			out.AddOver(max(r.Over-1, f2)+bits.TrailingZeros32(m2)+MinX, sumX(r.OverX, most))
		}
		// A run of offsets that goes on to every x > MaxX composes at
		// once, as every x from its least on.
		var run uint32
		if m2&(1<<satBit) != 0 {
			run = ^uint32(0) << (32 - bits.LeadingZeros32(^m2))
			out.thenRun(r, bits.TrailingZeros32(run)+MinX, f2)
		}
		for m2 &^= run; m2 != 0; m2 &= m2 - 1 {
			out.thenPair(r, bits.TrailingZeros32(m2)+MinX, f2)
		}
	}
	return out
}

// thenPair adds r composed with the pair (x2, f2), x2 <= MaxX.
func (out *Rel) thenPair(r *Rel, x2, f2 int) {
	for f1 := 1; f1 <= NFloor; f1++ {
		m := r.Mask[f1-1]
		if m == 0 {
			continue
		}
		// Pairs (x1, f1) of x1 < f2-f1 compose to floor f2-x1; the rest
		// to f1, all shifted by x2 at once.
		if low := f2 - f1 - MinX; low > 0 {
			lm := m & (1<<low - 1)
			m &^= lm
			for ; lm != 0; lm &= lm - 1 {
				x1 := bits.TrailingZeros32(lm) + MinX
				out.Add(x1+x2, f2-x1)
			}
		}
		if m == 0 {
			continue
		}
		if m&(1<<satBit) != 0 {
			out.AddFrom(satBit+MinX+x2, f1)
			m &^= 1 << satBit
			if m == 0 {
				continue
			}
		}
		switch {
		case x2 > 0:
			if m>>(satBit-x2) != 0 {
				out.Mask[f1-1] |= 1 << satBit
			}
			out.Mask[f1-1] |= m << x2
		case x2 < 0:
			if under := m & (1<<-x2 - 1); under != 0 {
				out.AddOver(f1+bits.TrailingZeros32(under)+MinX+x2, top(under)+MinX+x2)
			}
			out.Mask[f1-1] |= m >> -x2
		default:
			out.Mask[f1-1] |= m
		}
	}
}

// thenRun adds r composed with every pair (x2, f2) of x2 >= a.
func (out *Rel) thenRun(r *Rel, a, f2 int) {
	for f1 := 1; f1 <= NFloor; f1++ {
		m := r.Mask[f1-1]
		if m == 0 {
			continue
		}
		if low := f2 - f1 - MinX; low > 0 {
			lm := m & (1<<low - 1)
			m &^= lm
			for ; lm != 0; lm &= lm - 1 {
				x1 := bits.TrailingZeros32(lm) + MinX
				out.AddFrom(x1+a, f2-x1)
			}
		}
		if m != 0 {
			out.AddFrom(bits.TrailingZeros32(m)+MinX+a, f1)
		}
	}
}

// AddFrom adds (x', f) for every x' >= x.
func (r *Rel) AddFrom(x, f int) {
	f = max(f, 1)
	if x < MinX {
		r.AddOver(f+x, MinX-1)
		x = MinX
	}
	f = min(f, NFloor)
	if x > MaxX {
		x = MaxX + 1
	}
	r.Mask[f-1] |= ^uint32(0) << (x - MinX)
}

// Step returns r composed with an edge that dereferences its source d
// times: the relation of r's sink to the edge's source.
func (r *Rel) Step(d int) Rel {
	e := Rel{}
	e.Add(d, 1)
	return r.Then(&e)
}

// Writes returns the root's depths that writing the sink's memory at
// depths w writes, and the least depth of the root's memory it exposes,
// or -1. Paths too long to follow write every depth they reach.
func (r *Rel) Writes(w Depths) (Depths, int) {
	var out Depths
	least := -1
	satW := w&(1<<satBit) != 0
	if r.Over != 0 && w != 0 {
		lo := r.Over - 1
		hi := NoBound
		if !satW {
			hi = sumX(top(uint32(w)), r.OverX)
		}
		switch {
		case hi >= satBit:
			out.AddFrom(lo)
		case hi >= lo:
			m := uint32(1)<<(hi+1) - 1
			m &^= 1<<lo - 1
			out |= Depths(m)
		}
	}
	for f := 1; f <= NFloor; f++ {
		m := r.Mask[f-1]
		if m == 0 {
			continue
		}
		// The depths j >= f below satBit that w writes; each pair (x, f)
		// writes j+x of the root.
		wf := uint32(w) &^ (1 << satBit) &^ (1<<f - 1)
		if m&(1<<satBit) != 0 {
			// Every x > MaxX: from the least j on.
			if wf != 0 {
				out.AddFrom(bits.TrailingZeros32(wf) + satBit + MinX)
			}
			if satW {
				out.AddFrom(2*satBit + MinX)
			}
			m &^= 1 << satBit
		}
		for ; m != 0; m &= m - 1 {
			x := bits.TrailingZeros32(m) + MinX
			if satW {
				out.AddFrom(satBit + x)
			}
			switch {
			case wf == 0:
			case x > 0:
				if wf>>(satBit-x) != 0 {
					out |= 1 << satBit
				}
				out |= Depths(wf << x)
			case x < 0:
				out |= Depths(wf >> -x)
			default:
				out |= Depths(wf)
			}
		}
	}
	return out, least
}

// Exposes returns the least depth of the root's memory exposed when the
// sink's memory is exposed from depth e on, or -1.
func (r *Rel) Exposes(e int) int {
	least := -1
	note := func(d int) {
		d = max(d, 0)
		if least < 0 || d < least {
			least = d
		}
	}
	if r.Over != 0 {
		note(r.Over - 1)
	}
	r.Each(func(x, f int, sat bool) {
		note(max(e, f) + x)
	})
	return least
}

type Call struct {
	Kind          int
	Sym           int // CallStatic: index in the summary's symbols
	Name, Sig     string
	NArg, NResult int
}

type Flow struct {
	Kind, A, B int
	Rel        Rel
}

type Root struct {
	Kind, A, B int
	Writes     Depths
	Exposes    int // least exposed depth, or -1
	Flows      []Flow
}

// A Summary is a decoded summary. Plain has a bit for each param and,
// from bit 16, each result whose value holds no interface itself: only
// the memory it points to can. Flat has a bit for each param the memory
// of which holds no pointer.
type Summary struct {
	Flags           int
	NParam, NResult int
	Plain           int
	Flat            int
	Sig             string
	MName, MSig     string
	Calls           []Call
	Roots           []Root
	NSyms           int
}

// Encode returns s's data, the symbols' bytes zero.
func (s *Summary) Encode() []byte {
	var b []byte
	u := func(v int) { b = binary.AppendUvarint(b, uint64(v)) }
	str := func(v string) {
		u(len(v))
		b = append(b, v...)
	}
	u(Version)
	u(s.Flags)
	u(s.NParam)
	u(s.NResult)
	u(s.Plain)
	u(s.Flat)
	str(s.Sig)
	str(s.MName)
	str(s.MSig)
	u(len(s.Calls))
	for _, c := range s.Calls {
		u(c.Kind)
		switch c.Kind {
		case CallStatic:
			u(c.Sym)
		case CallMethod:
			str(c.Name)
			str(c.Sig)
		case CallFunc:
			str(c.Sig)
		}
		u(c.NArg)
		u(c.NResult)
	}
	u(len(s.Roots))
	for _, r := range s.Roots {
		u(r.Kind)
		u(r.A)
		u(r.B)
		u(int(r.Writes))
		u(r.Exposes + 1)
		u(len(r.Flows))
		for _, f := range r.Flows {
			u(f.Kind)
			u(f.A)
			u(f.B)
			for _, m := range f.Rel.Mask {
				u(int(m))
			}
			u(f.Rel.Over)
			u(f.Rel.OverX + satBit)
		}
	}
	u(s.NSyms)
	return append(b, make([]byte, s.NSyms)...)
}

var errCorrupt = errors.New("effsum: corrupt summary")

// Decode decodes a summary.
func Decode(b []byte) (*Summary, error) {
	bad := false
	u := func() int {
		v, n := binary.Uvarint(b)
		if n <= 0 || v > 1<<32 {
			bad = true
			b = nil
			return 0
		}
		b = b[n:]
		return int(v)
	}
	str := func() string {
		n := u()
		if n > len(b) {
			bad = true
			b = nil
			return ""
		}
		v := string(b[:n])
		b = b[n:]
		return v
	}
	if u() != Version {
		return nil, errors.New("effsum: unknown version")
	}
	s := &Summary{}
	s.Flags = u()
	s.NParam = u()
	s.NResult = u()
	s.Plain = u()
	s.Flat = u()
	s.Sig = str()
	s.MName = str()
	s.MSig = str()
	n := u()
	if bad || n > len(b) {
		return nil, errCorrupt
	}
	s.Calls = make([]Call, n)
	for i := range s.Calls {
		c := &s.Calls[i]
		c.Kind = u()
		switch c.Kind {
		case CallStatic:
			c.Sym = u()
		case CallMethod:
			c.Name = str()
			c.Sig = str()
		case CallFunc:
			c.Sig = str()
		default:
			return nil, errCorrupt
		}
		c.NArg = u()
		c.NResult = u()
	}
	n = u()
	if bad || n > len(b) {
		return nil, errCorrupt
	}
	s.Roots = make([]Root, n)
	for i := range s.Roots {
		r := &s.Roots[i]
		r.Kind = u()
		r.A = u()
		r.B = u()
		r.Writes = Depths(u())
		r.Exposes = u() - 1
		m := u()
		if bad || m > len(b) {
			return nil, errCorrupt
		}
		r.Flows = make([]Flow, m)
		for j := range r.Flows {
			f := &r.Flows[j]
			f.Kind = u()
			f.A = u()
			f.B = u()
			for k := range f.Rel.Mask {
				f.Rel.Mask[k] = uint32(u())
			}
			f.Rel.Over = u()
			f.Rel.OverX = u() - satBit
		}
	}
	s.NSyms = u()
	if bad || s.NSyms != len(b) {
		return nil, errCorrupt
	}
	return s, nil
}
