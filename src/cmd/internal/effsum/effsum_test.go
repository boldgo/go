// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package effsum

import (
	"math/rand"
	"testing"
)

// thenPairs is Then composed pair by pair.
func thenPairs(r, o *Rel) Rel {
	var out Rel
	if o.Over != 0 && !r.Empty() {
		out.AddOver(o.Over-1, sumX(r.most(), o.OverX))
	}
	if r.Over != 0 {
		o.Each(func(x2, f2 int, sat2 bool) {
			most := x2
			if sat2 {
				most = NoBound
			}
			out.AddOver(max(r.Over-1, f2)+x2, sumX(r.OverX, most))
		})
	}
	r.Each(func(x1, f1 int, sat1 bool) {
		o.Each(func(x2, f2 int, sat2 bool) {
			if sat1 || sat2 {
				out.AddFrom(x1+x2, max(f1, f2-x1))
			} else {
				out.Add(x1+x2, max(f1, f2-x1))
			}
		})
	})
	return out
}

// writesPairs is Writes pair by pair and depth by depth.
func writesPairs(r *Rel, w Depths) (Depths, int) {
	var out Depths
	least := -1
	for j := 0; j <= satBit && r.Over != 0; j++ {
		switch {
		case w&(1<<j) == 0:
		case j == satBit || r.OverX >= NoBound:
			out.AddFrom(r.Over - 1)
		default:
			for d := r.Over - 1; d <= j+r.OverX; d++ {
				out.Add(d)
			}
		}
	}
	r.Each(func(x, f int, sat bool) {
		satW := false
		for j := 0; j <= satBit; j++ {
			if w&(1<<j) == 0 {
				continue
			}
			if j == satBit {
				satW = true
				continue
			}
			if j < f {
				continue
			}
			if sat {
				out.AddFrom(j + x)
			} else {
				out.Add(j + x)
			}
		}
		if satW {
			out.AddFrom(max(satBit, f) + x)
		}
	})
	return out, least
}

func randRel(rng *rand.Rand) Rel {
	var r Rel
	for i := range r.Mask {
		switch rng.Intn(5) {
		case 0:
		case 1:
			r.Mask[i] = 1 << rng.Intn(32)
		case 4:
			r.Mask[i] = ^uint32(0)<<rng.Intn(33) | 1<<rng.Intn(32)
		case 2:
			r.Mask[i] = rng.Uint32() & rng.Uint32() & rng.Uint32()
		default:
			r.Mask[i] = rng.Uint32()
		}
	}
	if rng.Intn(4) == 0 {
		x := NoBound
		if rng.Intn(4) != 0 {
			x = rng.Intn(14) - 10
		}
		r.AddOver(rng.Intn(8), x)
	}
	return r
}

// grid holds, for each depth j of the sink below 64, the depths of the
// root below 64 that its memory can be.
type grid [64]uint64

func claims(r *Rel) *grid {
	var g grid
	r.Each(func(x, f int, sat bool) {
		for j := f; j < len(g); j++ {
			switch k := j + x; {
			case sat && k < len(g):
				g[j] |= ^uint64(0) << k
			case !sat && k >= 0 && k < len(g):
				g[j] |= 1 << k
			}
		}
	})
	if r.Over != 0 {
		for j := range g {
			for k := r.Over - 1; k < len(g) && (r.OverX >= NoBound || k <= j+r.OverX); k++ {
				g[j] |= 1 << k
			}
		}
	}
	return &g
}

func TestThen(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for n := 0; n < 200000; n++ {
		r, o := randRel(rng), randRel(rng)
		if got, want := r.Then(&o), thenPairs(&r, &o); got != want {
			t.Fatalf("%v.Then(%v) = %v, want %v", r, o, got, want)
		}
	}
}

// TestThenSound checks that Then claims every depth a path through the
// node can reach.
func TestThenSound(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	for n := 0; n < 20000; n++ {
		r, o := randRel(rng), randRel(rng)
		out := r.Then(&o)
		g1, g2, g := claims(&r), claims(&o), claims(&out)
		for j := range g1 {
			var want uint64
			for m := range g2 {
				if g1[j]&(1<<m) != 0 {
					want |= g2[m]
				}
			}
			if want&^g[j] != 0 {
				t.Fatalf("%v.Then(%v) = %v: sink depth %d misses root depths %#x", r, o, out, j, want&^g[j])
			}
		}
	}
}

func TestWrites(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	for n := 0; n < 200000; n++ {
		r := randRel(rng)
		w := Depths(randRel(rng).Mask[0])
		got, gl := r.Writes(w)
		want, wl := writesPairs(&r, w)
		if got != want || gl != wl {
			t.Fatalf("%v.Writes(%#x) = %#x, %d, want %#x, %d", r, w, got, gl, want, wl)
		}
	}
}

// TestWritesSound checks that Writes claims every depth of the root that
// the sink's written memory can be.
func TestWritesSound(t *testing.T) {
	rng := rand.New(rand.NewSource(5))
	for n := 0; n < 20000; n++ {
		r := randRel(rng)
		w := Depths(randRel(rng).Mask[0])
		got, _ := r.Writes(w)
		g := claims(&r)
		for j := range g {
			if !w.Has(j) {
				continue
			}
			for k := range len(g) {
				if g[j]&(1<<k) != 0 && !got.Has(k) {
					t.Fatalf("%v.Writes(%#x) = %#x: depth %d of the sink is %d of the root", r, w, got, j, k)
				}
			}
		}
	}
}

func TestDepthsEach(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	for n := 0; n < 10000; n++ {
		s := Depths(rng.Uint32() & rng.Uint32())
		var got Depths
		sat := s.Each(func(d int) { got |= 1 << d })
		if sat {
			got |= 1 << satBit
		}
		if got != s {
			t.Fatalf("Each(%#x) gave %#x", s, got)
		}
	}
}
