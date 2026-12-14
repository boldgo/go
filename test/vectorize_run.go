// run

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Check vectorized loops against scalar loops that can't be vectorized:
// every element type, every length up to 70, sub-slices at different
// offsets, overlapping operands in both directions, values at the limits of
// their types, and panics at the same index after the same stores.

package main

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"runtime"
	"sync"
	"sync/atomic"
)

type integer interface {
	~int8 | ~int16 | ~int32 | ~int64 | ~int | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uint | ~uintptr
}

type float interface {
	~float32 | ~float64
}

type number interface {
	integer | float
}

// inc keeps the reference loops from being vectorized.
//
//go:noinline
func inc(i int) int { return i + 1 }

// Element-wise loops, vectorized (v) and reference (r).

//go:noinline
func vAdd[T number](d, a, b []T) {
	for i := range d {
		d[i] = a[i] + b[i]
	}
}

//go:noinline
func rAdd[T number](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i] + b[i]
	}
}

//go:noinline
func vSub[T number](d, a, b []T) {
	for i := range d {
		d[i] = a[i] - b[i]
	}
}

//go:noinline
func rSub[T number](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i] - b[i]
	}
}

//go:noinline
func vMul[T number](d, a, b []T) {
	for i := range d {
		d[i] = a[i] * b[i]
	}
}

//go:noinline
func rMul[T number](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i] * b[i]
	}
}

//go:noinline
func vMulAdd[T number](d, a, b []T) {
	for i := range d {
		d[i] = a[i]*b[i] + d[i]
	}
}

//go:noinline
func rMulAdd[T number](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i]*b[i] + d[i]
	}
}

//go:noinline
func vDiv[T float](d, a, b []T) {
	for i := range d {
		d[i] = a[i] / b[i]
	}
}

//go:noinline
func rDiv[T float](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i] / b[i]
	}
}

//go:noinline
func vNeg[T number](d, a, b []T) {
	for i := range d {
		d[i] = -a[i]
	}
}

//go:noinline
func rNeg[T number](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = -a[i]
	}
}

//go:noinline
func vScale[T number](d, a, b []T) {
	k := b[0]
	for i := range d {
		d[i] = a[i]*k - 3
	}
}

//go:noinline
func rScale[T number](d, a, b []T) {
	k := b[0]
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i]*k - 3
	}
}

//go:noinline
func vAnd[T integer](d, a, b []T) {
	for i := range d {
		d[i] = a[i] & b[i]
	}
}

//go:noinline
func rAnd[T integer](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i] & b[i]
	}
}

//go:noinline
func vOrXor[T integer](d, a, b []T) {
	for i := range d {
		d[i] = a[i] | b[i] ^ 0x55
	}
}

//go:noinline
func rOrXor[T integer](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i] | b[i] ^ 0x55
	}
}

//go:noinline
func vAndNot[T integer](d, a, b []T) {
	for i := range d {
		d[i] = a[i] &^ b[i]
	}
}

//go:noinline
func rAndNot[T integer](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i] &^ b[i]
	}
}

//go:noinline
func vNot[T integer](d, a, b []T) {
	for i := range d {
		d[i] = ^a[i]
	}
}

//go:noinline
func rNot[T integer](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = ^a[i]
	}
}

//go:noinline
func vShifts[T integer](d, a, b []T) {
	for i := range d {
		d[i] = a[i]<<3 + b[i]>>5
	}
}

//go:noinline
func rShifts[T integer](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = a[i]<<3 + b[i]>>5
	}
}

//go:noinline
func vMin[T integer](d, a, b []T) {
	for i := range d {
		d[i] = min(a[i], b[i])
	}
}

//go:noinline
func rMin[T integer](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		d[i] = min(a[i], b[i])
	}
}

//go:noinline
func vMax[T integer](d, a, b []T) {
	for i := range d {
		x, y := a[i], b[i]
		if x < y {
			x = y
		}
		d[i] = x
	}
}

//go:noinline
func rMax[T integer](d, a, b []T) {
	for i := 0; i < len(d); i = inc(i) {
		x, y := a[i], b[i]
		if x < y {
			x = y
		}
		d[i] = x
	}
}

//go:noinline
func vInPlace[T number](d, a, b []T) {
	for i := range a {
		d[i] += a[i]
	}
}

//go:noinline
func rInPlace[T number](d, a, b []T) {
	for i := 0; i < len(a); i = inc(i) {
		d[i] += a[i]
	}
}

//go:noinline
func vStencil[T number](d, a, b []T) {
	for i := 0; i < len(d)-1; i++ {
		d[i] = a[i+1] - a[i]
	}
}

//go:noinline
func rStencil[T number](d, a, b []T) {
	for i := 0; i < len(d)-1; i = inc(i) {
		d[i] = a[i+1] - a[i]
	}
}

//go:noinline
func vFrom[T number](d, a, b []T) {
	for i := len(b); i < len(d); i++ {
		d[i] = a[i] + 1
	}
}

//go:noinline
func rFrom[T number](d, a, b []T) {
	for i := len(b); i < len(d); i = inc(i) {
		d[i] = a[i] + 1
	}
}

//go:noinline
func vTwoStores[T number](d, a, b []T) {
	for i := range a {
		d[i] = a[i]
		b[i] = a[i] + 1
	}
}

//go:noinline
func rTwoStores[T number](d, a, b []T) {
	for i := 0; i < len(a); i = inc(i) {
		d[i] = a[i]
		b[i] = a[i] + 1
	}
}

//go:noinline
func vFill[T number](d, a, b []T) {
	x := b[0]
	for i := range d {
		d[i] = x
	}
}

//go:noinline
func rFill[T number](d, a, b []T) {
	x := b[0]
	for i := 0; i < len(d); i = inc(i) {
		d[i] = x
	}
}

// Reductions.

//go:noinline
func vSum[T number](a []T, s T) T {
	for _, x := range a {
		s += x
	}
	return s
}

//go:noinline
func rSum[T number](a []T, s T) T {
	for i := 0; i < len(a); i = inc(i) {
		s += a[i]
	}
	return s
}

//go:noinline
func vSubRed[T integer](a []T, s T) T {
	for i := range a {
		s -= a[i] * 3
	}
	return s
}

//go:noinline
func rSubRed[T integer](a []T, s T) T {
	for i := 0; i < len(a); i = inc(i) {
		s -= a[i] * 3
	}
	return s
}

//go:noinline
func vAndRed[T integer](a []T, s T) T {
	for _, x := range a {
		s &= x | 1
	}
	return s
}

//go:noinline
func rAndRed[T integer](a []T, s T) T {
	for i := 0; i < len(a); i = inc(i) {
		s &= a[i] | 1
	}
	return s
}

//go:noinline
func vOrRed[T integer](a []T, s T) T {
	for _, x := range a {
		s |= x
	}
	return s
}

//go:noinline
func rOrRed[T integer](a []T, s T) T {
	for i := 0; i < len(a); i = inc(i) {
		s |= a[i]
	}
	return s
}

//go:noinline
func vXorRed[T integer](a []T, s T) T {
	for _, x := range a {
		s ^= x
	}
	return s
}

//go:noinline
func rXorRed[T integer](a []T, s T) T {
	for i := 0; i < len(a); i = inc(i) {
		s ^= a[i]
	}
	return s
}

//go:noinline
func vMinRed[T integer](a []T, s T) T {
	for _, x := range a {
		s = min(s, x)
	}
	return s
}

//go:noinline
func rMinRed[T integer](a []T, s T) T {
	for i := 0; i < len(a); i = inc(i) {
		s = min(s, a[i])
	}
	return s
}

//go:noinline
func vMaxRed[T integer](a []T, s T) T {
	for _, x := range a {
		if x > s {
			s = x
		}
	}
	return s
}

//go:noinline
func rMaxRed[T integer](a []T, s T) T {
	for i := 0; i < len(a); i = inc(i) {
		if a[i] > s {
			s = a[i]
		}
	}
	return s
}

//go:noinline
func vDot[T integer](a []T, s T) T {
	b := a[len(a)/2:]
	for i := range b {
		s += a[i] * b[i]
	}
	return s
}

//go:noinline
func rDot[T integer](a []T, s T) T {
	b := a[len(a)/2:]
	for i := 0; i < len(b); i = inc(i) {
		s += a[i] * b[i]
	}
	return s
}

type binop[T number] struct {
	name string
	v, r func(d, a, b []T)
}

type redop[T number] struct {
	name string
	v, r func(a []T, s T) T
}

func intBinops[T integer]() []binop[T] {
	return append(numBinops[T](),
		binop[T]{"and", vAnd[T], rAnd[T]},
		binop[T]{"orxor", vOrXor[T], rOrXor[T]},
		binop[T]{"andnot", vAndNot[T], rAndNot[T]},
		binop[T]{"not", vNot[T], rNot[T]},
		binop[T]{"shifts", vShifts[T], rShifts[T]},
		binop[T]{"min", vMin[T], rMin[T]},
		binop[T]{"max", vMax[T], rMax[T]},
	)
}

func floatBinops[T float]() []binop[T] {
	return append(numBinops[T](),
		binop[T]{"div", vDiv[T], rDiv[T]},
	)
}

func numBinops[T number]() []binop[T] {
	return []binop[T]{
		{"add", vAdd[T], rAdd[T]},
		{"sub", vSub[T], rSub[T]},
		{"mul", vMul[T], rMul[T]},
		{"muladd", vMulAdd[T], rMulAdd[T]},
		{"neg", vNeg[T], rNeg[T]},
		{"scale", vScale[T], rScale[T]},
		{"inplace", vInPlace[T], rInPlace[T]},
		{"stencil", vStencil[T], rStencil[T]},
		{"from", vFrom[T], rFrom[T]},
		{"twostores", vTwoStores[T], rTwoStores[T]},
		{"fill", vFill[T], rFill[T]},
	}
}

func intRedops[T integer]() []redop[T] {
	return []redop[T]{
		{"sum", vSum[T], rSum[T]},
		{"subred", vSubRed[T], rSubRed[T]},
		{"andred", vAndRed[T], rAndRed[T]},
		{"orred", vOrRed[T], rOrRed[T]},
		{"xorred", vXorRed[T], rXorRed[T]},
		{"minred", vMinRed[T], rMinRed[T]},
		{"maxred", vMaxRed[T], rMaxRed[T]},
		{"dot", vDot[T], rDot[T]},
	}
}

func floatRedops[T float]() []redop[T] {
	return []redop[T]{{"sum", vSum[T], rSum[T]}}
}

var failures atomic.Int32

func fail(format string, args ...any) {
	fmt.Printf(format+"\n", args...)
	if failures.Add(1) > 50 {
		os.Exit(1)
	}
}

func same[T number](x, y T) bool {
	if x != x && y != y {
		return true // NaN payloads are unspecified
	}
	if x == 0 && y == 0 {
		return fmt.Sprint(1/float64(x)) == fmt.Sprint(1/float64(y))
	}
	return x == y
}

// call runs f, and returns what it panicked with.
func call(f func()) (p string) {
	defer func() {
		if e := recover(); e != nil {
			p = fmt.Sprint(e)
		}
	}()
	f()
	return ""
}

// values returns the interesting values of T: its limits, and values near
// zero and near the limits.
func values[T number]() []T {
	var vs []T
	var z T
	switch any(z).(type) {
	case float32, float64:
		for _, f := range []float64{0, math.Copysign(0, -1), 1, -1, 0.5, math.Inf(1), math.Inf(-1), math.NaN(), 5e-324, 1e30, -1e-30} {
			vs = append(vs, T(f))
		}
		return vs
	}
	bits := 8 * sizeof[T]()
	ones := uint64(1)<<bits - 1
	max, min := ones, uint64(0)
	if T(ones) < 0 {
		max = ones >> 1
		min = max + 1
	}
	for _, x := range []uint64{0, 1, 2, 3, max, min, max - 1, min + 1, ones >> 1, ones} {
		vs = append(vs, T(x))
	}
	return vs
}

func sizeof[T number]() int {
	var z T
	switch any(z).(type) {
	case int8, uint8:
		return 1
	case int16, uint16:
		return 2
	case int32, uint32, float32:
		return 4
	}
	return 8
}

func fillRand[T number](r *rand.Rand, s []T) {
	vs := values[T]()
	for i := range s {
		switch r.Intn(4) {
		case 0:
			s[i] = vs[r.Intn(len(vs))]
		case 1:
			s[i] = T(r.Intn(200) - 100)
		default:
			var z T
			switch any(z).(type) {
			case float32:
				s[i] = T(math.Float32frombits(r.Uint32()))
			case float64:
				s[i] = T(math.Float64frombits(r.Uint64()))
			default:
				s[i] = T(r.Uint64())
			}
		}
	}
}

const pad = 80

// checkBinop runs op with d, a and b of length n at offsets od, oa and ob in
// a shared buffer, or a and b in buffers of their own if shared is false, and
// with b of length nb.
func checkBinop[T number](typ string, op binop[T], r *rand.Rand, n, na, nb, od, oa, ob int, shared bool) {
	size := 3*pad + 3*n
	buf := make([]T, size)
	fillRand(r, buf)
	run := func(f func(d, a, b []T)) ([]T, string) {
		x := append([]T(nil), buf...)
		ax, bx := x, x
		if !shared {
			ax = append([]T(nil), x...)
			bx = append([]T(nil), x...)
		}
		d := x[od : od+n]
		a := ax[oa : oa+na]
		b := bx[ob : ob+nb]
		p := call(func() { f(d, a, b) })
		if !shared {
			x = append(append(x, ax...), bx...)
		}
		return x, p
	}
	xv, pv := run(op.v)
	xr, pr := run(op.r)
	if pv != pr {
		fail("%s %s n=%d na=%d nb=%d od=%d oa=%d ob=%d shared=%v: panic %q, want %q", typ, op.name, n, na, nb, od, oa, ob, shared, pv, pr)
		return
	}
	for i := range xv {
		if !same(xv[i], xr[i]) {
			fail("%s %s n=%d na=%d nb=%d od=%d oa=%d ob=%d shared=%v: buf[%d] = %v, want %v", typ, op.name, n, na, nb, od, oa, ob, shared, i, xv[i], xr[i])
			return
		}
	}
}

func checkRedop[T number](typ string, op redop[T], a []T, s T) {
	var gv, gr T
	pv := call(func() { gv = op.v(a, s) })
	pr := call(func() { gr = op.r(a, s) })
	if pv != pr || !same(gv, gr) {
		fail("%s %s len=%d s=%v: got %v (panic %q), want %v (panic %q)", typ, op.name, len(a), s, gv, pv, gr, pr)
	}
}

func testType[T number](typ string, binops []binop[T], redops []redop[T]) {
	r := rand.New(rand.NewSource(int64(len(typ))))
	for _, op := range binops {
		for n := 0; n <= 70; n++ {
			// Separate operands, at all alignments.
			for o := 0; o < 4; o++ {
				checkBinop(typ, op, r, n, n, n, pad+o, pad+n+pad/2, 2*pad+2*n, true)
			}
			// Operands shorter than the loop: panics.
			checkBinop(typ, op, r, n, n/2, n, pad, 2*pad, 2*pad+n, false)
			checkBinop(typ, op, r, n, n, n-n/3, pad, 2*pad, 2*pad+n, false)
			// Overlapping operands, both ways, at all distances up to
			// past the vector size.
			for k := range 9 {
				dist := k - 1
				if k > 2 {
					dist = r.Intn(81) - 40
				}
				checkBinop(typ, op, r, n, n, n, pad, pad+dist, 2*pad+2*n, true)
				checkBinop(typ, op, r, n, n, n, pad, 2*pad+2*n, pad+dist, true)
			}
		}
		// Random shapes.
		for range 300 {
			n := r.Intn(200)
			na, nb := n, n
			if r.Intn(4) == 0 {
				na = r.Intn(n + 1)
			}
			if r.Intn(4) == 0 {
				nb = r.Intn(n + 1)
			}
			checkBinop(typ, op, r, n, na, nb, pad+r.Intn(pad), pad+r.Intn(pad+n), pad+r.Intn(pad+n), r.Intn(2) == 0)
		}
	}
	vs := values[T]()
	for _, op := range redops {
		for n := 0; n <= 70; n++ {
			a := make([]T, n+3)
			for _, s := range vs {
				for _, x := range vs {
					for i := range a {
						a[i] = x
					}
					checkRedop(typ, op, a[1:n+1], s)
				}
				fillRand(r, a)
				checkRedop(typ, op, a[:n], s)
				checkRedop(typ, op, a[3:], s)
			}
		}
		for range 300 {
			a := make([]T, r.Intn(300))
			fillRand(r, a)
			var s [1]T
			fillRand(r, s[:])
			checkRedop(typ, op, a, s[0])
		}
	}
}

type myInt int32

// preempt runs vector loops while the garbage collector preempts them, to
// check that async preemption preserves the vector registers.
func preempt() {
	a := make([]int32, 1<<16)
	b := make([]float64, 1<<14)
	for i := range a {
		a[i] = int32(i*7 + 1)
	}
	for i := range b {
		b[i] = float64(i) + 0.25
	}
	want := rSum(a, 0)
	k := b[3]
	d := make([]float64, len(b))
	rScale(d, b, []float64{k})
	wantd := append([]float64(nil), d...)
	var wg sync.WaitGroup
	var stop atomic.Bool
	for range 2 {
		wg.Go(func() {
			e := make([]float64, len(b))
			for !stop.Load() {
				if got := vSum(a, 0); got != want {
					fail("preempted sum = %d, want %d", got, want)
				}
				vScale(e, b, []float64{k})
				for i := range e {
					if e[i] != wantd[i] {
						fail("preempted scale[%d] = %v, want %v", i, e[i], wantd[i])
						break
					}
				}
			}
		})
	}
	for range 200 {
		runtime.GC()
		runtime.Gosched()
	}
	stop.Store(true)
	wg.Wait()
}

func main() {
	testType("int8", intBinops[int8](), intRedops[int8]())
	testType("int16", intBinops[int16](), intRedops[int16]())
	testType("int32", intBinops[int32](), intRedops[int32]())
	testType("int64", intBinops[int64](), intRedops[int64]())
	testType("int", intBinops[int](), intRedops[int]())
	testType("uint8", intBinops[uint8](), intRedops[uint8]())
	testType("uint16", intBinops[uint16](), intRedops[uint16]())
	testType("uint32", intBinops[uint32](), intRedops[uint32]())
	testType("uint64", intBinops[uint64](), intRedops[uint64]())
	testType("uint", intBinops[uint](), intRedops[uint]())
	testType("uintptr", intBinops[uintptr](), intRedops[uintptr]())
	testType("myInt", intBinops[myInt](), intRedops[myInt]())
	testType("float32", floatBinops[float32](), floatRedops[float32]())
	testType("float64", floatBinops[float64](), floatRedops[float64]())
	preempt()
	if failures.Load() > 0 {
		os.Exit(1)
	}
}
