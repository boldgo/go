// errorcheck -0 -d=vectorize=2

//go:build (amd64 || arm64) && goexperiment.simdstable

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Check which loops the vectorizer vectorizes.

package p

func sumInt32(a []int32) int32 {
	var s int32
	for _, x := range a { // ERROR "vectorized loop \(4-byte elements, [0-9]+ lanes, add reduction\)"
		s += x
	}
	return s
}

func sumUint8(a []uint8) (s uint8) {
	for i := 0; i < len(a); i++ { // ERROR "vectorized loop \(1-byte elements, [0-9]+ lanes, add reduction\)"
		s += a[i]
	}
	return
}

func subInt64(a []int64, s int64) int64 {
	for _, x := range a { // ERROR "vectorized loop .*add reduction"
		s -= x
	}
	return s
}

func bits(a []uint64) (and, or, xor uint64) {
	and = ^uint64(0)
	for _, x := range a { // ERROR "vectorized loop .*reduction.*reduction.*reduction"
		and &= x
		or |= x
		xor ^= x
	}
	return
}

func minInt32(a []int32) int32 {
	m := int32(1<<31 - 1)
	for _, x := range a { // ERROR "vectorized loop .*min reduction"
		m = min(m, x)
	}
	return m
}

func maxUint8(a []uint8) uint8 {
	var m uint8
	for _, x := range a { // ERROR "vectorized loop .*max reduction"
		if x > m {
			m = x
		}
	}
	return m
}

func maxInt16(a []int16, m int16) int16 {
	for _, x := range a { // ERROR "vectorized loop .*max reduction"
		m = max(m, x)
	}
	return m
}

func dot(a, b []int32) int32 {
	var s int32
	for i := range a { // ERROR "vectorized loop .*add reduction"
		s += a[i] * b[i]
	}
	return s
}

func add(d, a, b []int32) {
	for i := range d { // ERROR "vectorized loop \(4-byte elements, [0-9]+ lanes, 1 stores\)"
		d[i] = a[i] + b[i]
	}
}

func floats(y, x []float64, a float64) {
	for i := range y { // ERROR "vectorized loop .*1 stores"
		y[i] = (y[i] - a) * x[i]
	}
}

func div(d, a []float32) {
	for i := range d { // ERROR "vectorized loop"
		d[i] = a[i] / 3
	}
}

func shifts(d, a []uint32) {
	for i := range d { // ERROR "vectorized loop"
		d[i] = a[i]<<5 | a[i]>>27
	}
}

func andNot(d, a []uint16) {
	for i := range d { // ERROR "vectorized loop"
		d[i] = d[i] &^ a[i]
	}
}

func minMax(d, a, b []int16) {
	for i := range d { // ERROR "vectorized loop"
		d[i] = max(min(a[i], b[i]), -100)
	}
}

func negate(d []int32) {
	for i := range d { // ERROR "vectorized loop"
		d[i] = -d[i]
	}
}

func fill(d []uint64, x uint64) {
	for i := range d { // ERROR "vectorized loop"
		d[i] = x ^ 0xff
	}
}

func array(p *[64]int32, q *[64]int32) {
	for i := range p { // ERROR "vectorized loop"
		p[i] += q[i]
	}
}

func offset(d, a []int32, k int) {
	for i := k; i < len(d)-1; i++ { // ERROR "vectorized loop"
		d[i] = a[i+1] - a[i]
	}
}

// Not vectorized.

func sumFloat(a []float64) float64 {
	var s float64
	for _, x := range a { // reassociation changes the result
		s += x
	}
	return s
}

//go:noinline
func f(x int32) int32 { return x }

func call(d, a []int32) {
	for i := range d {
		d[i] = f(a[i])
	}
}

func varShift(d, a []uint32, s uint) {
	for i := range d {
		d[i] = a[i] << s
	}
}

func prefix(d []int32) {
	var s int32
	for i := range d {
		s += d[i]
		d[i] = s
	}
}

func recurrence(d []int32) {
	for i := 0; i < len(d)-1; i++ {
		d[i+1] = d[i] + 1
	}
}

func divide(d, a []int32) {
	for i := range d {
		d[i] = a[i] / 7
	}
}

func mixed(d []int64, a []int32) {
	for i := range d {
		d[i] = int64(a[i])
	}
}

func early(a []int32, x int32) int {
	for i, y := range a {
		if y == x {
			return i
		}
	}
	return -1
}

func minInt64(a []int64) int64 {
	m := int64(0)
	for _, x := range a {
		m = min(m, x)
	}
	return m
}

func stride(d []int32) {
	for i := 0; i < len(d); i += 2 {
		d[i] = 0
	}
}

func down(d []int32) {
	for i := len(d) - 1; i >= 0; i-- {
		d[i]++
	}
}
