// errorcheck -0 -d=funcspec=2

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Test which calls the compiler specializes for a known function
// argument.

package p

import (
	"cmp"
	"slices"
)

func sortCompare(s []int) {
	slices.SortFunc(s, cmp.Compare[int]) // ERROR "specializing call to slices.pdqsortCmpFunc\[go.shape.int\] for cmp.Compare\[int\]"
}

func sortLiteral(s []string) {
	slices.SortFunc(s, func(a, b string) int { return len(a) - len(b) }) // ERROR "specializing call to slices.pdqsortCmpFunc\[go.shape.string\] for sortLiteral.func1"
}

func sortCapture(s []int, k int) {
	slices.SortFunc(s, func(a, b int) int { return a%k - b%k })
}

func sum(s []int, f func(int) int) int {
	n := 0
	for _, x := range s {
		n += f(x)
	}
	for _, x := range s {
		n -= f(x) / 2
	}
	for _, x := range s {
		n += f(x) / 3
	}
	return n
}

func double(x int) int { return 2 * x }

func sumDouble(s []int) int {
	return sum(s, double) // ERROR "specializing call to sum for double"
}

func twice(f func() int) int {
	a := f()
	b := f()
	c := f()
	if a < b {
		a, b = b, a
	}
	if b < c {
		b, c = c, b
	}
	return a - b + c
}

func one() int { return 1 }

// twice calls f outside loops: only a call in a loop gains.
func twiceOnce() int {
	return twice(one)
}

func twiceLoop(n int) int {
	t := 0
	for range n {
		t += twice(one) // ERROR "specializing call to twice for one"
	}
	return t
}
