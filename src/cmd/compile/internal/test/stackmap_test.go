// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package test

import (
	"fmt"
	"internal/testenv"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestStackMapLarge checks the garbage collector and stack copying in
// functions whose stack maps need the long header: more than 255 maps,
// and more than 255 pointer words of locals or arguments.
func TestStackMapLarge(t *testing.T) {
	testenv.MustHaveGoRun(t)
	t.Parallel()

	const n = 300
	var b strings.Builder
	b.WriteString(`package main

import "runtime"

type T struct{ v int }

var sink []int

//go:noinline
func mk(i int) *T { return &T{v: i} }

//go:noinline
func grow(n int) int {
	var buf [64]byte
	buf[n%64] = byte(n)
	if n == 0 {
		return int(buf[0])
	}
	return grow(n-1) + int(buf[n%64])
}

//go:noinline
func use(p *T) int {
	runtime.GC()
	for range 100 {
		sink = make([]int, 4)
	}
	grow(200)
	return p.v
}

`)
	fmt.Fprintf(&b, "//go:noinline\nfunc manyMaps() int {\n")
	for i := range n {
		fmt.Fprintf(&b, "\tp%d := mk(%d)\n", i, i)
	}
	b.WriteString("\ts := 0\n")
	for i := range n {
		fmt.Fprintf(&b, "\ts += use(p%d)\n", i)
	}
	b.WriteString("\treturn s\n}\n\n")

	fmt.Fprintf(&b, `//go:noinline
func bigLocals() int {
	var ps [%d]*T
	for i := range ps {
		ps[i] = mk(i)
	}
	s := use(ps[0])
	for _, p := range ps {
		s += p.v
	}
	return s
}

//go:noinline
func bigArgs(ps [%[1]d]*T) int {
	s := use(ps[0])
	for _, p := range ps {
		s += p.v
	}
	return s
}

func main() {
	const want = %[1]d * (%[1]d - 1) / 2
	if got := manyMaps(); got != want {
		panic(got)
	}
	if got := bigLocals(); got != want {
		panic(got)
	}
	var ps [%[1]d]*T
	for i := range ps {
		ps[i] = mk(i)
	}
	if got := bigArgs(ps); got != want {
		panic(got)
	}
	println("ok")
}
`, n)

	dir := t.TempDir()
	src := filepath.Join(dir, "x.go")
	if err := os.WriteFile(src, []byte(b.String()), 0644); err != nil {
		t.Fatal(err)
	}
	out, err := testenv.Command(t, testenv.GoToolPath(t), "run", src).CombinedOutput()
	if err != nil || string(out) != "ok\n" {
		t.Fatalf("go run: %v\n%s", err, out)
	}
}
