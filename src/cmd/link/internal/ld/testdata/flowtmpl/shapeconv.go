// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Generic code converts a value of a struct type, which has no labels, to
// its type parameter.

package main

import (
	"os"
	"text/template"
)

type S struct {
	N int
	P *int
}

type U S

func (U) Hello() string { return "hello" }

type stamps interface{ S | U }

func put[T stamps](m map[string]any, v S) {
	x := T(v)
	m["k"] = &x
}

func main() {
	t := template.Must(template.New("a").Parse(os.Args[1]))
	m := map[string]any{}
	put[U](m, S{N: 1})
	t.Execute(os.Stdout, m)
}
