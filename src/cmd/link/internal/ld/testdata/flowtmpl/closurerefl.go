// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Reflection writes a U into the map that Get reads, through
// reflect.ValueOf inlined into main, so Get's result can be a U.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{ m map[string]any }

func (t *T) Get() any { return t.m["k"] }

type U int

func (U) Hello() string { return "hello" }

type W int

func (W) Bye() string { return "bye" }

func main() {
	t := &T{m: map[string]any{"k": W(2)}}
	reflect.ValueOf(t.m).SetMapIndex(reflect.ValueOf("k"), reflect.ValueOf(U(1)))
	tm := template.Must(template.New("").Parse(os.Args[1]))
	tm.Execute(os.Stdout, t)
}
