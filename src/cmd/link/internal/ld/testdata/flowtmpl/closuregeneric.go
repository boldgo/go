// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Generic code converts a value of a type parameter to an interface with
// the type its dictionary holds, here in a closure that captures it.

package main

import (
	"os"
	"text/template"
)

type T struct{ N int }

func (T) Hello() string { return "hello" }

func run[V any](text string, v V) {
	t := template.Must(template.New("a").Parse(text))
	func() {
		t.Execute(os.Stdout, v)
	}()
}

func main() {
	run(os.Args[1], T{1})
}
