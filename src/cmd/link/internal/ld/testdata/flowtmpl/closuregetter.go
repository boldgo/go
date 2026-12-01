// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A method only the template calls writes a U into the data's map, so
// the map's values can be a U, though main only stores a W there.

package main

import (
	"os"
	"text/template"
)

type T struct{ M map[string]any }

func (t *T) Fill() string {
	t.M["k"] = U(1)
	return ""
}

type U int

func (U) Hello() string { return "hello" }

type W int

func (W) Bye() string { return "bye" }

func main() {
	t := &T{M: map[string]any{"k": W(2)}}
	tm := template.Must(template.New("").Parse(os.Args[1]))
	tm.Execute(os.Stdout, t)
}
