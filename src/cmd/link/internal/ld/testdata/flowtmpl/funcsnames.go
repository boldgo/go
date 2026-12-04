// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The names in a slice that is written are not known: a FuncMap picked by
// them can hold any func of the map they are picked from.

package main

import (
	"os"
	"text/template"
)

type U struct{}

func (U) Other() string { return "other" }

type W struct{}

func (W) Hidden() string { return "hidden" }

type D struct{}

var all = map[string]any{
	"u": func() U { return U{} },
	"w": func() W { return W{} },
}

func main() {
	names := []string{"u"}
	names[0] = os.Args[2]
	fm := template.FuncMap{}
	for _, name := range names {
		fm[name] = all[name]
	}
	t := template.Must(template.New("a").Funcs(fm).Parse(os.Args[1]))
	t.Execute(os.Stdout, D{})
}
