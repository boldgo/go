// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A FuncMap picked by key from a larger map, copied by key, holds only
// the funcs under the keys picked.

package main

import (
	"maps"
	"os"
	"text/template"
)

type U struct{}

func (U) Other() string { return "other" }

type W struct{}

type D struct{}

func (W) Hidden() string { return "hidden" }

var all = map[string]any{
	"u": func() U { return U{} },
	"w": func() W { return W{} },
}

func pick() template.FuncMap {
	src := map[string]any{}
	for k, v := range all {
		src[k] = v
	}
	cp := map[string]any{}
	maps.Copy(cp, src)
	names := []string{"u"}
	fm := template.FuncMap{}
	for _, name := range names {
		fm[name] = cp[name]
	}
	return fm
}

func main() {
	t := template.Must(template.New("a").Funcs(pick()).Parse(os.Args[1]))
	t.Execute(os.Stdout, D{})
}
