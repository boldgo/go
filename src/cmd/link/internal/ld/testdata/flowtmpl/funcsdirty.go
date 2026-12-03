// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A map stored into under a key that is not known gives all it holds to
// a load by key.

package main

import (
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

func main() {
	src := map[string]any{"u": all["u"]}
	src[os.Args[2]] = all["w"]
	fm := template.FuncMap{"u": src["u"]}
	t := template.Must(template.New("a").Funcs(fm).Parse(os.Args[1]))
	t.Execute(os.Stdout, D{})
}
