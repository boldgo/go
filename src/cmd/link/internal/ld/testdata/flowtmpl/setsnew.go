// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A template made by new is of an unknown set, whose texts count.

package main

import (
	"os"
	"text/template"
)

type T struct{}

func (T) Run() string { return "run" }

func main() {
	a := template.Must(template.New("a").Parse("{{.Run}}"))
	a.Execute(os.Stdout, T{})
	b := new(template.Template)
	if _, err := b.Parse(os.Args[0]); err != nil {
		os.Exit(1)
	}
}
