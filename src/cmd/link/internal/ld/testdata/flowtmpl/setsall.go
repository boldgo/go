// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Running a template of an unknown set runs every set: set b, with any
// text, on a T.

package main

import (
	"os"
	"text/template"
)

type T struct{}

func (T) Run() string   { return "run" }
func (T) Other() string { return "other" }

func main() {
	template.Must(template.New("b").Parse(os.Args[0]))
	var c template.Template
	c.Parse("{{.Other}}")
	c.Execute(os.Stdout, T{})
}
