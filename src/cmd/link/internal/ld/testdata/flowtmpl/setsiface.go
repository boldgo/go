// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The set with any text runs through an interface, on a T: it can call
// any method of T.

package main

import (
	"io"
	"os"
	"text/template"
)

type T struct{}

func (T) Run() string { return "run" }

type executor interface {
	Execute(io.Writer, any) error
}

func main() {
	a := template.Must(template.New("a").Parse("{{.Run}}"))
	a.Execute(os.Stdout, T{})
	b, err := template.New("b").Parse(os.Args[0])
	if err != nil {
		os.Exit(1)
	}
	var e executor = b
	e.Execute(os.Stdout, T{})
}
