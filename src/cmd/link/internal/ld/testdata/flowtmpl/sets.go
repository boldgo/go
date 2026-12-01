// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Two template sets: the one that runs has known texts, the other one
// gets any text but only to check it, so the names are known.

package main

import (
	"os"
	"text/template"
)

type T struct{}

func (T) Run() string   { return "run" }
func (T) Other() string { return "other" }

func render(t *template.Template, name string) {
	t.Lookup(name).Execute(os.Stdout, T{})
}

func check(text string) bool {
	_, err := template.New("b").Parse(text)
	return err == nil
}

func main() {
	a := template.Must(template.New("a").Parse(`{{define "x"}}{{.Run}}{{end}}`))
	render(a, "x")
	if !check(os.Args[0]) {
		os.Exit(1)
	}
}
