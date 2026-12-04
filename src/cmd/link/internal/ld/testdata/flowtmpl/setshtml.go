// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// As sets, with the set that runs from html/template.

package main

import (
	"html/template"
	"os"
	text "text/template"
)

type T struct{}

func (T) Run() string   { return "run" }
func (T) Other() string { return "other" }

func main() {
	a := template.Must(template.New("a").Parse("{{.Run}}"))
	a.ExecuteTemplate(os.Stdout, "a", T{})
	if _, err := text.New("b").Parse(os.Args[0]); err != nil {
		os.Exit(1)
	}
}
