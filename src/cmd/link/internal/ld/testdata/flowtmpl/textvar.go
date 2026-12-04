// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The text is a concatenation with a variable that holds "" unless the
// program has arguments.

package main

import (
	"os"
	"text/template"
)

type D struct{}

func (D) Name() string { return "name" }

func main() {
	var x string
	if len(os.Args) > 1 {
		x = "X"
	}
	t := template.Must(template.New("a").Parse("{{.Name" + x + "}}"))
	t.Execute(os.Stdout, D{})
}
