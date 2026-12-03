// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The text is a constant and a string the program never sets, which is "".

package main

import (
	"os"
	"text/template"
)

type D struct{}

func (D) Name() string { return "name" }

var suffix string

func main() {
	t := template.Must(template.New("a").Parse("{{.Name}}" + suffix))
	t.Execute(os.Stdout, D{})
}
