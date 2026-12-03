// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The text is a string the link sets with -X.

package main

import (
	"os"
	"text/template"
)

type D struct{}

func (D) Name() string { return "name" }

var text string

func main() {
	t := template.Must(template.New("a").Parse(text))
	t.Execute(os.Stdout, D{})
}
