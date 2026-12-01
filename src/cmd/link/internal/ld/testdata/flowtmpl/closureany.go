// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The data of a set whose text is not known holds an interface field,
// whose values the flow does not know.

package main

import (
	"os"
	"text/template"
)

type D struct {
	V any
}

func main() {
	t := template.Must(template.New("a").Parse(os.Args[1]))
	t.Execute(os.Stdout, D{1})
}
