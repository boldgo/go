// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A slice appended to a nil slice holds only what is appended.

package main

import (
	"os"
	"text/template"
)

type T struct{ N int }

func (T) Hello() string { return "hello" }

func main() {
	t := template.Must(template.New("a").Parse(os.Args[1]))
	xs := []any{T{1}}
	t.Execute(os.Stdout, append([]any(nil), xs...))
}
