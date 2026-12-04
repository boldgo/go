// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A text made from slices of known strings, as a program extends the
// version template a library gives it with a commit that -X sets.

package main

import (
	"os"
	"text/template"
)

type T struct{ Version string }

func (*T) Name() string   { return "t" }
func (*T) Other() string  { return "o" }
func (*T) Unused() string { return "u" }

var (
	other  = "(.Other)"
	commit = ""
)

func versionTemplate() string { return "{{.Name}} {{.Version}}\n" }

func main() {
	vt := versionTemplate()
	text := vt[:len(vt)-1] + " {{" + other[1:7] + "}}"
	if len(commit) >= 7 {
		text += " (" + commit[:7] + ")"
	}
	template.Must(template.New("v").Parse(text+"\n")).Execute(os.Stdout, &T{})
}
