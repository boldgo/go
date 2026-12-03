// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Set b's func stores into the maps it is given, but it is not given
// those of set a, whose texts are not known.

package main

import (
	"encoding/json"
	"os"
	"text/template"
)

type T struct{}

func (T) Hello() string { return "hello" }

func set(v any) string {
	if m, ok := v.(map[string]any); ok {
		var x any
		json.Unmarshal([]byte(os.Args[2]), &x)
		m["k"] = x
	}
	return ""
}

func main() {
	a := template.Must(template.New("a").Parse(os.Args[1]))
	b := template.Must(template.New("b").Funcs(template.FuncMap{"set": set}).Parse("{{set .}}"))
	b.Execute(os.Stdout, "b")
	a.Execute(os.Stdout, map[string]any{"k": T{}})
}
