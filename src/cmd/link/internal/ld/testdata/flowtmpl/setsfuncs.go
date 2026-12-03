// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Set b's func, which prints what it is given, does not get what set a
// is given, so poke's store does not reach the map set a, whose texts are
// not known, is given.

package main

import (
	"fmt"
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (T) Hello() string { return "hello" }

func show(v any) string { return fmt.Sprint(v) }

func poke(v reflect.Value) {
	if m, ok := v.Interface().(map[string]any); ok {
		m["k"] = v.Interface()
	}
}

func main() {
	a := template.Must(template.New("a").Parse(os.Args[1]))
	b := template.Must(template.New("b").Funcs(template.FuncMap{"show": show}).Parse("{{show .}}"))
	b.Execute(os.Stdout, "b")
	a.Execute(os.Stdout, map[string]any{"k": T{}})
	poke(reflect.ValueOf(os.Args))
}
