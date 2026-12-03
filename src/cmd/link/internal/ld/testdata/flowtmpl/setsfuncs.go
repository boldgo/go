// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// As setsprint, through set b's func, which prints what it is given: it
// is not given what set a is.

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

func poke() {
	v := reflect.ValueOf(T{}).Method(0)
	if m, ok := v.Interface().(map[string]any); ok {
		m["k"] = v.Interface()
	}
}

func main() {
	show([]any{
		// many
	})
	a := template.Must(template.New("a").Parse(os.Args[1]))
	b := template.Must(template.New("b").Funcs(template.FuncMap{"show": show}).Parse("{{show .}}"))
	b.Execute(os.Stdout, "b")
	a.Execute(os.Stdout, map[string]any{"k": T{}})
	poke()
}
