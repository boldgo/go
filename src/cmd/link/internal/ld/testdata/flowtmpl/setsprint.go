// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// What a template prints does not reach what reflection gives back, so
// poke's store does not reach the map set a, whose texts are not known,
// is given.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (T) Hello() string { return "hello" }

func poke(v reflect.Value) {
	if m, ok := v.Interface().(map[string]any); ok {
		m["k"] = v.Interface()
	}
}

func main() {
	a := template.Must(template.New("a").Parse(os.Args[1]))
	a.Execute(os.Stdout, map[string]any{"k": T{}})
	poke(reflect.ValueOf(os.Args))
}
