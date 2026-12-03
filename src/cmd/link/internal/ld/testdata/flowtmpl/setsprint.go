// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// fmt prints so many values that its reads of them are summarized into
// R, but what templates print does not go there with them: poke's store
// into the maps R holds does not reach the map set a is given.

package main

import (
	"fmt"
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (T) Hello() string { return "hello" }

func poke() {
	v := reflect.ValueOf(T{}).Method(0)
	if m, ok := v.Interface().(map[string]any); ok {
		m["k"] = v.Interface()
	}
}

func main() {
	fmt.Sprint([]any{
		// many
	}...)
	a := template.Must(template.New("a").Parse(os.Args[1]))
	a.Execute(os.Stdout, map[string]any{"k": T{}})
	poke()
}
