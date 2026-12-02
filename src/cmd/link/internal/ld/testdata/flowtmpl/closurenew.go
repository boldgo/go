// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// What reflection makes of a type a Type describes is a value of that
// type, whose methods a template can call.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{ Name string }

func (*T) Hello() string { return "hello" }

type U struct{}

func (U) Other() string { return "other" }

type W struct{ U U }

func main() {
	v := reflect.New(reflect.TypeOf(T{}))
	m := reflect.MakeMap(reflect.TypeOf(map[string]U{}))
	m.SetMapIndex(reflect.ValueOf("u"), reflect.Zero(reflect.TypeOf(U{})))
	f := reflect.New(reflect.TypeOf(W{}).Field(0).Type)
	data := map[string]any{"T": v.Interface(), "M": m.Interface(), "F": f.Interface()}
	t := template.Must(template.New("a").Parse(os.Args[1]))
	if err := t.Execute(os.Stdout, data); err != nil {
		os.Stdout.WriteString(err.Error())
		os.Exit(1)
	}
}
