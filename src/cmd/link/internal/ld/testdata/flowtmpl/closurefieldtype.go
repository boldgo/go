// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Reflection makes a value of the type of a field it gets from a Type's
// StructField, writes into it, and stores it in the value the template
// gets.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type S struct{ Q *Q }

type Q struct{ W any }

type P struct{}

type D struct{}

func (P) Secret() string { return "secret" }

//go:noinline
func fill(qv reflect.Value) { qv.Elem().Field(0).Set(reflect.ValueOf(P{})) }

func main() {
	var s S
	qv := reflect.New(reflect.TypeOf(s).Field(0).Type.Elem())
	fill(qv)
	reflect.ValueOf(&s).Elem().Field(0).Set(qv)
	query := func() ([]*S, error) { return []*S{&s}, nil }
	fm := template.FuncMap{"query": query, "value": func(s *S) any { return s.Q.W }}
	template.Must(template.New("a").Funcs(fm).Parse(os.Args[1])).Execute(os.Stdout, D{})
}
