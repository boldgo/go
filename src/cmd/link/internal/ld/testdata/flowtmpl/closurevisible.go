// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// As closurefieldtype, where the StructFields are those VisibleFields and
// a Type's Fields iterator give.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type S struct{ Q *Q }

type T struct{ R *R }

type Q struct{ W any }

type R struct{ W any }

type P struct{}

func (P) Secret() string { return "secret" }

type O struct{}

type D struct{}

func (O) Other() string { return "other" }

//go:noinline
func fill(v reflect.Value, x any) { v.Elem().Field(0).Set(reflect.ValueOf(x)) }

//go:noinline
func typ(x any) reflect.Type { return reflect.TypeOf(x) }

func main() {
	var s S
	var t T
	for _, sf := range reflect.VisibleFields(reflect.TypeOf(s)) {
		qv := reflect.New(sf.Type.Elem())
		fill(qv, P{})
		reflect.ValueOf(&s).Elem().Field(0).Set(qv)
	}
	for sf := range typ(t).Fields() {
		rv := reflect.New(sf.Type.Elem())
		fill(rv, O{})
		reflect.ValueOf(&t).Elem().Field(0).Set(rv)
	}
	fm := template.FuncMap{"q": func() any { return s.Q.W }, "r": func() any { return t.R.W }}
	template.Must(template.New("a").Funcs(fm).Parse(os.Args[1])).Execute(os.Stdout, D{})
}
