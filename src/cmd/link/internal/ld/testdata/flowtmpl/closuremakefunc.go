// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Reflection makes a value from the param type of a func MakeFunc made,
// whose Type describes any type, writes into its field, and the template
// gets the value.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type S struct{ V any }

type P struct{}

type D struct{}

func (P) Secret() string { return "secret" }

func main() {
	ft := reflect.TypeOf(func(*S) {})
	f := reflect.MakeFunc(ft, func([]reflect.Value) []reflect.Value { return nil })
	pv := reflect.New(f.Type().In(0).Elem())
	pv.Elem().Field(0).Set(reflect.ValueOf(P{}))
	s := pv.Interface().(*S)
	query := func() ([]*S, error) { return []*S{s}, nil }
	fm := template.FuncMap{"query": query, "value": func(s *S) any { return s.V }}
	template.Must(template.New("a").Funcs(fm).Parse(os.Args[1])).Execute(os.Stdout, D{})
}
