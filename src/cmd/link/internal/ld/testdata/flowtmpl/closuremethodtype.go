// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// As closurefieldtype, where the type is that of a param of a method
// reflection gets from a Type's Method.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type S struct{}

func (S) Take(*Q) {}

type Q struct{ W any }

type P struct{}

type D struct{}

func (P) Secret() string { return "secret" }

//go:noinline
func fill(qv reflect.Value) { qv.Elem().Field(0).Set(reflect.ValueOf(P{})) }

func main() {
	qv := reflect.New(reflect.TypeOf(S{}).Method(0).Type.In(1).Elem())
	fill(qv)
	q := qv.Interface().(*Q)
	query := func() ([]*Q, error) { return []*Q{q}, nil }
	fm := template.FuncMap{"query": query, "value": func(q *Q) any { return q.W }}
	template.Must(template.New("a").Funcs(fm).Parse(os.Args[1])).Execute(os.Stdout, D{})
}
