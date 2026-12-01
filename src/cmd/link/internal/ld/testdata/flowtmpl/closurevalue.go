// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Reflection writes values of types the program puts nowhere else into
// the data, by each of reflect's API that writes, and errors.As by
// reflectlite's: a text that is not known can call their methods.

package main

import (
	"errors"
	"os"
	"reflect"
	"text/template"
)

type A int

func (A) Hello() string { return "a" }

type B int

func (B) Hello() string { return "b" }

type C int

func (C) Hello() string { return "c" }

type D int

func (D) Hello() string { return "d" }

type E int

func (E) Hello() string { return "e" }

type F int

func (F) Hello() string { return "f" }

type G struct{}

func (G) Error() string { return "g" }
func (G) Hello() string { return "g" }

type T struct {
	F1 any
	M  map[string]any
	S  []any
	P  *any
	C  any
	I  any
	H  interface{ Hello() string }
}

type maker struct{}

func (maker) Make() any { return F(6) }

func main() {
	t := &T{M: map[string]any{}}
	v := reflect.ValueOf(t).Elem()
	v.Field(0).Set(reflect.ValueOf(A(1)))
	v.FieldByName("M").SetMapIndex(reflect.ValueOf("k"), reflect.ValueOf(B(2)))
	v.FieldByName("S").Set(reflect.Append(v.FieldByName("S"), reflect.ValueOf(C(3))))
	p := reflect.New(reflect.TypeOf((*any)(nil)).Elem())
	p.Elem().Set(reflect.ValueOf(D(4)))
	v.FieldByName("P").Set(p)
	r := reflect.ValueOf(func() any { return E(5) }).Call(nil)
	v.FieldByName("C").Set(r[0])
	m := reflect.ValueOf(maker{}).MethodByName("Make").Call(nil)
	v.FieldByName("I").Set(m[0])
	var err error = G{}
	errors.As(err, &t.H)
	tm := template.Must(template.New("").Parse(os.Args[1]))
	tm.Execute(os.Stdout, t)
}
