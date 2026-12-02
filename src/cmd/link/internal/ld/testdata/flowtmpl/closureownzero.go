// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A pointer reflection sets to a new value of its own type points to a
// value whose methods a template can call, and so does a clone of what
// holds it.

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

type D struct {
	P *T
	Q *[]U
}

func alloc(v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() {
			v.Set(reflect.New(v.Type().Elem()))
		}
	case reflect.Struct:
		for i := range v.NumField() {
			alloc(v.Field(i))
		}
	}
}

func clone(v reflect.Value) reflect.Value {
	c := reflect.New(v.Type()).Elem()
	c.Set(v)
	return c
}

func main() {
	var d D
	alloc(reflect.ValueOf(&d).Elem())
	*d.Q = append(*d.Q, U{})
	t := template.Must(template.New("a").Parse(os.Args[1]))
	if err := t.Execute(os.Stdout, clone(reflect.ValueOf(d)).Interface()); err != nil {
		os.Stdout.WriteString(err.Error())
		os.Exit(1)
	}
}
