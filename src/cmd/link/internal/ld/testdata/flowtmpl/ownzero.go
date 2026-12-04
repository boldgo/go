// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Setting a Value to a new value of its own type, or a clone of a Value to
// what it clones, writes nothing a label says, even where what the Value
// refers to is not known.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (T) Hello() string { return "hello" }

type H struct{ X any }

func alloc(v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() && v.CanSet() {
			v.Set(reflect.New(v.Type().Elem()))
		}
	case reflect.Interface:
		alloc(v.Elem())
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
	f := reflect.MakeFunc(reflect.TypeOf(func() {}), func([]reflect.Value) []reflect.Value { return nil })
	h := H{X: f.Interface()}
	alloc(reflect.ValueOf(&h).Elem())
	clone(reflect.ValueOf(h.X))
	t := template.Must(template.New("a").Parse("{{.T.Hello}}"))
	t.Execute(os.Stdout, map[string]any{"T": T{}})
}
