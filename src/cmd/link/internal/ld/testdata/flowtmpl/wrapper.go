// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A struct that wraps a Value is tracked as the Value: setting a new value
// through one wrapper writes nothing another refers to, though another
// wrapper of its type refers to what is not known.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (T) Hello() string { return "hello" }

type H struct{ X any }

type wrapped struct {
	reflect.Value
	addr bool
}

func fresh(t reflect.Type) wrapped {
	return wrapped{reflect.New(t).Elem(), true}
}

func each(m wrapped, f func(wrapped)) {
	v := fresh(m.Type().Elem())
	for it := m.MapRange(); it.Next(); {
		v.Set(it.Value())
		f(v)
	}
}

func main() {
	f := reflect.MakeFunc(reflect.TypeOf(func() {}), func([]reflect.Value) []reflect.Value { return nil })
	h := H{X: f.Interface()}
	var seen []wrapped
	keep := func(v wrapped) { seen = append(seen, v) }
	keep(wrapped{reflect.ValueOf(h.X), false})
	each(wrapped{reflect.ValueOf(map[string]int{"a": 1}), false}, keep)
	t := template.Must(template.New("a").Parse("{{.T.Hello}}"))
	t.Execute(os.Stdout, map[string]any{"T": T{}})
}
