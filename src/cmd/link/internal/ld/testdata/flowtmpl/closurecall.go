// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// What reflection's Call gives is what the funcs it calls return. A func
// of any to any would give what R holds: the text, not known, can call
// every func reflection is given.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (*T) Hello() string { return "hello" }

type U struct{}

func (U) Other() string { return "other" }

func mk() *T { return new(T) }

func id(u U) U { return u }

func main() {
	t := reflect.ValueOf(mk).Call(nil)[0]
	u := reflect.ValueOf(id).Call([]reflect.Value{reflect.ValueOf(U{})})[0]
	data := map[string]any{"T": t.Interface(), "U": u.Interface()}
	tmpl := template.Must(template.New("a").Parse(os.Args[1]))
	if err := tmpl.Execute(os.Stdout, data); err != nil {
		os.Stdout.WriteString(err.Error())
		os.Exit(1)
	}
}
