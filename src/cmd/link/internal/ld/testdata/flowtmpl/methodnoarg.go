// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The data holds a reflect.Value, whose Method takes an argument, and the
// text looks up Method only without one: it gets the field.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T int

func (T) M() string { return "m" }

type D struct {
	Method string
	V      reflect.Value
}

func main() {
	t := template.Must(template.New("a").Parse(`{{.Method}} {{.V.Kind}}`))
	t.Execute(os.Stdout, D{"x", reflect.ValueOf(T(1))})
}
