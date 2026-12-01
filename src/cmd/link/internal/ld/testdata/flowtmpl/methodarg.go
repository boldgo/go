// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The text calls Method of the reflect.Value in the data with an argument.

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
	t := template.Must(template.New("a").Parse(`{{.Method}} {{.V.Method 0}}`))
	t.Execute(os.Stdout, D{"x", reflect.ValueOf(T(1))})
}
