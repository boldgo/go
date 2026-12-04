// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The data holds a reflect.Value, but the text reads only A, and calls
// Method of what A holds: it cannot call Method of reflect.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T int

func (T) M() string { return "m" }

type U struct{}

func (U) Method(n int) string { return "method" }

type D struct {
	A U
	V reflect.Value
}

func main() {
	t := template.Must(template.New("a").Parse(`{{.A.Method 0}}`))
	t.Execute(os.Stdout, D{U{}, reflect.ValueOf(T(1))})
}
