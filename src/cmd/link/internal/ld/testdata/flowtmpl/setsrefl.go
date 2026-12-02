// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A text that comes back out of a reflect.Value.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (T) Run() string   { return "run" }
func (T) Other() string { return "other" }

const text = `{{.Run}}`

func main() {
	v := reflect.ValueOf(text)
	t := template.Must(template.New("a").Parse(v.Interface().(string)))
	t.Execute(os.Stdout, T{})
}
