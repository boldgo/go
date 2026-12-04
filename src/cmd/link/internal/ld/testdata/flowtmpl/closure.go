// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A set whose text is not known can call any method of the values it can
// see: the data, what fields and methods give, and FuncMap results.

package main

import (
	"errors"
	"os"
	"text/template"
)

type T struct{ N int }

func (T) Hello() string   { return "hello" }
func (*T) Ptr() string    { return "ptr" }
func (T) Err() error      { return errors.New("err") }
func (T) unexported() int { return 0 }

type U struct{}

func (U) Other() string { return "other" }

type D struct {
	Name string
	T    T
}

func main() {
	t := template.Must(template.New("a").Funcs(template.FuncMap{"u": func() U { return U{} }}).Parse(os.Args[1]))
	if err := t.Execute(os.Stdout, &D{"d", T{1}}); err != nil {
		os.Stdout.WriteString(err.Error())
		os.Exit(1)
	}
}
