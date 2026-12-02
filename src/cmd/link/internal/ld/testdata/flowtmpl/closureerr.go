// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A non-nil error that a func or method gives with its value stops the
// execution: the template never gets it, so what the error holds is not
// among the values the template can see.

package main

import (
	"os"
	"reflect"
	"text/template"
)

type T struct{}

func (T) Hello() string { return "hello" }

func (T) Get(ok bool) (U, error) {
	if !ok {
		return U{}, badErr{reflect.ValueOf(T{})}
	}
	return U{}, nil
}

type U struct{}

func (U) Other() string { return "other" }

type badErr struct{ V reflect.Value }

func (badErr) Error() string { return "bad" }

func main() {
	fm := template.FuncMap{"mk": func(ok bool) (T, error) {
		if !ok {
			return T{}, badErr{reflect.ValueOf(U{})}
		}
		return T{}, nil
	}}
	t := template.Must(template.New("a").Funcs(fm).Parse(os.Args[1]))
	if err := t.Execute(os.Stdout, T{}); err != nil {
		os.Stdout.WriteString(err.Error())
		os.Exit(1)
	}
}
