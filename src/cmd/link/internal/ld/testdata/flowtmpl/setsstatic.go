// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Texts in a slice of structs that static initialization lays out as
// data, parsed once and run in a loop.

package main

import (
	"os"
	"sync"
	"text/template"
)

type rule struct {
	label string
	body  string
	tmpl  *template.Template
}

var rules = []rule{
	{label: "a", body: `{{.Run}}`},
	{label: "b", body: `{{if .OK}}{{.Other "x"}}{{end}}`},
}

type T struct{ ok bool }

func (*T) Run() string           { return "run" }
func (t *T) OK() bool            { return t.ok }
func (*T) Other(s string) string { return s }
func (*T) Unused() string        { return "unused" }

var once sync.Once

func initRules() {
	once.Do(func() {
		for i, r := range rules {
			r.tmpl = template.Must(template.New("r").Parse(r.body))
			rules[i] = r
		}
	})
}

func main() {
	initRules()
	for _, r := range rules {
		r.tmpl.Execute(os.Stdout, &T{ok: len(os.Args) > 1})
	}
}
