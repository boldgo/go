// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The closures made for a method value and a go statement in generic code
// capture the method's dictionary in a temporary.

package main

import (
	"os"
	"text/template"
)

type T struct{ N int }

func (T) Hello() string { return "hello" }

type W struct{ N int }

func (W) Hello() string { return "hello" }

type box[V any] struct {
	t *template.Template
	v V
}

//go:noinline
func (b *box[V]) run() {
	b.t.Execute(os.Stdout, b.v)
}

//go:noinline
func (b *box[V]) runDone(done chan bool) {
	b.t.Execute(os.Stdout, b.v)
	done <- true
}

func call(f func()) { f() }

func start[V any](b *box[V]) {
	call(b.run)
	done := make(chan bool)
	go b.runDone(done)
	<-done
}

func main() {
	t := template.Must(template.New("a").Parse(os.Args[1]))
	start(&box[T]{t, T{1}})
	start(&box[W]{t, W{2}})
}
