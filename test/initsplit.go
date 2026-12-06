// run -gcflags=-d=initsplit=1

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// With each package variable's initializer in a function of its own, the
// initializers still run in order and copy one another's values.

package main

import (
	"fmt"
	"runtime"
	"strings"
)

type T struct{ x, y int }

var arr = [3]int{1, 2, 3}
var arr2 = arr

var pt = &T{1, 2}
var pt2 = pt

var sl = []int{4, 5}
var sl2 = sl

var st = T{3, 4}
var st2 = st

var order []string

func note(s string) int {
	order = append(order, s)
	return len(order)
}

var _ = func() int {
	a = false
	return note("mutate")
}()

var a = true
var b = a

var m = map[string]int{"a": 1, "b": 2}

var c1, c2 = two()

func two() (int, int) { return note("two"), 2 }

var f = func() int { return 7 }
var v = func() int { return note("closure") }()

var d = note("d")

var caller = func() string {
	pc, _, _, _ := runtime.Caller(0)
	return runtime.FuncForPC(pc).Name()
}()

func main() {
	if b {
		panic("b: copied a before an earlier initializer changed it")
	}
	if arr2 != [3]int{1, 2, 3} || pt2 != pt || *pt2 != (T{1, 2}) || &sl2[0] != &sl[0] || st2 != (T{3, 4}) {
		panic(fmt.Sprint("copies: ", arr2, pt2, sl2, st2))
	}
	if len(m) != 2 || m["b"] != 2 || c1 != 2 || c2 != 2 || f() != 7 || v != 3 || d != 4 {
		panic(fmt.Sprint("values: ", m, c1, c2, f(), v, d))
	}
	if got := strings.Join(order, " "); got != "mutate two closure d" {
		panic("order: " + got)
	}
	if !strings.HasPrefix(caller, "main.init.") {
		panic("caller: " + caller)
	}
}
