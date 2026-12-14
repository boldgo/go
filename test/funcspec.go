// run

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Test calls that the compiler specializes for a known function
// argument.

package main

import (
	"cmp"
	"fmt"
	"runtime"
	"slices"
	"strings"
)

type rec struct {
	name string
	age  int
}

func byAge(a, b rec) int { return cmp.Compare(a.age, b.age) }

func ints() []int {
	s := make([]int, 1000)
	for i := range s {
		s[i] = (i * 7919) % 1009
	}
	return s
}

func recs() []rec {
	s := make([]rec, 300)
	for i := range s {
		s[i] = rec{fmt.Sprint(i), (i * 31) % 97}
	}
	return s
}

func sorts() {
	s := ints()
	slices.SortFunc(s, cmp.Compare[int])
	check(slices.IsSorted(s), "SortFunc cmp.Compare")

	s = ints()
	slices.SortFunc(s, func(a, b int) int { return b - a })
	slices.Reverse(s)
	check(slices.IsSorted(s), "SortFunc literal")

	r := recs()
	slices.SortStableFunc(r, byAge)
	check(slices.IsSortedFunc(r, byAge), "SortStableFunc declared func")

	less := func(a, b rec) int { return strings.Compare(a.name, b.name) }
	r = recs()
	slices.SortFunc(r, less)
	check(slices.IsSortedFunc(r, less), "SortFunc variable")
	i, ok := slices.BinarySearchFunc(r, rec{name: "42"}, less)
	check(ok && r[i].name == "42", "BinarySearchFunc")
}

// walk is recursive, so it is not inlined.
func walk[T any](n int, f func(T, int) T, acc T, extra ...int) (T, int) {
	if n == 0 {
		for _, e := range extra {
			acc = f(acc, e)
		}
		return acc, len(extra)
	}
	acc = f(acc, n)
	r, k := walk(n-1, f, acc, extra...)
	return r, k + 1
}

func add(a, b int) int { return a + b }

func recursive() {
	sum, k := walk(100, add, 0, 1, 2, 3)
	check(sum == 5056 && k == 103, fmt.Sprint("walk add: ", sum, k))
	str, k := walk(3, func(s string, i int) string { return s + fmt.Sprint(i) }, ">", 9)
	check(str == ">3219" && k == 4, fmt.Sprint("walk literal: ", str, k))
	xs := []int{4, 5}
	n, _ := walk(2, add, 1, xs...)
	check(n == 13, fmt.Sprint("walk spread: ", n))
}

var names []string

func cmpCallers(a, b int) int {
	if names == nil {
		pc := make([]uintptr, 32)
		fs := runtime.CallersFrames(pc[:runtime.Callers(1, pc)])
		for {
			f, more := fs.Next()
			names = append(names, f.Function)
			if !more {
				break
			}
		}
	}
	return a - b
}

// Frames show the specialized function, not the copy the compiler made.
func frames() {
	s := ints()
	slices.SortFunc(s, cmpCallers)
	stack := strings.Join(names, "\n")
	check(strings.Contains(stack, "slices."), "no slices frame in\n"+stack)
	check(strings.Contains(stack, "main.frames"), "no main.frames frame in\n"+stack)
	check(!strings.Contains(stack, ".spec"), "specialized copy in\n"+stack)

	defer func() {
		e := recover()
		check(e == "boom", fmt.Sprint("recovered ", e))
		buf := make([]byte, 1<<16)
		tb := string(buf[:runtime.Stack(buf, false)])
		check(strings.Contains(tb, "slices."), "no slices frame in\n"+tb)
		check(!strings.Contains(tb, ".spec"), "specialized copy in\n"+tb)
	}()
	slices.SortFunc(ints(), func(a, b int) int { panic("boom") })
}

var failed bool

func check(ok bool, what string) {
	if !ok {
		fmt.Println("FAIL:", what)
		failed = true
	}
}

func main() {
	sorts()
	recursive()
	frames()
	if failed {
		panic("failed")
	}
}
