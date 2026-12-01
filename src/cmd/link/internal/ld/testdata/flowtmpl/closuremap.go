// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A FuncMap is not one with the other maps of its underlying type, which
// can hold any value reflection makes, nor is the slice of FuncMaps that
// text/template hands its parser one with the other slices of its type.

package main

import (
	"encoding/json"
	"fmt"
	"os"
	"text/template"
)

type U struct{}

func (U) Other() string { return "other" }

type D struct{ Name string }

func main() {
	var v any
	json.Unmarshal([]byte(os.Args[2]), &v)
	fmt.Println(map[string]any{"v": v})
	fmt.Println([]map[string]any{{"v": v}})
	t := template.Must(template.New("a").Funcs(template.FuncMap{"u": func() U { return U{} }}).Parse(os.Args[1]))
	t.Execute(os.Stdout, &D{"d"})
}
