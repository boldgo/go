// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Decoding JSON into an any that holds a pointer decodes into what it
// points to, which reflection writes.

package main

import (
	"encoding/json"
	"os"
	"text/template"
)

type S struct{ X any }

func main() {
	var s S
	var data any = &s
	json.Unmarshal([]byte(os.Args[2]), &data)
	template.Must(template.New("a").Parse(os.Args[1])).Execute(os.Stdout, data)
}
