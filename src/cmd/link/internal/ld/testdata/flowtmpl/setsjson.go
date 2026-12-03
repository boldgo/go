// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Data decoded from JSON into an any, for a text that is not known, while
// other decoding writes a struct: the text sees only JSON values, and no
// json.Number, which only the Decoder that UseNumber set gives.

package main

import (
	"encoding/json"
	"os"
	"text/template"
)

type T struct{ A any }

func (T) Hidden() string { return "h" }

func main() {
	var data any
	if err := json.Unmarshal([]byte(os.Args[2]), &data); err != nil {
		panic(err)
	}
	var t T
	d := json.NewDecoder(os.Stdin)
	d.UseNumber()
	d.Decode(&t)
	template.Must(template.New("a").Parse(os.Args[1])).Execute(os.Stdout, data)
	println(t.Hidden())
}
