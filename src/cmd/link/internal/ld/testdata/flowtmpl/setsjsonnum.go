// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Data a Decoder that UseNumber set decodes, for a text that is not known:
// it can hold a json.Number, whose MarshalJSONTo gives the errors of a
// jsontext.Encoder, and through them those of any writer.

package main

import (
	"encoding/json"
	"os"
	"text/template"
)

func main() {
	var data any
	d := json.NewDecoder(os.Stdin)
	d.UseNumber()
	if err := d.Decode(&data); err != nil {
		panic(err)
	}
	template.Must(template.New("a").Parse(os.Args[1])).Execute(os.Stdout, data)
}
