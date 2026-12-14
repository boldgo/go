// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build goexperiment.runtimefreegc && !race

package json

import (
	"io"
	"runtime"
	"runtime/metrics"
	"strings"
	"testing"
)

func explicitFrees() uint64 {
	runtime.GC() // flush per-P counts
	s := []metrics.Sample{{Name: "/gc/heap/explicit-frees:objects"}}
	metrics.Read(s)
	return s[0].Value.Uint64()
}

var churnSink []byte

func TestDecoderFreesOldBuffers(t *testing.T) {
	long := strings.Repeat("0123456789abcdef", 1<<12)
	input := `{"a":"` + long + `"} {"b":"` + long + `x"}`
	dec := NewDecoder(struct{ io.Reader }{strings.NewReader(input)})
	before := explicitFrees()
	var v1, v2 map[string]string
	if err := dec.Decode(&v1); err != nil {
		t.Fatal(err)
	}
	if err := dec.Decode(&v2); err != nil {
		t.Fatal(err)
	}
	if n := explicitFrees() - before; n < 5 {
		t.Errorf("decoding a %d-byte value freed %d old buffers, want at least 5", len(long), n)
	}
	for size := 16; size <= 1<<17; size *= 2 {
		for range 8 {
			p := make([]byte, size)
			for i := range p {
				p[i] = 'x'
			}
			churnSink = p
		}
	}
	runtime.GC()
	if v1["a"] != long || v2["b"] != long+"x" {
		t.Errorf("decoded values changed")
	}
}
