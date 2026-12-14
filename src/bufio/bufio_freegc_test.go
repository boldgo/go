// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build goexperiment.runtimefreegc && !race

package bufio_test

import (
	. "bufio"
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

// churn allocates and overwrites objects of many sizes, so that a buffer
// freed while still in use would be handed out and clobbered.
func churn() {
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
}

func TestReadBytesFreesFragments(t *testing.T) {
	line := strings.Repeat("0123456789abcdef", 1<<12) + "\n"
	input := line + line
	for _, readString := range []bool{false, true} {
		r := NewReaderSize(strings.NewReader(input), 4096)
		before := explicitFrees()
		var got []string
		for range 2 {
			var s string
			var err error
			if readString {
				s, err = r.ReadString('\n')
			} else {
				var b []byte
				b, err = r.ReadBytes('\n')
				s = string(b)
			}
			if err != nil {
				t.Fatal(err)
			}
			got = append(got, s)
		}
		if n, want := explicitFrees()-before, uint64(2*(len(line)/4096-1)); n < want {
			t.Errorf("readString=%v: reading two %d-byte lines freed %d fragments, want at least %d", readString, len(line), n, want)
		}
		churn()
		for _, s := range got {
			if s != line {
				t.Errorf("readString=%v: line changed", readString)
			}
		}
	}
}
