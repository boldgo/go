// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build goexperiment.runtimefreegc && !race

package io_test

import (
	"bytes"
	"errors"
	. "io"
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
// freed while still in use would be handed out and clobbered. Under
// GODEBUG=freegccheck, which never reuses freed objects, the collection
// that follows reports it instead.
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

func TestReadAllFreesChunks(t *testing.T) {
	want := strings.Repeat("0123456789abcdef", 1<<16)
	before := explicitFrees()
	got, err := ReadAll(struct{ Reader }{strings.NewReader(want)})
	if err != nil {
		t.Fatal(err)
	}
	if n := explicitFrees() - before; n < 10 {
		t.Errorf("ReadAll of %d bytes freed %d chunks, want at least 10", len(want), n)
	}
	churn()
	if string(got) != want {
		t.Errorf("ReadAll result changed")
	}
}

func TestCopyFreesBuffer(t *testing.T) {
	want := strings.Repeat("0123456789abcdef", 1<<13)
	var dst bytes.Buffer
	before := explicitFrees()
	if _, err := Copy(struct{ Writer }{&dst}, struct{ Reader }{strings.NewReader(want)}); err != nil {
		t.Fatal(err)
	}
	if n := explicitFrees() - before; n < 1 {
		t.Errorf("Copy freed %d buffers, want 1", n)
	}
	churn()
	if dst.String() != want {
		t.Errorf("Copy result changed")
	}

	// A caller's buffer is not freed.
	buf := make([]byte, 1<<15)
	dst.Reset()
	before = explicitFrees()
	if _, err := CopyBuffer(struct{ Writer }{&dst}, struct{ Reader }{strings.NewReader(want)}, buf); err != nil {
		t.Fatal(err)
	}
	if n := explicitFrees() - before; n != 0 {
		t.Errorf("CopyBuffer freed %d buffers, want 0", n)
	}
	for i := range buf {
		buf[i] = 'y'
	}
	churn()
	if dst.String() != want {
		t.Errorf("CopyBuffer result changed")
	}

	// After an error, dst may still be using the buffer.
	before = explicitFrees()
	werr := errors.New("write failed")
	if _, err := Copy(errWriter{werr}, struct{ Reader }{strings.NewReader(want)}); err != werr {
		t.Fatalf("Copy to a failing writer: err = %v, want %v", err, werr)
	}
	if n := explicitFrees() - before; n != 0 {
		t.Errorf("failed Copy freed %d buffers, want 0", n)
	}
}
