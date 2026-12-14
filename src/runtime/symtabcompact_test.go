// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime_test

import (
	"runtime"
	"testing"
	"unsafe"
)

// Decoded records start with slots read atomically, which arm64 faults on
// unless they are aligned, whatever the sizes of the blocks before them.
func TestCompactAllocAligned(t *testing.T) {
	const align = unsafe.Sizeof(uintptr(0))
	for size := uintptr(1); size <= 3*align+1; size++ {
		for range 3 {
			p := runtime.CompactAlloc(size)
			if p == 0 {
				t.Fatalf("no memory for %d bytes", size)
			}
			if p%align != 0 {
				t.Fatalf("block of %d bytes at %#x is not %d-byte aligned", size, p, align)
			}
		}
	}
}

func TestIsAbortPC(t *testing.T) {
	if !runtime.IsAbortPC(runtime.AbortPC) {
		t.Errorf("abort's entry %#x is not abort", runtime.AbortPC)
	}
	pc, _, _, _ := runtime.Caller(0)
	if runtime.IsAbortPC(pc) {
		t.Errorf("TestIsAbortPC's pc %#x is abort", pc)
	}
	if runtime.IsAbortPC(0) {
		t.Error("pc 0 is abort")
	}
}
