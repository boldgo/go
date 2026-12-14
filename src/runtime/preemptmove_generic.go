// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !amd64 && !arm64

package runtime

import "unsafe"

// memmovePreemptible is memmove for the compiler's copies of memory
// without pointers outside the runtime: a move of more than noscanChunk
// bytes goes to memmoveChunked, which checks for preemption between
// chunks, so that copying a large buffer does not hold off a stop of the
// world. Smaller moves go straight to memmove.
func memmovePreemptible(to, from unsafe.Pointer, n uintptr) {
	if n > noscanChunk {
		memmoveChunked(to, from, n)
		return
	}
	memmove(to, from, n)
}

// memclrNoHeapPointersPreemptible is memclrNoHeapPointers as
// memmovePreemptible is memmove.
func memclrNoHeapPointersPreemptible(ptr unsafe.Pointer, n uintptr) {
	if n > noscanChunk {
		memclrNoHeapPointersChunked(n, ptr)
		return
	}
	memclrNoHeapPointers(ptr, n)
}
