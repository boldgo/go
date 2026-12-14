// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build amd64 || arm64

package runtime

import "unsafe"

// memmovePreemptible is memmove for the compiler's copies of memory
// without pointers outside the runtime: a move of more than noscanChunk
// bytes goes to memmoveChunked, which checks for preemption between
// chunks, so that copying a large buffer does not hold off a stop of the
// world. Smaller moves go straight to memmove.
//
//go:noescape
func memmovePreemptible(to, from unsafe.Pointer, n uintptr)

// memclrNoHeapPointersPreemptible is memclrNoHeapPointers as
// memmovePreemptible is memmove.
//
//go:noescape
func memclrNoHeapPointersPreemptible(ptr unsafe.Pointer, n uintptr)
