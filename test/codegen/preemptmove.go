// asmcheck

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package codegen

// Copies and clears of memory without pointers call the runtime functions
// that check for preemption between chunks of a large block, except in
// nosplit functions and on wasm. Small constant sizes are still inlined.

func copyBytes(dst, src []byte) int {
	// amd64:`CALL runtime\.memmovePreemptible`
	// arm64:`CALL runtime\.memmovePreemptible`
	// riscv64:`CALL runtime\.memmovePreemptible`
	// wasm:`CALL runtime\.memmove\(SB\)`
	return copy(dst, src)
}

func appendBytes(dst, src []byte) []byte {
	// amd64:`CALL runtime\.memmovePreemptible`
	// arm64:`CALL runtime\.memmovePreemptible`
	return append(dst, src...)
}

func cloneBytes(src []byte) []byte {
	// The make and the copy become an allocation and a copy, both here.
	// amd64:`CALL runtime\.memmovePreemptible`
	b := make([]byte, len(src))
	copy(b, src)
	return b
}

func clearBytes(b []byte) {
	// amd64:`CALL runtime\.memclrNoHeapPointersPreemptible`
	// arm64:`CALL runtime\.memclrNoHeapPointersPreemptible`
	// wasm:`CALL runtime\.memclrNoHeapPointers\(SB\)`
	clear(b)
}

func extendBytes(b []byte, n int) []byte {
	// amd64:`CALL runtime\.memclrNoHeapPointersPreemptible`
	return append(b, make([]byte, n)...)
}

//go:nosplit
func copyBytesNosplit(dst, src []byte) int {
	// amd64:`CALL runtime\.memmove\(SB\)`
	// arm64:`CALL runtime\.memmove\(SB\)`
	return copy(dst, src)
}

func copySmall(dst, src *[16]byte) {
	// amd64:-`CALL runtime\.memmove`
	// arm64:-`CALL runtime\.memmove`
	copy(dst[:], src[:])
}

func clearArray(a *[1 << 10]byte) {
	// amd64:-`CALL runtime\.memclr`
	clear(a[:])
}

func clearLargeArray(a *[1 << 20]byte) {
	// amd64:`CALL runtime\.memclrNoHeapPointersPreemptible`
	clear(a[:])
}
