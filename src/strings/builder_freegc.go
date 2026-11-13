// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build goexperiment.runtimefreegc && !race

package strings

import (
	"internal/bytealg"
	"unsafe"
)

// sharedFlag is set while a string returned by String may use the
// Builder's buffer, which must then be left to the garbage collector.
// The race detector would report concurrent calls to String, which
// write the flag, so it is not tracked in race builds.
type sharedFlag bool

func (b *Builder) share() {
	if !b.shared {
		b.shared = true
	}
}

// reserve makes room for n more bytes, moving b to a larger buffer the
// way append would, so that the write that follows does not move it.
func (b *Builder) reserve(n int) {
	if n > cap(b.buf)-len(b.buf) {
		old := b.buf
		b.buf = append(b.buf, make([]byte, n)...)[:len(old)]
		b.free(old)
	}
}

// release frees old, the buffer b had before a write, if the write moved
// b to a new buffer.
func (b *Builder) release(old []byte) {
	if unsafe.SliceData(old) != unsafe.SliceData(b.buf) {
		b.free(old)
	}
}

// free frees old, a buffer b has just moved off, unless a string uses
// it. A Builder must not be copied, so no other Builder uses it.
func (b *Builder) free(old []byte) {
	if !b.shared {
		bytealg.Free(old)
	}
	b.shared = false
}
