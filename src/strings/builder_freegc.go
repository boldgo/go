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
type sharedFlag = bool

func (b *Builder) share() {
	if !b.shared {
		b.shared = true
	}
}

// The append methods write after making room with reserve rather than
// with append, so that growing, which calls the runtime, happens on one
// path; a second path would make the compiler save the caller's
// registers on every write.

func (b *Builder) appendString(s string) {
	b.reserve(len(s))
	n := len(b.buf)
	b.buf = b.buf[:n+len(s)]
	copy(b.buf[n:], s)
}

func (b *Builder) appendBytes(p []byte) {
	b.reserve(len(p))
	n := len(b.buf)
	b.buf = b.buf[:n+len(p)]
	copy(b.buf[n:], p)
}

func (b *Builder) appendByte(c byte) {
	b.reserve(1)
	n := len(b.buf)
	b.buf = b.buf[:n+1]
	b.buf[n] = c
}

// reserve makes room for n more bytes, moving b to a larger buffer the
// way append would.
func (b *Builder) reserve(n int) {
	if n > cap(b.buf)-len(b.buf) {
		// A Builder must not be copied, so only a string from String
		// may use the old buffer.
		b.buf = bytealg.Grow(b.buf, n, !b.shared)
		b.shared = false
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
