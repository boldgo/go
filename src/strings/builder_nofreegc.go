// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !goexperiment.runtimefreegc || race

package strings

type sharedFlag struct{}

func (b *Builder) stringBuf() []byte { return b.buf }

func (b *Builder) appendString(s string) { b.buf = append(b.buf, s...) }

func (b *Builder) appendBytes(p []byte) { b.buf = append(b.buf, p...) }

func (b *Builder) appendByte(c byte) { b.buf = append(b.buf, c) }

func (b *Builder) release(old []byte) {}

func (b *Builder) free(old []byte) {}
