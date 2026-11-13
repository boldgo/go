// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !goexperiment.runtimefreegc || race

package strings

type sharedFlag struct{}

func (b *Builder) share() {}

func (b *Builder) reserve(n int) {}

func (b *Builder) release(old []byte) {}

func (b *Builder) free(old []byte) {}
