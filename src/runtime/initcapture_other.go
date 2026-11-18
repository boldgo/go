// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !linux

package runtime

import "unsafe"

func captureWrite(b []byte) {
	throw("initcapture: not supported on " + GOOS)
}

func captureProtect(close bool) {}

func captureMemBegin()                                        {}
func captureMemFn()                                           {}
func captureMemFnDone()                                       {}
func captureMemDump()                                         {}
func captureAlloc(x unsafe.Pointer, size uintptr, typ *_type) {}

func captureFreezeBegin()                                        {}
func captureFreezeFn()                                           {}
func captureFreezeOpen()                                         {}
func captureFrozenAlloc(size uintptr, typ *_type) unsafe.Pointer { return nil }
func captureFreezeReport(b []byte, num func(uint64)) []byte      { return b }
