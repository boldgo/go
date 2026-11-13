// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import (
	"internal/runtime/atomic"
	"unsafe"
)

// ceilingPlainSwap replaces the goroutine status CAS on the syscall fast
// path with a plain load and store. UNSAFE: it races with the GC and
// sysmon. It exists only to measure the upper bound of removing the atomic
// read-modify-write from entersyscall/exitsyscall. Never merge this branch.
//
//go:nosplit
func ceilingPlainSwap(p *atomic.Uint32, old, new uint32) bool {
	v := (*uint32)(unsafe.Pointer(p))
	if *v != old {
		return false
	}
	*v = new
	return true
}

// ceilingNoRetake stands in for setBlockOnExitSyscall in sysmon's retake:
// that call CASes the scan bit onto a syscalling goroutine, which races
// with ceilingPlainSwap. Sysmon never takes a P out of a syscall here.
func ceilingNoRetake(pp *p) (syscallingThread, bool) {
	return syscallingThread{}, false
}
