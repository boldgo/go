// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build (amd64 || arm64) && !windows && !plan9

package runtime

import _ "unsafe" // for go:linkname

// cgocallFast calls a C function declared with #cgo nonblocking as
// cgocallNonblocking does, but with the function's own arguments and
// results in registers: there is no argument frame, and the C function
// cgo calls is a plain wrapper with the same signature.
//
// For a nonblocking function whose parameters and result are integers,
// pointers or floating-point values, cgo declares a Go function with
// the function's address as first parameter followed by the C
// parameters in order, and links it to cgocallFast. Both the Go
// register ABI and the C ABI assign integer and floating-point
// arguments to their own registers in order, so the floating-point
// arguments and results are already where C wants them, and the
// integer ones only move between registers. cgo passes integers
// narrower than a register as uintptr, extended as C expects.
//
// cgocallFast switches to the system stack and keeps the accounting of
// cgocallNonblocking. With the race detector, and for a goroutine
// running secret code, it goes through cgocallNonblocking instead.
//
// cgocallFast is an internal detail of cgo.
//
//go:linkname cgocallFast
func cgocallFast()

// cgocallFastSlow is cgocallFast through cgocallNonblocking. It stores
// the argument registers in its frame and calls cgoFastUnpack, which
// loads them for the C function and stores its results.
func cgocallFastSlow()
