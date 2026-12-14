// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build race && (amd64 || arm64) && !windows && !plan9

#include "textflag.h"

// With the race detector, cgocallNonblocking orders the C call with the
// other cgo calls.
TEXT ·cgocallFast<ABIInternal>(SB),NOSPLIT|NOFRAME,$0
	JMP	·cgocallFastSlow<ABIInternal>(SB)
