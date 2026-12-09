// Copyright 2018 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

#include "textflag.h"

TEXT runtime·wasmDiv(SB), NOSPLIT, $0-0
	Get R0
	I64Const $-0x8000000000000000
	I64Eq
	If
		Get R1
		I64Const $-1
		I64Eq
		If
			I64Const $-0x8000000000000000
			Return
		End
	End
	Get R0
	Get R1
	I64DivS
	Return

TEXT runtime·exitThread(SB), NOSPLIT, $0-0
	UNDEF

TEXT runtime·osyield(SB), NOSPLIT, $0-0
	UNDEF

TEXT runtime·currentMemory(SB), NOSPLIT, $0
	Get SP
	CurrentMemory
	I32Store ret+0(FP)
	RET

TEXT runtime·growMemory(SB), NOSPLIT, $0
	Get SP
	I32Load pages+0(FP)
	GrowMemory
	I32Store ret+8(FP)
	RET

// The panic{Index,Slice} functions take x and y as Wasm parameters, then
// the return address of the call to them. Each stores x and y as the
// arguments of its goPanic function and calls it with the return address,
// as if the code had (see BoundsPanics in cmd/internal/obj/wasm).
#define PANIC_BOUNDS(name, fn) \
TEXT name(SB), NOSPLIT, $0-16; \
	Get SP; \
	Get R0; \
	I64Store $0; \
	Get SP; \
	Get R1; \
	I64Store $8; \
	Get R2; \
	Call fn(SB); \
	Return

PANIC_BOUNDS(·panicIndex, ·goPanicIndex)
PANIC_BOUNDS(·panicIndexU, ·goPanicIndexU)
PANIC_BOUNDS(·panicSliceAlen, ·goPanicSliceAlen)
PANIC_BOUNDS(·panicSliceAlenU, ·goPanicSliceAlenU)
PANIC_BOUNDS(·panicSliceAcap, ·goPanicSliceAcap)
PANIC_BOUNDS(·panicSliceAcapU, ·goPanicSliceAcapU)
PANIC_BOUNDS(·panicSliceB, ·goPanicSliceB)
PANIC_BOUNDS(·panicSliceBU, ·goPanicSliceBU)
PANIC_BOUNDS(·panicSlice3Alen, ·goPanicSlice3Alen)
PANIC_BOUNDS(·panicSlice3AlenU, ·goPanicSlice3AlenU)
PANIC_BOUNDS(·panicSlice3Acap, ·goPanicSlice3Acap)
PANIC_BOUNDS(·panicSlice3AcapU, ·goPanicSlice3AcapU)
PANIC_BOUNDS(·panicSlice3B, ·goPanicSlice3B)
PANIC_BOUNDS(·panicSlice3BU, ·goPanicSlice3BU)
PANIC_BOUNDS(·panicSlice3C, ·goPanicSlice3C)
PANIC_BOUNDS(·panicSlice3CU, ·goPanicSlice3CU)
PANIC_BOUNDS(·panicSliceConvert, ·goPanicSliceConvert)
