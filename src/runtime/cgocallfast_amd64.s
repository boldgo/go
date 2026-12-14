// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !windows && !plan9

#include "go_asm.h"
#include "textflag.h"

// The frame cgocallFastSlow passes to cgoFastUnpack: the C function,
// its integer and floating-point arguments, and its results.
#define FAST_FN 0
#define FAST_INT 8
#define FAST_FLOAT 56
#define FAST_R0 120
#define FAST_R1 128
#define FAST_FR 136

// The frame starts after the spill space of cgocallNonblocking's two
// arguments.
TEXT ·cgocallFastSlow<ABIInternal>(SB),NOSPLIT,$160-0
	MOVQ	AX, (16+FAST_FN)(SP)
	MOVQ	BX, (16+FAST_INT+0)(SP)
	MOVQ	CX, (16+FAST_INT+8)(SP)
	MOVQ	DI, (16+FAST_INT+16)(SP)
	MOVQ	SI, (16+FAST_INT+24)(SP)
	MOVQ	R8, (16+FAST_INT+32)(SP)
	MOVQ	R9, (16+FAST_INT+40)(SP)
	MOVSD	X0, (16+FAST_FLOAT+0)(SP)
	MOVSD	X1, (16+FAST_FLOAT+8)(SP)
	MOVSD	X2, (16+FAST_FLOAT+16)(SP)
	MOVSD	X3, (16+FAST_FLOAT+24)(SP)
	MOVSD	X4, (16+FAST_FLOAT+32)(SP)
	MOVSD	X5, (16+FAST_FLOAT+40)(SP)
	MOVSD	X6, (16+FAST_FLOAT+48)(SP)
	MOVSD	X7, (16+FAST_FLOAT+56)(SP)
	MOVQ	$cgoFastUnpack<>(SB), AX
	LEAQ	16(SP), BX
	CALL	·cgocallNonblocking<ABIInternal>(SB)
	MOVQ	(16+FAST_R0)(SP), AX
	MOVQ	(16+FAST_R1)(SP), BX
	MOVSD	(16+FAST_FR)(SP), X0
	RET

// cgoFastUnpack is called with the C ABI on the system stack, with the
// frame in DI.
TEXT cgoFastUnpack<>(SB),NOSPLIT|NOFRAME,$0
	PUSHQ	BX
	MOVQ	DI, BX
	MOVQ	(FAST_INT+0)(BX), DI
	MOVQ	(FAST_INT+8)(BX), SI
	MOVQ	(FAST_INT+16)(BX), DX
	MOVQ	(FAST_INT+24)(BX), CX
	MOVQ	(FAST_INT+32)(BX), R8
	MOVQ	(FAST_INT+40)(BX), R9
	MOVSD	(FAST_FLOAT+0)(BX), X0
	MOVSD	(FAST_FLOAT+8)(BX), X1
	MOVSD	(FAST_FLOAT+16)(BX), X2
	MOVSD	(FAST_FLOAT+24)(BX), X3
	MOVSD	(FAST_FLOAT+32)(BX), X4
	MOVSD	(FAST_FLOAT+40)(BX), X5
	MOVSD	(FAST_FLOAT+48)(BX), X6
	MOVSD	(FAST_FLOAT+56)(BX), X7
	MOVQ	FAST_FN(BX), R11
	CALL	R11
	MOVQ	AX, FAST_R0(BX)
	MOVQ	DX, FAST_R1(BX)
	MOVSD	X0, FAST_FR(BX)
	POPQ	BX
	RET
