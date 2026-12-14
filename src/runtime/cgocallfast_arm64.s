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
#define FAST_FLOAT 72
#define FAST_R0 136
#define FAST_R1 144
#define FAST_FR 152

// The frame starts after the spill space of cgocallNonblocking's two
// arguments, at 8(RSP).
TEXT ·cgocallFastSlow<ABIInternal>(SB),NOSPLIT,$184-0
	MOVD	R0, (24+FAST_FN)(RSP)
	MOVD	R1, (24+FAST_INT+0)(RSP)
	MOVD	R2, (24+FAST_INT+8)(RSP)
	MOVD	R3, (24+FAST_INT+16)(RSP)
	MOVD	R4, (24+FAST_INT+24)(RSP)
	MOVD	R5, (24+FAST_INT+32)(RSP)
	MOVD	R6, (24+FAST_INT+40)(RSP)
	MOVD	R7, (24+FAST_INT+48)(RSP)
	MOVD	R8, (24+FAST_INT+56)(RSP)
	FMOVD	F0, (24+FAST_FLOAT+0)(RSP)
	FMOVD	F1, (24+FAST_FLOAT+8)(RSP)
	FMOVD	F2, (24+FAST_FLOAT+16)(RSP)
	FMOVD	F3, (24+FAST_FLOAT+24)(RSP)
	FMOVD	F4, (24+FAST_FLOAT+32)(RSP)
	FMOVD	F5, (24+FAST_FLOAT+40)(RSP)
	FMOVD	F6, (24+FAST_FLOAT+48)(RSP)
	FMOVD	F7, (24+FAST_FLOAT+56)(RSP)
	MOVD	$cgoFastUnpack<>(SB), R0
	ADD	$24, RSP, R1
	CALL	·cgocallNonblocking<ABIInternal>(SB)
	MOVD	(24+FAST_R0)(RSP), R0
	MOVD	(24+FAST_R1)(RSP), R1
	FMOVD	(24+FAST_FR)(RSP), F0
	RET

// cgoFastUnpack is called with the C ABI on the system stack, with the
// frame in R0.
TEXT cgoFastUnpack<>(SB),NOSPLIT|NOFRAME,$0
	STP.W	(R19, R30), -16(RSP)
	MOVD	R0, R19
	MOVD	(FAST_INT+0)(R19), R0
	MOVD	(FAST_INT+8)(R19), R1
	MOVD	(FAST_INT+16)(R19), R2
	MOVD	(FAST_INT+24)(R19), R3
	MOVD	(FAST_INT+32)(R19), R4
	MOVD	(FAST_INT+40)(R19), R5
	MOVD	(FAST_INT+48)(R19), R6
	MOVD	(FAST_INT+56)(R19), R7
	FMOVD	(FAST_FLOAT+0)(R19), F0
	FMOVD	(FAST_FLOAT+8)(R19), F1
	FMOVD	(FAST_FLOAT+16)(R19), F2
	FMOVD	(FAST_FLOAT+24)(R19), F3
	FMOVD	(FAST_FLOAT+32)(R19), F4
	FMOVD	(FAST_FLOAT+40)(R19), F5
	FMOVD	(FAST_FLOAT+48)(R19), F6
	FMOVD	(FAST_FLOAT+56)(R19), F7
	MOVD	FAST_FN(R19), R9
	BL	(R9)
	MOVD	R0, FAST_R0(R19)
	MOVD	R1, FAST_R1(R19)
	FMOVD	F0, FAST_FR(R19)
	LDP.P	16(RSP), (R19, R30)
	RET
