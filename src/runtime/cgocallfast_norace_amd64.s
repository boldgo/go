// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !race && !windows && !plan9

#include "go_asm.h"
#include "go_tls.h"
#include "textflag.h"

// func cgocallFast(fn unsafe.Pointer, ...)
// AX is fn; BX, CX, DI, SI, R8 and R9 are the integer arguments and
// X0-X7 the floating-point ones. The results are in AX and BX, and the
// floating-point one in X0. See cgocallfast.go.
TEXT ·cgocallFast<ABIInternal>(SB),NOSPLIT,$0
#ifdef GOEXPERIMENT_runtimesecret
	CMPL	g_secret(R14), $0
	JEQ	fast
	CALL	·cgocallFastSlow<ABIInternal>(SB)
	RET
fast:
#endif
	MOVQ	g_m(R14), R12
	INCQ	m_ncgocall(R12)
	MOVQ	m_cgoCallers(R12), R13
	TESTQ	R13, R13
	JEQ	nocallers
	MOVQ	$0, (R13)
nocallers:
	MOVB	$1, m_incgo(R12)
	MOVB	$1, m_incgoNonblock(R12)
	INCL	m_ncgo(R12)

	// Save the goroutine's state as gosave_systemstack_switch does, for
	// tracebacks and for cgocallback to report a callback. Like
	// systemstack_switch's, the frame holds the saved BP and the return
	// PC.
	MOVQ	$runtime·systemstack_switch+8(SB), R13
	MOVQ	R13, (g_sched+gobuf_pc)(R14)
	MOVQ	SP, (g_sched+gobuf_sp)(R14)
	MOVQ	BP, (g_sched+gobuf_bp)(R14)

	// Move the integer arguments to the C argument registers.
	MOVQ	AX, R11
	MOVQ	DI, DX
	MOVQ	BX, DI
	MOVQ	SI, AX
	MOVQ	CX, SI
	MOVQ	AX, CX

	// Call on the system stack. BX, R12 and R14 survive the C call.
	MOVQ	SP, BX
	MOVQ	m_g0(R12), R13
	get_tls(R10)
	MOVQ	R13, g(R10)
	MOVQ	(g_sched+gobuf_sp)(R13), SP
	ANDQ	$~15, SP
	CALL	R11
	MOVQ	BX, SP
	get_tls(R10)
	MOVQ	R14, g(R10)
	XORPS	X15, X15
	MOVQ	DX, BX

	MOVB	$0, m_incgo(R12)
	MOVB	$0, m_incgoNonblock(R12)
	DECL	m_ncgo(R12)
	RET
