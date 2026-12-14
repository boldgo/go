// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !race && !windows && !plan9

#include "go_asm.h"
#include "go_tls.h"
#include "tls_arm64.h"
#include "textflag.h"

// func cgocallFast(fn unsafe.Pointer, ...)
// R0 is fn; R1-R8 are the integer arguments and F0-F7 the
// floating-point ones. The results are in R0 and R1, and the
// floating-point one in F0. See cgocallfast.go.
//
// The frame is the one systemstack_switch has past its prologue, so
// that unwinding from the PC and SP saved in g.sched finds the caller.
TEXT ·cgocallFast<ABIInternal>(SB),NOSPLIT,$0
#ifdef GOEXPERIMENT_runtimesecret
	MOVW	g_secret(g), R9
	CBZ	R9, fast
	BL	·cgocallFastSlow<ABIInternal>(SB)
	RET
fast:
#endif
	MOVD	g_m(g), R19
	MOVD	m_ncgocall(R19), R9
	ADD	$1, R9
	MOVD	R9, m_ncgocall(R19)
	MOVD	m_cgoCallers(R19), R9
	CBZ	R9, nocallers
	MOVD	ZR, (R9)
nocallers:
	MOVD	$1, R9
	MOVB	R9, m_incgo(R19)
	MOVB	R9, m_incgoNonblock(R19)
	MOVW	m_ncgo(R19), R9
	ADDW	$1, R9
	MOVW	R9, m_ncgo(R19)

	// Save the goroutine's state as gosave_systemstack_switch does, for
	// tracebacks and for cgocallback to report a callback.
	MOVD	$runtime·systemstack_switch(SB), R9
	ADD	$8, R9
	MOVD	R9, (g_sched+gobuf_pc)(g)
	MOVD	RSP, R20
	MOVD	R20, (g_sched+gobuf_sp)(g)
	MOVD	R29, (g_sched+gobuf_bp)(g)
	MOVD	ZR, (g_sched+gobuf_lr)(g)

	// Call on the system stack. R19-R24 and g survive the C call;
	// save_g clobbers R0 and R27. RET restores R29 and R30.
	MOVD	R0, R23
	MOVD	g, R24
	MOVD	m_g0(R19), g
	BL	runtime·save_g(SB)
	MOVD	(g_sched+gobuf_sp)(g), R9
	MOVD	R9, RSP
	MOVD	(g_sched+gobuf_bp)(g), R29
	MOVD	R1, R0
	MOVD	R2, R1
	MOVD	R3, R2
	MOVD	R4, R3
	MOVD	R5, R4
	MOVD	R6, R5
	MOVD	R7, R6
	MOVD	R8, R7
	BL	(R23)
	MOVD	R24, g
	MOVD	R0, R23
	BL	runtime·save_g(SB)
	MOVD	R23, R0
	MOVD	R20, RSP

	MOVB	ZR, m_incgo(R19)
	MOVB	ZR, m_incgoNonblock(R19)
	MOVW	m_ncgo(R19), R9
	SUBW	$1, R9
	MOVW	R9, m_ncgo(R19)

	// C code may have changed DIT on this thread. See
	// internal/runtime/sys.DITSupported.
	MOVBU	internal∕cpu·ARM64+const_offsetARM64HasDIT(SB), R9
	CBZ	R9, done
	MRS	DIT, R9
	UBFX	$24, R9, $1, R9
	MOVBU	g_ditWanted(g), R10
	CMP	R9, R10
	BEQ	done
	CBZ	R10, ditoff
	MSR	$1, DIT
#ifdef GOOS_darwin
	// See internal/runtime/sys.EnableDIT.
	DSB	$7
	ISB	$15
#endif
	B	done
ditoff:
	MSR	$0, DIT
done:
	RET
