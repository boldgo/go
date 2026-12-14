// Copyright 2018 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

#include "textflag.h"
#include "funcdata.h"

#ifdef GOEXPERIMENT_regabiargs
// The stubs return the integer results in RET0 to RET7, which callReflect
// and callMethod store in the abi.RegArgs at 40(SP), the highest address
// local (see methodValueCallFrameObjs in the runtime).
#define CLEAR_REGARGS \
	Get SP; \
	I32Const $40; \
	I32Add; \
	I32Const $0; \
	I32Const $136; \
	MemoryFill; \
	MOVD $40(SP), 24(SP)
#define LOAD_RESULTS \
	MOVD 40(SP), RET0; \
	MOVD 48(SP), RET1; \
	MOVD 56(SP), RET2; \
	MOVD 64(SP), RET3; \
	MOVD 72(SP), RET4; \
	MOVD 80(SP), RET5; \
	MOVD 88(SP), RET6; \
	MOVD 96(SP), RET7
#else
#define CLEAR_REGARGS MOVD $0, 24(SP)
#define LOAD_RESULTS
#endif

// makeFuncStub is the code half of the function returned by MakeFunc.
// See the comment on the declaration of makeFuncStub in makefunc.go
// for more details.
// No arg size here; runtime pulls arg map out of the func value.
#ifdef GOEXPERIMENT_regabiargs
TEXT ·makeFuncStub(SB),(NOSPLIT|WRAPPER),$176
#else
TEXT ·makeFuncStub(SB),(NOSPLIT|WRAPPER),$40
#endif
	NO_LOCAL_POINTERS

	MOVD CTXT, 0(SP)

	Get SP
	Get SP
	I64ExtendI32U
	I64Const $argframe+0(FP)
	I64Add
	I64Store $8

	MOVB $0, 32(SP)
	MOVD $32(SP), 16(SP)
	CLEAR_REGARGS

	CALL ·callReflect<ABIInternal>(SB)
	LOAD_RESULTS
	RET

// methodValueCall is the code half of the function returned by makeMethodValue.
// See the comment on the declaration of methodValueCall in makefunc.go
// for more details.
// No arg size here; runtime pulls arg map out of the func value.
#ifdef GOEXPERIMENT_regabiargs
TEXT ·methodValueCall(SB),(NOSPLIT|WRAPPER),$176
#else
TEXT ·methodValueCall(SB),(NOSPLIT|WRAPPER),$40
#endif
	NO_LOCAL_POINTERS

	MOVD CTXT, 0(SP)

	Get SP
	Get SP
	I64ExtendI32U
	I64Const $argframe+0(FP)
	I64Add
	I64Store $8

	MOVB $0, 32(SP)
	MOVD $32(SP), 16(SP)
	CLEAR_REGARGS

	CALL ·callMethod<ABIInternal>(SB)
	LOAD_RESULTS
	RET
