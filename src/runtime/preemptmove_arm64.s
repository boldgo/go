// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

#include "go_asm.h"
#include "textflag.h"

// func memmovePreemptible(to, from unsafe.Pointer, n uintptr)
TEXT runtime·memmovePreemptible<ABIInternal>(SB), NOSPLIT|NOFRAME, $0-24
	// R0 = to, R1 = from, R2 = n, as memmove and memmoveChunked take them.
	CMP	$const_noscanChunk, R2
	BHI	chunked
	JMP	runtime·memmove<ABIInternal>(SB)
chunked:
	JMP	runtime·memmoveChunked<ABIInternal>(SB)

// func memclrNoHeapPointersPreemptible(ptr unsafe.Pointer, n uintptr)
TEXT runtime·memclrNoHeapPointersPreemptible<ABIInternal>(SB), NOSPLIT|NOFRAME, $0-16
	// R0 = ptr, R1 = n
	CMP	$const_noscanChunk, R1
	BHI	chunked
	JMP	runtime·memclrNoHeapPointers<ABIInternal>(SB)
chunked:
	// memclrNoHeapPointersChunked takes the size first.
	MOVD	R0, R2
	MOVD	R1, R0
	MOVD	R2, R1
	JMP	runtime·memclrNoHeapPointersChunked<ABIInternal>(SB)
