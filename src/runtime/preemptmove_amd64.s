// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

#include "go_asm.h"
#include "textflag.h"

// func memmovePreemptible(to, from unsafe.Pointer, n uintptr)
TEXT runtime·memmovePreemptible<ABIInternal>(SB), NOSPLIT, $0-24
	// AX = to, BX = from, CX = n, as memmove and memmoveChunked take them.
	CMPQ	CX, $const_noscanChunk
	JHI	chunked
	JMP	runtime·memmove<ABIInternal>(SB)
chunked:
	JMP	runtime·memmoveChunked<ABIInternal>(SB)

// func memclrNoHeapPointersPreemptible(ptr unsafe.Pointer, n uintptr)
TEXT runtime·memclrNoHeapPointersPreemptible<ABIInternal>(SB), NOSPLIT, $0-16
	// AX = ptr, BX = n
	CMPQ	BX, $const_noscanChunk
	JHI	chunked
	JMP	runtime·memclrNoHeapPointers<ABIInternal>(SB)
chunked:
	// memclrNoHeapPointersChunked takes the size first.
	XCHGQ	AX, BX
	JMP	runtime·memclrNoHeapPointersChunked<ABIInternal>(SB)
