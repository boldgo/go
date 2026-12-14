// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package cgotest

/*
#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#cgo nonblocking nbNone
#cgo nonblocking nbInts6
#cgo nonblocking nbInts
#cgo nonblocking nbSigned
#cgo nonblocking nbUnsigned
#cgo nonblocking nbNarrow
#cgo nonblocking nbNot
#cgo nonblocking nbMixed
#cgo nonblocking nbFloats
#cgo nonblocking nbFloat32
#cgo nonblocking nbString
#cgo nonblocking nbIncr
#cgo nonblocking nbStore
#cgo nonblocking nbErrno
#cgo nonblocking nbErrnoVoid
#cgo nonblocking nbErrnoPtr
#cgo nonblocking nbErrnoDouble
#cgo nonblocking nbEnum
#cgo nonblocking nbFunc
#cgo nonblocking nbCallFunc
#cgo nonblocking nbStruct
#cgo nonblocking nbReturnStruct
#cgo nonblocking nbLen
#cgo noescape nbLen

static int nbNone(void) { return 7; }

static long long nbInts6(long long a, long long b, long long c, long long d, long long e, long long f) {
	return a + 2*b + 3*c + 4*d + 5*e + 6*f;
}

static long long nbInts(long long a, long long b, long long c, long long d, long long e, long long f, long long g, long long h) {
	return a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h;
}

static long long nbSigned(signed char a, short b, int c, long long d) {
	return (long long)a * 1000000000000LL + (long long)b * 100000LL + (long long)c + d;
}

static unsigned long long nbUnsigned(unsigned char a, unsigned short b, unsigned int c, unsigned long long d) {
	return (unsigned long long)a + b + c + d;
}

static signed char nbNarrow(signed char a, unsigned char b) { return a - (signed char)b; }

static bool nbNot(bool b) { return !b; }

static double nbMixed(int a, double b, long c, float d, const char *e, double f) {
	return a + 2*b + 3*c + 4*d + 5*(double)strlen(e) + 6*f;
}

static double nbFloats(double a, double b, double c, double d, double e, double f, double g, double h) {
	return a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h;
}

static float nbFloat32(float a, int b, float c) { return a * b + c; }

static const char *nbString(int i) {
	static const char *s[] = {"zero", "one"};
	return s[i];
}

static int *nbIncr(int *p) {
	(*p)++;
	return p;
}

static void nbStore(int *p, int v) { *p = v; }

static int nbErrno(int e) {
	errno = e;
	return -e;
}

static void nbErrnoVoid(int e) { errno = e; }

static const char *nbErrnoPtr(int e) {
	errno = e;
	return e ? NULL : "ok";
}

static double nbErrnoDouble(double x, int e) {
	errno = e;
	return x * 2;
}

enum nbE { nbMinus = -1, nbTwo = 2 };

static enum nbE nbEnum(enum nbE e) { return e == nbMinus ? nbTwo : nbMinus; }

typedef int (*nbFn)(int);

static int nbTwice(int x) { return 2 * x; }

static nbFn nbFunc(void) { return nbTwice; }

static int nbCallFunc(nbFn f, int x) { return f(x); }

typedef struct { int x, y; } nbPair;

static int nbStruct(nbPair p) { return p.x - p.y; }

static nbPair nbReturnStruct(int x) {
	nbPair p = {x, -x};
	return p;
}

static size_t nbLen(const char *s) { return strlen(s); }
*/
import "C"

import (
	"runtime"
	"syscall"
	"testing"
	"unsafe"
)

// Calls of #cgo nonblocking functions whose parameters and result go in
// registers call the C function directly (see runtime.cgocallFast).
// Check the C ABI for each kind of parameter and result, including the
// functions that take the general path, with a structure or with a
// floating-point result and errno.
func testNonblockingCalls(t *testing.T) {
	n := runtime.NumCgoCall()
	if got := C.nbNone(); got != 7 {
		t.Errorf("nbNone() = %d, want 7", got)
	}
	if got := runtime.NumCgoCall() - n; got != 1 {
		t.Errorf("NumCgoCall grew by %d over one call, want 1", got)
	}
	if got := C.nbInts6(1, 2, 3, 4, 5, -6); got != 19 {
		t.Errorf("nbInts6(1, ..., -6) = %d, want 19", got)
	}
	if got := C.nbInts(1, 2, 3, 4, 5, 6, 7, 8); got != 204 {
		t.Errorf("nbInts(1, ..., 8) = %d, want 204", got)
	}
	if got := C.nbSigned(-3, -4, -5, -6); got != -3000000400011 {
		t.Errorf("nbSigned(-3, -4, -5, -6) = %d, want -3000000400011", got)
	}
	if got := C.nbUnsigned(255, 65535, 1<<32-1, 1<<64-1-(1<<32-1)-65535-255); got != 1<<64-1 {
		t.Errorf("nbUnsigned = %d, want %d", got, uint64(1<<64-1))
	}
	if got := C.nbNarrow(-100, 200); got != -44 {
		t.Errorf("nbNarrow(-100, 200) = %d, want -44", got)
	}
	if C.nbNot(true) || !C.nbNot(false) {
		t.Errorf("nbNot(true) = %v, nbNot(false) = %v", C.nbNot(true), C.nbNot(false))
	}
	s := C.CString("hello")
	defer C.free(unsafe.Pointer(s))
	if got := C.nbMixed(1, 2, 3, 4, s, 6); got != 1+4+9+16+25+36 {
		t.Errorf("nbMixed = %v, want %v", got, 1+4+9+16+25+36)
	}
	if got := C.nbFloats(1, 2, 3, 4, 5, 6, 7, 8.5); got != 208 {
		t.Errorf("nbFloats(1, ..., 8.5) = %v, want 208", got)
	}
	if got := C.nbFloat32(1.5, -4, 0.25); got != -5.75 {
		t.Errorf("nbFloat32(1.5, -4, 0.25) = %v, want -5.75", got)
	}
	if got := C.GoString(C.nbString(1)); got != "one" {
		t.Errorf("nbString(1) = %q, want one", got)
	}
	x := new(C.int)
	if p := C.nbIncr(x); p != x || *x != 1 {
		t.Errorf("nbIncr(%p) = %p, *x = %d, want %p and 1", x, p, *x, x)
	}
	C.nbStore(x, 42)
	if *x != 42 {
		t.Errorf("after nbStore(x, 42), *x = %d", *x)
	}
	if r, err := C.nbErrno(0); r != 0 || err != nil {
		t.Errorf("nbErrno(0) = %d, %v, want 0, nil", r, err)
	}
	if r, err := C.nbErrno(C.int(syscall.EINVAL)); r != -C.int(syscall.EINVAL) || err != syscall.EINVAL {
		t.Errorf("nbErrno(EINVAL) = %d, %v, want %d, EINVAL", r, err, -C.int(syscall.EINVAL))
	}
	if _, err := C.nbErrnoVoid(C.int(syscall.ENOENT)); err != syscall.ENOENT {
		t.Errorf("nbErrnoVoid(ENOENT) = %v, want ENOENT", err)
	}
	if p, err := C.nbErrnoPtr(0); C.GoString(p) != "ok" || err != nil {
		t.Errorf("nbErrnoPtr(0) = %p, %v, want \"ok\", nil", p, err)
	}
	if p, err := C.nbErrnoPtr(C.int(syscall.EPERM)); p != nil || err != syscall.EPERM {
		t.Errorf("nbErrnoPtr(EPERM) = %p, %v, want nil, EPERM", p, err)
	}
	if r, err := C.nbErrnoDouble(1.5, C.int(syscall.EDOM)); r != 3 || err != syscall.EDOM {
		t.Errorf("nbErrnoDouble(1.5, EDOM) = %v, %v, want 3, EDOM", r, err)
	}
	if got := C.nbEnum(C.nbMinus); got != C.nbTwo {
		t.Errorf("nbEnum(nbMinus) = %d, want %d", got, C.nbTwo)
	}
	if got := C.nbCallFunc(C.nbFunc(), 21); got != 42 {
		t.Errorf("nbCallFunc(nbFunc(), 21) = %d, want 42", got)
	}
	if got := C.nbStruct(C.nbPair{x: 5, y: 3}); got != 2 {
		t.Errorf("nbStruct({5, 3}) = %d, want 2", got)
	}
	if got := C.nbReturnStruct(4); got.x != 4 || got.y != -4 {
		t.Errorf("nbReturnStruct(4) = %+v, want {4 -4}", got)
	}

	// The argument of a noescape function stays on the stack.
	allocs := testing.AllocsPerRun(100, func() {
		var b [8]byte
		copy(b[:], "go")
		if C.nbLen((*C.char)(unsafe.Pointer(&b[0]))) != 2 {
			panic("nbLen")
		}
	})
	if allocs != 0 {
		t.Errorf("a call of a noescape function allocates %v times", allocs)
	}
}
