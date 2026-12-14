// asmcheck

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build goexperiment.simdstable

package codegen

func vecSumInt32(a []int32) int32 {
	var s int32
	// amd64/v1:`.*x86HasAVX2`
	// amd64/v3:-`.*x86HasAVX2`
	// arm64:`VADDV`
	for _, x := range a {
		// amd64:`VPADDD\s+\(.*\), Y` `ADDL`
		// arm64:`VADD\s+V[0-9]+\.S4`
		s += x
	}
	return s
}

func vecMaxUint8(a []uint8) uint8 {
	var m uint8
	// arm64:`VUMAXV`
	for _, x := range a {
		// amd64:`VPMAXUB\s.*Y`
		// arm64:`VUMAX\s`
		m = max(m, x)
	}
	return m
}

func vecMinInt64(a []int64) int64 {
	var m int64
	for _, x := range a {
		// amd64:-`VPMINSQ`
		// arm64:-`VSMIN`
		m = min(m, x)
	}
	return m
}

func vecAdd(d, a, b []int16) {
	for i := range d {
		// amd64:`VPADDW\s.*Y`
		// arm64:`VADD\s+V[0-9]+\.H8`
		d[i] = a[i] + b[i]
	}
}

func vecMulInt32(d, a []int32) {
	for i := range d {
		// amd64:`VPMULLD\s.*Y`
		// arm64:`VMUL\s+V[0-9]+\.S4`
		d[i] *= a[i]
	}
}

func vecMulInt64(d, a []int64) {
	for i := range d {
		// amd64:-`VPMULLQ`
		d[i] *= a[i]
	}
}

func vecAndNot(d, a []uint32) {
	for i := range d {
		// amd64:`VPANDN\s.*Y`
		// arm64:`VBIC\s`
		d[i] = a[i] &^ d[i]
	}
}

func vecShift(d, a []int32) {
	for i := range d {
		// amd64:`VPSRAD\s+\$3`
		// arm64:`VSSHR\s+\$3`
		d[i] = a[i] >> 3
	}
}

func vecFloat(d, a []float64, k float64) {
	for i := range d {
		// amd64/v1:`VMULPD\s.*Y` `VADDPD\s.*Y`
		// amd64/v3:-`VMULPD\s.*Y`
		// arm64:`VFMLA\s`
		d[i] += a[i] * k
	}
}

func vecDiv(d, a []float32) {
	for i := range d {
		// amd64:`VDIVPS\s.*Y`
		// arm64:`VFDIV\s`
		d[i] = a[i] / d[i]
	}
}

func vecFloatSum(a []float64) (s float64) {
	for _, x := range a {
		// amd64:-`VADDPD`
		// arm64:-`VFADD`
		s += x
	}
	return
}

func vecVarShift(d []uint32, k uint) {
	for i := range d {
		// amd64:-`VPSLL`
		// arm64:-`VUSHL`
		d[i] <<= k
	}
}
