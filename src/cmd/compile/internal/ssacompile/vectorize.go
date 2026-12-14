// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssacompile

import (
	"fmt"
	"internal/buildcfg"
	"internal/goarch"
	"math/bits"
	"slices"

	"cmd/compile/internal/base"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/ssa"
	"cmd/compile/internal/ssa/block"
	"cmd/compile/internal/ssa/ssaop"
	"cmd/compile/internal/types"
	"cmd/internal/src"
)

// vectorize rewrites counted innermost loops whose iterations work on
// independent elements of arrays and slices so that each iteration of a new
// loop handles a vector of consecutive iterations of the original.
//
// It runs on generic ops, after prove has removed the bounds checks it can
// and branchelim has turned the if-forms of min and max into CondSelect. It
// runs before late opt, which cleans up the arithmetic of the checks it adds,
// and before memcombine, writebarrier and lower. cpufeatures, which runs
// later, credits the vector loop with the CPU feature of its guard.
//
// A loop qualifies if
//   - it is an innermost loop whose header holds its only exit, a test of an
//     induction variable i that steps by 1 (see findIndVar);
//   - its body is straight-line code, apart from bounds checks of indexes
//     i+c and if-forms of min and max;
//   - it has no calls and no memory operations other than loads and stores
//     of elements i+c of arrays and slices whose base doesn't change in the
//     loop, all of one element size;
//   - every value it computes from the elements is an element-wise operation
//     the target has a vector op for, and every header phi other than i and
//     memory reduces such values with an associative and commutative integer
//     operation (+, -, &, |, ^, min or max).
//
// The loop is versioned. The new code checks that the loop runs at least one
// vector's worth of iterations, that the CPU has the vector feature (on amd64
// below GOAMD64=v3), and that the vector loop behaves like the scalar one:
// that the pointers the loop nil-checks aren't nil, that the bounds checks
// pass for every iteration the vector loop runs, and that running the memory
// accesses of a vector of iterations access by access rather than iteration
// by iteration doesn't change what a load sees or which store wins. If so, the
// vector loop runs as many whole vectors as there are and hands off to the
// original loop for the rest. Otherwise the original loop runs it all, and
// panics, if it does, at the same iteration after the same stores.
//
// Floating-point reductions are left alone, since reassociating them changes
// the result. Element-wise floating-point operations are exact, and where the
// backend always fuses a scalar multiply and add into a single rounding
// (arm64), the vector code fuses the same pairs. Where whether it fuses
// depends on the order of lowering (amd64 at GOAMD64=v3 and up), loops that
// add the result of a multiply are left alone.
func vectorize(f *ssa.Func) {
	if base.Debug.Vectorize == 0 {
		return
	}
	tgt := vecTargetFor(f)
	if tgt == nil {
		return
	}
	ln := f.Loopnest()
	if len(ln.Loops) == 0 || ln.HasIrreducible {
		return
	}
	var ivs []indVar
	found := false
	var loops []*vecLoop
	for _, l := range ln.Loops {
		if !l.IsInner {
			continue
		}
		if !found {
			ivs = findIndVar(f)
			found = true
		}
		vl := newVecLoop(f, tgt, ln, l)
		if why := vl.analyze(ivs); why != "" {
			if base.Debug.Vectorize >= 3 {
				f.Warnl(vl.pos, "loop not vectorized: %s", why)
			}
			continue
		}
		loops = append(loops, vl)
	}
	for _, vl := range loops {
		vl.transform()
		if base.Debug.Vectorize >= 2 {
			f.Warnl(vl.pos, "vectorized loop (%s)", vl.describe())
		}
	}
}

// vop is a vector operation, independent of the element type.
type vop uint8

const (
	vAdd vop = iota
	vSub
	vMul
	vDiv
	vAnd
	vOr
	vXor
	vAndNot
	vMin
	vMax
	vShl
	vShr
	vNeg
	vNot
	vSqrt
	vFMA
	vRotl
)

var vopNames = [...]string{"add", "sub", "mul", "div", "and", "or", "xor", "andnot", "min", "max", "shl", "shr", "neg", "not", "sqrt", "fma", "rotl"}

// lclass is the kind of lane an operation works on. Integer operations
// whose result doesn't depend on signedness use lInt.
type lclass uint8

const (
	lInt lclass = iota
	lSigned
	lUnsigned
	lFloat
)

type vecKey struct {
	op  vop
	es  int64 // element size in bytes
	cls lclass
}

// vecTarget describes the vectors vectorize uses on an architecture.
type vecTarget struct {
	amd64 bool
	width int64       // vector size in bytes
	vt    *types.Type // the SSA type of such vectors
	guard bool        // the vector loop needs a run-time check for AVX2
	fma   bool        // the backend fuses scalar float x*y+z into one rounding
	ops   map[vecKey]ssaop.Op

	// unroll is how many vectors an iteration of a loop that only reduces
	// works on.
	unroll int64

	// The backend may or may not fuse scalar float x*y+z, depending on
	// the order in which it lowers the multiply and merges loads into it.
	fmaVaries bool
}

func vecTargetFor(f *ssa.Func) *vecTarget {
	if !buildcfg.Experiment.SIMDStable || f.Config.SoftFloat {
		return nil
	}
	switch f.Config.Ctxt.Arch.Family {
	case goarch.AMD64:
		return &vecTarget{
			amd64: true,
			width: 32,
			vt:    types.TypeVec256,
			guard: buildcfg.GOAMD64 < 3,
			ops:   vecOpsAMD64,

			unroll: 4,

			fmaVaries: buildcfg.GOAMD64 >= 3,
		}
	case goarch.ARM64:
		return &vecTarget{
			width: 16,
			vt:    types.TypeVec128,
			fma:   true,
			ops:   vecOpsARM64,

			unroll: 4,
		}
	}
	return nil
}

// The vector ops of 256-bit vectors on amd64. All of them lower to VEX
// encodings that need at most AVX2; the 64-bit lane multiplies, mins, maxes
// and signed right shifts, and all 8-bit lane multiplies and shifts, would
// need AVX-512 or don't exist.
var vecOpsAMD64 = map[vecKey]ssaop.Op{
	{vAdd, 1, lInt}:      ssaop.OpAddInt8x32,
	{vSub, 1, lInt}:      ssaop.OpSubInt8x32,
	{vAnd, 1, lInt}:      ssaop.OpAndInt8x32,
	{vOr, 1, lInt}:       ssaop.OpOrInt8x32,
	{vXor, 1, lInt}:      ssaop.OpXorInt8x32,
	{vAndNot, 1, lInt}:   ssaop.OpAndNotInt8x32,
	{vMin, 1, lSigned}:   ssaop.OpMinInt8x32,
	{vMin, 1, lUnsigned}: ssaop.OpMinUint8x32,
	{vMax, 1, lSigned}:   ssaop.OpMaxInt8x32,
	{vMax, 1, lUnsigned}: ssaop.OpMaxUint8x32,
	{vAdd, 2, lInt}:      ssaop.OpAddInt16x16,
	{vSub, 2, lInt}:      ssaop.OpSubInt16x16,
	{vMul, 2, lInt}:      ssaop.OpMulInt16x16,
	{vAnd, 2, lInt}:      ssaop.OpAndInt16x16,
	{vOr, 2, lInt}:       ssaop.OpOrInt16x16,
	{vXor, 2, lInt}:      ssaop.OpXorInt16x16,
	{vAndNot, 2, lInt}:   ssaop.OpAndNotInt16x16,
	{vMin, 2, lSigned}:   ssaop.OpMinInt16x16,
	{vMin, 2, lUnsigned}: ssaop.OpMinUint16x16,
	{vMax, 2, lSigned}:   ssaop.OpMaxInt16x16,
	{vMax, 2, lUnsigned}: ssaop.OpMaxUint16x16,
	{vShl, 2, lInt}:      ssaop.OpShiftAllLeftInt16x16,
	{vShr, 2, lSigned}:   ssaop.OpShiftAllRightInt16x16,
	{vShr, 2, lUnsigned}: ssaop.OpShiftAllRightUint16x16,
	{vAdd, 4, lInt}:      ssaop.OpAddInt32x8,
	{vSub, 4, lInt}:      ssaop.OpSubInt32x8,
	{vMul, 4, lInt}:      ssaop.OpMulInt32x8,
	{vAnd, 4, lInt}:      ssaop.OpAndInt32x8,
	{vOr, 4, lInt}:       ssaop.OpOrInt32x8,
	{vXor, 4, lInt}:      ssaop.OpXorInt32x8,
	{vAndNot, 4, lInt}:   ssaop.OpAndNotInt32x8,
	{vMin, 4, lSigned}:   ssaop.OpMinInt32x8,
	{vMin, 4, lUnsigned}: ssaop.OpMinUint32x8,
	{vMax, 4, lSigned}:   ssaop.OpMaxInt32x8,
	{vMax, 4, lUnsigned}: ssaop.OpMaxUint32x8,
	{vShl, 4, lInt}:      ssaop.OpShiftAllLeftInt32x8,
	{vShr, 4, lSigned}:   ssaop.OpShiftAllRightInt32x8,
	{vShr, 4, lUnsigned}: ssaop.OpShiftAllRightUint32x8,
	{vAdd, 8, lInt}:      ssaop.OpAddInt64x4,
	{vSub, 8, lInt}:      ssaop.OpSubInt64x4,
	{vAnd, 8, lInt}:      ssaop.OpAndInt64x4,
	{vOr, 8, lInt}:       ssaop.OpOrInt64x4,
	{vXor, 8, lInt}:      ssaop.OpXorInt64x4,
	{vAndNot, 8, lInt}:   ssaop.OpAndNotInt64x4,
	{vShl, 8, lInt}:      ssaop.OpShiftAllLeftInt64x4,
	{vShr, 8, lUnsigned}: ssaop.OpShiftAllRightUint64x4,
	{vAdd, 4, lFloat}:    ssaop.OpAddFloat32x8,
	{vSub, 4, lFloat}:    ssaop.OpSubFloat32x8,
	{vMul, 4, lFloat}:    ssaop.OpMulFloat32x8,
	{vDiv, 4, lFloat}:    ssaop.OpDivFloat32x8,
	{vSqrt, 4, lFloat}:   ssaop.OpSqrtFloat32x8,
	{vAdd, 8, lFloat}:    ssaop.OpAddFloat64x4,
	{vSub, 8, lFloat}:    ssaop.OpSubFloat64x4,
	{vMul, 8, lFloat}:    ssaop.OpMulFloat64x4,
	{vDiv, 8, lFloat}:    ssaop.OpDivFloat64x4,
	{vSqrt, 8, lFloat}:   ssaop.OpSqrtFloat64x4,
}

// The 128-bit ops amd64 uses to reduce a vector to a scalar.
var vecOpsAMD64x128 = map[vecKey]ssaop.Op{
	{vAdd, 1, lInt}:      ssaop.OpAddInt8x16,
	{vAnd, 1, lInt}:      ssaop.OpAndInt8x16,
	{vOr, 1, lInt}:       ssaop.OpOrInt8x16,
	{vXor, 1, lInt}:      ssaop.OpXorInt8x16,
	{vMin, 1, lSigned}:   ssaop.OpMinInt8x16,
	{vMin, 1, lUnsigned}: ssaop.OpMinUint8x16,
	{vMax, 1, lSigned}:   ssaop.OpMaxInt8x16,
	{vMax, 1, lUnsigned}: ssaop.OpMaxUint8x16,
	{vAdd, 2, lInt}:      ssaop.OpAddInt16x8,
	{vAnd, 2, lInt}:      ssaop.OpAndInt16x8,
	{vOr, 2, lInt}:       ssaop.OpOrInt16x8,
	{vXor, 2, lInt}:      ssaop.OpXorInt16x8,
	{vMin, 2, lSigned}:   ssaop.OpMinInt16x8,
	{vMin, 2, lUnsigned}: ssaop.OpMinUint16x8,
	{vMax, 2, lSigned}:   ssaop.OpMaxInt16x8,
	{vMax, 2, lUnsigned}: ssaop.OpMaxUint16x8,
	{vAdd, 4, lInt}:      ssaop.OpAddInt32x4,
	{vAnd, 4, lInt}:      ssaop.OpAndInt32x4,
	{vOr, 4, lInt}:       ssaop.OpOrInt32x4,
	{vXor, 4, lInt}:      ssaop.OpXorInt32x4,
	{vMin, 4, lSigned}:   ssaop.OpMinInt32x4,
	{vMin, 4, lUnsigned}: ssaop.OpMinUint32x4,
	{vMax, 4, lSigned}:   ssaop.OpMaxInt32x4,
	{vMax, 4, lUnsigned}: ssaop.OpMaxUint32x4,
	{vAdd, 8, lInt}:      ssaop.OpAddInt64x2,
	{vAnd, 8, lInt}:      ssaop.OpAndInt64x2,
	{vOr, 8, lInt}:       ssaop.OpOrInt64x2,
	{vXor, 8, lInt}:      ssaop.OpXorInt64x2,
}

// The NEON ops of arm64. NEON has no 64-bit lane multiply, min or max.
var vecOpsARM64 = map[vecKey]ssaop.Op{
	{vAdd, 1, lInt}:      ssaop.OpAddInt8x16,
	{vSub, 1, lInt}:      ssaop.OpSubInt8x16,
	{vMul, 1, lInt}:      ssaop.OpMulInt8x16,
	{vAnd, 1, lInt}:      ssaop.OpAndInt8x16,
	{vOr, 1, lInt}:       ssaop.OpOrInt8x16,
	{vXor, 1, lInt}:      ssaop.OpXorInt8x16,
	{vAndNot, 1, lInt}:   ssaop.OpAndNotInt8x16,
	{vMin, 1, lSigned}:   ssaop.OpMinInt8x16,
	{vMin, 1, lUnsigned}: ssaop.OpMinUint8x16,
	{vMax, 1, lSigned}:   ssaop.OpMaxInt8x16,
	{vMax, 1, lUnsigned}: ssaop.OpMaxUint8x16,
	{vShl, 1, lInt}:      ssaop.OpShiftAllLeftInt8x16,
	{vShr, 1, lSigned}:   ssaop.OpShiftAllRightInt8x16,
	{vShr, 1, lUnsigned}: ssaop.OpShiftAllRightUint8x16,
	{vNeg, 1, lInt}:      ssaop.OpNegInt8x16,
	{vNot, 1, lInt}:      ssaop.OpNotInt8x16,
	{vAdd, 2, lInt}:      ssaop.OpAddInt16x8,
	{vSub, 2, lInt}:      ssaop.OpSubInt16x8,
	{vMul, 2, lInt}:      ssaop.OpMulInt16x8,
	{vAnd, 2, lInt}:      ssaop.OpAndInt16x8,
	{vOr, 2, lInt}:       ssaop.OpOrInt16x8,
	{vXor, 2, lInt}:      ssaop.OpXorInt16x8,
	{vAndNot, 2, lInt}:   ssaop.OpAndNotInt16x8,
	{vMin, 2, lSigned}:   ssaop.OpMinInt16x8,
	{vMin, 2, lUnsigned}: ssaop.OpMinUint16x8,
	{vMax, 2, lSigned}:   ssaop.OpMaxInt16x8,
	{vMax, 2, lUnsigned}: ssaop.OpMaxUint16x8,
	{vShl, 2, lInt}:      ssaop.OpShiftAllLeftInt16x8,
	{vShr, 2, lSigned}:   ssaop.OpShiftAllRightInt16x8,
	{vShr, 2, lUnsigned}: ssaop.OpShiftAllRightUint16x8,
	{vNeg, 2, lInt}:      ssaop.OpNegInt16x8,
	{vNot, 2, lInt}:      ssaop.OpNotInt16x8,
	{vAdd, 4, lInt}:      ssaop.OpAddInt32x4,
	{vSub, 4, lInt}:      ssaop.OpSubInt32x4,
	{vMul, 4, lInt}:      ssaop.OpMulInt32x4,
	{vAnd, 4, lInt}:      ssaop.OpAndInt32x4,
	{vOr, 4, lInt}:       ssaop.OpOrInt32x4,
	{vXor, 4, lInt}:      ssaop.OpXorInt32x4,
	{vAndNot, 4, lInt}:   ssaop.OpAndNotInt32x4,
	{vMin, 4, lSigned}:   ssaop.OpMinInt32x4,
	{vMin, 4, lUnsigned}: ssaop.OpMinUint32x4,
	{vMax, 4, lSigned}:   ssaop.OpMaxInt32x4,
	{vMax, 4, lUnsigned}: ssaop.OpMaxUint32x4,
	{vShl, 4, lInt}:      ssaop.OpShiftAllLeftInt32x4,
	{vShr, 4, lSigned}:   ssaop.OpShiftAllRightInt32x4,
	{vShr, 4, lUnsigned}: ssaop.OpShiftAllRightUint32x4,
	{vNeg, 4, lInt}:      ssaop.OpNegInt32x4,
	{vNot, 4, lInt}:      ssaop.OpNotInt32x4,
	{vAdd, 8, lInt}:      ssaop.OpAddInt64x2,
	{vSub, 8, lInt}:      ssaop.OpSubInt64x2,
	{vAnd, 8, lInt}:      ssaop.OpAndInt64x2,
	{vOr, 8, lInt}:       ssaop.OpOrInt64x2,
	{vXor, 8, lInt}:      ssaop.OpXorInt64x2,
	{vAndNot, 8, lInt}:   ssaop.OpAndNotInt64x2,
	{vShl, 8, lInt}:      ssaop.OpShiftAllLeftInt64x2,
	{vShr, 8, lSigned}:   ssaop.OpShiftAllRightInt64x2,
	{vShr, 8, lUnsigned}: ssaop.OpShiftAllRightUint64x2,
	{vNeg, 8, lInt}:      ssaop.OpNegInt64x2,
	{vNot, 8, lInt}:      ssaop.OpNotInt64x2,
	{vAdd, 4, lFloat}:    ssaop.OpAddFloat32x4,
	{vSub, 4, lFloat}:    ssaop.OpSubFloat32x4,
	{vMul, 4, lFloat}:    ssaop.OpMulFloat32x4,
	{vDiv, 4, lFloat}:    ssaop.OpDivFloat32x4,
	{vNeg, 4, lFloat}:    ssaop.OpNegFloat32x4,
	{vSqrt, 4, lFloat}:   ssaop.OpSqrtFloat32x4,
	{vFMA, 4, lFloat}:    ssaop.OpMulAddFloat32x4,
	{vAdd, 8, lFloat}:    ssaop.OpAddFloat64x2,
	{vSub, 8, lFloat}:    ssaop.OpSubFloat64x2,
	{vMul, 8, lFloat}:    ssaop.OpMulFloat64x2,
	{vDiv, 8, lFloat}:    ssaop.OpDivFloat64x2,
	{vNeg, 8, lFloat}:    ssaop.OpNegFloat64x2,
	{vSqrt, 8, lFloat}:   ssaop.OpSqrtFloat64x2,
	{vFMA, 8, lFloat}:    ssaop.OpMulAddFloat64x2,
}

// op returns the vector op for o on elements of es bytes of class cls, or
// OpInvalid if the target has none.
func (t *vecTarget) op(o vop, es int64, cls lclass) ssaop.Op {
	if cls != lFloat {
		switch o {
		case vAdd, vSub, vMul, vAnd, vOr, vXor, vAndNot, vShl, vNeg, vNot:
			cls = lInt
		}
	}
	return t.ops[vecKey{o, es, cls}]
}

// laneOp returns the vector op, element size and class of the scalar op op,
// if it is an element-wise operation vectorize knows.
func laneOp(op ssaop.Op) (o vop, es int64, cls lclass, ok bool) {
	ok = true
	cls = lInt
	switch op {
	case ssaop.OpAdd8, ssaop.OpAdd16, ssaop.OpAdd32, ssaop.OpAdd64:
		o = vAdd
	case ssaop.OpSub8, ssaop.OpSub16, ssaop.OpSub32, ssaop.OpSub64:
		o = vSub
	case ssaop.OpMul8, ssaop.OpMul16, ssaop.OpMul32, ssaop.OpMul64:
		o = vMul
	case ssaop.OpAnd8, ssaop.OpAnd16, ssaop.OpAnd32, ssaop.OpAnd64:
		o = vAnd
	case ssaop.OpOr8, ssaop.OpOr16, ssaop.OpOr32, ssaop.OpOr64:
		o = vOr
	case ssaop.OpXor8, ssaop.OpXor16, ssaop.OpXor32, ssaop.OpXor64:
		o = vXor
	case ssaop.OpNeg8, ssaop.OpNeg16, ssaop.OpNeg32, ssaop.OpNeg64:
		o = vNeg
	case ssaop.OpCom8, ssaop.OpCom16, ssaop.OpCom32, ssaop.OpCom64:
		o = vNot
	case ssaop.OpLsh8x8, ssaop.OpLsh8x16, ssaop.OpLsh8x32, ssaop.OpLsh8x64,
		ssaop.OpLsh16x8, ssaop.OpLsh16x16, ssaop.OpLsh16x32, ssaop.OpLsh16x64,
		ssaop.OpLsh32x8, ssaop.OpLsh32x16, ssaop.OpLsh32x32, ssaop.OpLsh32x64,
		ssaop.OpLsh64x8, ssaop.OpLsh64x16, ssaop.OpLsh64x32, ssaop.OpLsh64x64:
		o = vShl
	case ssaop.OpRsh8x8, ssaop.OpRsh8x16, ssaop.OpRsh8x32, ssaop.OpRsh8x64,
		ssaop.OpRsh16x8, ssaop.OpRsh16x16, ssaop.OpRsh16x32, ssaop.OpRsh16x64,
		ssaop.OpRsh32x8, ssaop.OpRsh32x16, ssaop.OpRsh32x32, ssaop.OpRsh32x64,
		ssaop.OpRsh64x8, ssaop.OpRsh64x16, ssaop.OpRsh64x32, ssaop.OpRsh64x64:
		o, cls = vShr, lSigned
	case ssaop.OpRsh8Ux8, ssaop.OpRsh8Ux16, ssaop.OpRsh8Ux32, ssaop.OpRsh8Ux64,
		ssaop.OpRsh16Ux8, ssaop.OpRsh16Ux16, ssaop.OpRsh16Ux32, ssaop.OpRsh16Ux64,
		ssaop.OpRsh32Ux8, ssaop.OpRsh32Ux16, ssaop.OpRsh32Ux32, ssaop.OpRsh32Ux64,
		ssaop.OpRsh64Ux8, ssaop.OpRsh64Ux16, ssaop.OpRsh64Ux32, ssaop.OpRsh64Ux64:
		o, cls = vShr, lUnsigned
	case ssaop.OpAdd32F, ssaop.OpAdd64F:
		o, cls = vAdd, lFloat
	case ssaop.OpSub32F, ssaop.OpSub64F:
		o, cls = vSub, lFloat
	case ssaop.OpMul32F, ssaop.OpMul64F:
		o, cls = vMul, lFloat
	case ssaop.OpDiv32F, ssaop.OpDiv64F:
		o, cls = vDiv, lFloat
	case ssaop.OpNeg32F, ssaop.OpNeg64F:
		o, cls = vNeg, lFloat
	case ssaop.OpSqrt32, ssaop.OpSqrt:
		o, cls = vSqrt, lFloat
	case ssaop.OpRotateLeft8, ssaop.OpRotateLeft16, ssaop.OpRotateLeft32, ssaop.OpRotateLeft64:
		o = vRotl
	default:
		return 0, 0, 0, false
	}
	switch op {
	case ssaop.OpAdd8, ssaop.OpSub8, ssaop.OpMul8, ssaop.OpAnd8, ssaop.OpOr8, ssaop.OpXor8, ssaop.OpNeg8, ssaop.OpCom8, ssaop.OpRotateLeft8,
		ssaop.OpLsh8x8, ssaop.OpLsh8x16, ssaop.OpLsh8x32, ssaop.OpLsh8x64,
		ssaop.OpRsh8x8, ssaop.OpRsh8x16, ssaop.OpRsh8x32, ssaop.OpRsh8x64,
		ssaop.OpRsh8Ux8, ssaop.OpRsh8Ux16, ssaop.OpRsh8Ux32, ssaop.OpRsh8Ux64:
		es = 1
	case ssaop.OpAdd16, ssaop.OpSub16, ssaop.OpMul16, ssaop.OpAnd16, ssaop.OpOr16, ssaop.OpXor16, ssaop.OpNeg16, ssaop.OpCom16, ssaop.OpRotateLeft16,
		ssaop.OpLsh16x8, ssaop.OpLsh16x16, ssaop.OpLsh16x32, ssaop.OpLsh16x64,
		ssaop.OpRsh16x8, ssaop.OpRsh16x16, ssaop.OpRsh16x32, ssaop.OpRsh16x64,
		ssaop.OpRsh16Ux8, ssaop.OpRsh16Ux16, ssaop.OpRsh16Ux32, ssaop.OpRsh16Ux64:
		es = 2
	case ssaop.OpAdd32, ssaop.OpSub32, ssaop.OpMul32, ssaop.OpAnd32, ssaop.OpOr32, ssaop.OpXor32, ssaop.OpNeg32, ssaop.OpCom32, ssaop.OpRotateLeft32,
		ssaop.OpLsh32x8, ssaop.OpLsh32x16, ssaop.OpLsh32x32, ssaop.OpLsh32x64,
		ssaop.OpRsh32x8, ssaop.OpRsh32x16, ssaop.OpRsh32x32, ssaop.OpRsh32x64,
		ssaop.OpRsh32Ux8, ssaop.OpRsh32Ux16, ssaop.OpRsh32Ux32, ssaop.OpRsh32Ux64,
		ssaop.OpAdd32F, ssaop.OpSub32F, ssaop.OpMul32F, ssaop.OpDiv32F, ssaop.OpNeg32F, ssaop.OpSqrt32:
		es = 4
	default:
		es = 8
	}
	return o, es, cls, true
}

// minMaxCompare returns the class and size of the integer comparison op, and
// whether it is a less-or-equal rather than a less-than.
func minMaxCompare(op ssaop.Op) (cls lclass, es int64, ok bool) {
	switch op {
	case ssaop.OpLess8, ssaop.OpLeq8:
		return lSigned, 1, true
	case ssaop.OpLess16, ssaop.OpLeq16:
		return lSigned, 2, true
	case ssaop.OpLess32, ssaop.OpLeq32:
		return lSigned, 4, true
	case ssaop.OpLess64, ssaop.OpLeq64:
		return lSigned, 8, true
	case ssaop.OpLess8U, ssaop.OpLeq8U:
		return lUnsigned, 1, true
	case ssaop.OpLess16U, ssaop.OpLeq16U:
		return lUnsigned, 2, true
	case ssaop.OpLess32U, ssaop.OpLeq32U:
		return lUnsigned, 4, true
	case ssaop.OpLess64U, ssaop.OpLeq64U:
		return lUnsigned, 8, true
	}
	return 0, 0, false
}

// vecPure reports whether op computes its result from its arguments alone,
// without faulting, so that vectorize can compute it outside the loop.
func vecPure(op ssaop.Op) bool {
	switch op {
	case ssaop.OpAdd8, ssaop.OpAdd16, ssaop.OpAdd32, ssaop.OpAdd64,
		ssaop.OpSub8, ssaop.OpSub16, ssaop.OpSub32, ssaop.OpSub64,
		ssaop.OpMul8, ssaop.OpMul16, ssaop.OpMul32, ssaop.OpMul64,
		ssaop.OpAnd8, ssaop.OpAnd16, ssaop.OpAnd32, ssaop.OpAnd64, ssaop.OpAndB,
		ssaop.OpOr8, ssaop.OpOr16, ssaop.OpOr32, ssaop.OpOr64, ssaop.OpOrB,
		ssaop.OpXor8, ssaop.OpXor16, ssaop.OpXor32, ssaop.OpXor64,
		ssaop.OpNeg8, ssaop.OpNeg16, ssaop.OpNeg32, ssaop.OpNeg64,
		ssaop.OpCom8, ssaop.OpCom16, ssaop.OpCom32, ssaop.OpCom64, ssaop.OpNot,
		ssaop.OpLsh8x64, ssaop.OpLsh16x64, ssaop.OpLsh32x64, ssaop.OpLsh64x64,
		ssaop.OpRsh8x64, ssaop.OpRsh16x64, ssaop.OpRsh32x64, ssaop.OpRsh64x64,
		ssaop.OpRsh8Ux64, ssaop.OpRsh16Ux64, ssaop.OpRsh32Ux64, ssaop.OpRsh64Ux64,
		ssaop.OpSignExt8to16, ssaop.OpSignExt8to32, ssaop.OpSignExt8to64,
		ssaop.OpSignExt16to32, ssaop.OpSignExt16to64, ssaop.OpSignExt32to64,
		ssaop.OpZeroExt8to16, ssaop.OpZeroExt8to32, ssaop.OpZeroExt8to64,
		ssaop.OpZeroExt16to32, ssaop.OpZeroExt16to64, ssaop.OpZeroExt32to64,
		ssaop.OpTrunc16to8, ssaop.OpTrunc32to8, ssaop.OpTrunc32to16,
		ssaop.OpTrunc64to8, ssaop.OpTrunc64to16, ssaop.OpTrunc64to32,
		ssaop.OpAdd32F, ssaop.OpAdd64F, ssaop.OpSub32F, ssaop.OpSub64F,
		ssaop.OpMul32F, ssaop.OpMul64F, ssaop.OpDiv32F, ssaop.OpDiv64F,
		ssaop.OpNeg32F, ssaop.OpNeg64F,
		ssaop.OpOffPtr, ssaop.OpAddPtr, ssaop.OpPtrIndex, ssaop.OpCopy:
		return true
	}
	return false
}

func isVecConst(v *ssa.Value) bool {
	switch v.Op {
	case ssaop.OpConst8, ssaop.OpConst16, ssaop.OpConst32, ssaop.OpConst64,
		ssaop.OpConst32F, ssaop.OpConst64F, ssaop.OpConstBool, ssaop.OpConstNil:
		return true
	}
	return false
}

// intConst returns the value of the integer constant v.
func intConst(v *ssa.Value) (int64, bool) {
	switch v.Op {
	case ssaop.OpConst8, ssaop.OpConst16, ssaop.OpConst32, ssaop.OpConst64:
		return v.AuxInt, true
	}
	return 0, false
}

// affine is base + u + scale*i + c, where i is the loop's induction
// variable, base is a loop-invariant pointer (nil for an integer) and u is a
// loop-invariant integer (or nil).
type affine struct {
	base  *ssa.Value
	u     *ssa.Value
	scale int64
	c     int64
}

// A vecRed is a reduction: a header phi that each iteration combines with a
// lane value x by op, an associative and commutative integer operation.
type vecRed struct {
	phi  *ssa.Value
	back *ssa.Value // the phi's value on the back edge
	x    *ssa.Value
	op   vop // vAdd (also for sub), vXor, vAnd, vOr, vMin or vMax
	sub  bool
	cls  lclass
}

// A vecAccess is a load or a store of the loop.
type vecAccess struct {
	v    *ssa.Value
	addr affine
	mem  int // the number of the loop's stores that precede it
}

// A vecBound is a bounds check idx < len of the loop.
type vecBound struct {
	idx affine
	len *ssa.Value
}

// A vecJoin is a block of the loop that joins the arms of an if-form of a
// select: its phis select their argument from pred t if cond is true.
type vecJoin struct {
	cond *ssa.Value
	t    int
}

// rkind says how to compute a lane value.
type rkind uint8

const (
	rBroadcast rkind = iota // a loop-invariant scalar, in every lane
	rLoad                   // a load of consecutive elements
	rOp                     // op of the args
	rShift                  // op of args[0] and the shift count c
	rNeg                    // op of zero and args[0], where op is a subtraction
	rXorConst               // op of args[0] and c in every lane, where op is an integer xor
	rRotate                 // args[0] rotated left by c
)

type lrecipe struct {
	kind  rkind
	op    ssaop.Op
	nargs int
	args  [3]*ssa.Value
	c     int64
}

type vecLoop struct {
	f    *ssa.Func
	tgt  *vecTarget
	ln   *ssa.LoopNest
	loop *ssa.Loop
	h    *ssa.Block
	pos  src.XPos

	pe, pl int // indexes of h's preds from outside and inside the loop
	ind    *ssa.Value
	nxt    *ssa.Value
	i0     *ssa.Value
	max    *ssa.Value
	maxInc bool

	es     int64 // element size
	vf     int64 // lanes per vector
	memPhi *ssa.Value
	reds   []*vecRed
	stores []*ssa.Value // in program order
	loads  []*vecAccess
	acc    map[ssa.ID]*vecAccess
	bounds []vecBound
	nils   []*ssa.Value
	pairs  [][2]*vecAccess // accesses whose distance the vector loop checks
	joins  map[ssa.ID]vecJoin
	lanes  map[ssa.ID]*lrecipe
	uni    map[ssa.ID]bool
	seen   map[ssa.ID]bool
	uses   map[ssa.ID]int // uses in the loop
	redOf  map[ssa.ID]int
	body   []*ssa.Block
	why    string
}

func newVecLoop(f *ssa.Func, tgt *vecTarget, ln *ssa.LoopNest, l *ssa.Loop) *vecLoop {
	vl := &vecLoop{
		f:     f,
		tgt:   tgt,
		ln:    ln,
		loop:  l,
		h:     l.Header,
		pos:   l.Header.Pos,
		acc:   map[ssa.ID]*vecAccess{},
		joins: map[ssa.ID]vecJoin{},
		lanes: map[ssa.ID]*lrecipe{},
		uni:   map[ssa.ID]bool{},
		seen:  map[ssa.ID]bool{},
		uses:  map[ssa.ID]int{},
		redOf: map[ssa.ID]int{},
	}
	if c := l.Header.Controls[0]; c != nil && c.Pos.IsKnown() {
		vl.pos = c.Pos
	}
	return vl
}

func (vl *vecLoop) inLoop(b *ssa.Block) bool {
	return vl.ln.B2L[b.ID] == vl.loop
}

func (vl *vecLoop) fail(format string, args ...any) bool {
	if vl.why == "" {
		vl.why = fmt.Sprintf(format, args...)
	}
	return false
}

func (vl *vecLoop) describe() string {
	s := fmt.Sprintf("%d-byte elements, %d lanes", vl.es, vl.vf)
	for _, r := range vl.reds {
		s += ", " + vopNames[r.op] + " reduction"
	}
	if len(vl.stores) > 0 {
		s += fmt.Sprintf(", %d stores", len(vl.stores))
	}
	return s
}

// analyze reports why the loop can't be vectorized, or "" if it can.
func (vl *vecLoop) analyze(ivs []indVar) string {
	if !vl.check(ivs) {
		if vl.why == "" {
			vl.why = "unsupported"
		}
		return vl.why
	}
	return ""
}

func (vl *vecLoop) check(ivs []indVar) bool {
	h := vl.h
	if h.Kind != block.BlockIf || len(h.Preds) != 2 {
		return vl.fail("header is not a two-way branch with two predecessors")
	}
	var iv *indVar
	for i := range ivs {
		if ivs[i].ind.Block == h && len(ivs[i].entry.Preds) == 1 && ivs[i].entry.Preds[0].B == h {
			iv = &ivs[i]
			break
		}
	}
	if iv == nil {
		return vl.fail("no induction variable tested in the header")
	}
	if iv.step != 1 || iv.flags&(indVarDownward|indVarMinExc) != 0 {
		return vl.fail("induction variable doesn't count up by 1")
	}
	if iv.ind.Type.Size() != 8 || !iv.ind.Type.IsInteger() {
		return vl.fail("induction variable is not a 64-bit integer")
	}
	c := h.Controls[0]
	if c.Args[0] != iv.ind && c.Args[1] != iv.ind {
		return vl.fail("header doesn't test the induction variable")
	}
	vl.ind, vl.nxt, vl.max = iv.ind, iv.nxt, iv.max
	vl.maxInc = iv.flags&indVarMaxInc != 0
	vl.pe, vl.pl = -1, -1
	for i, e := range h.Preds {
		if vl.inLoop(e.B) {
			vl.pl = i
		} else {
			vl.pe = i
		}
	}
	if vl.pe < 0 || vl.pl < 0 || vl.ind.Args[vl.pl] != vl.nxt {
		return vl.fail("unexpected header predecessors")
	}
	vl.i0 = vl.ind.Args[vl.pe]
	exit := h.Succs[0].B
	if exit == iv.entry {
		exit = h.Succs[1].B
	}
	if vl.inLoop(exit) {
		return vl.fail("loop has more than one exit")
	}

	if !vl.walkBody(iv.entry) {
		return false
	}

	// Count the uses of values in the loop by other values of the loop.
	for _, b := range vl.blocks() {
		for _, v := range b.Values {
			for _, a := range v.Args {
				if vl.inLoop(a.Block) {
					vl.uses[a.ID]++
				}
			}
		}
		for _, c := range b.ControlValues() {
			vl.uses[c.ID]++
		}
	}

	// Header phis.
	for _, v := range h.Values {
		if v.Op != ssaop.OpPhi {
			continue
		}
		switch {
		case v == vl.ind:
		case v.Type.IsMemory():
			vl.memPhi = v
		default:
			if !vl.reduction(v) {
				return false
			}
		}
	}

	// The stores, in order.
	if vl.memPhi != nil {
		m := vl.memPhi.Args[vl.pl]
		for m != vl.memPhi {
			if !vl.inLoop(m.Block) || m.Op != ssaop.OpStore {
				return vl.fail("memory operation %v", m.Op)
			}
			vl.stores = append(vl.stores, m)
			m = m.Args[2]
		}
		for i, j := 0, len(vl.stores)-1; i < j; i, j = i+1, j-1 {
			vl.stores[i], vl.stores[j] = vl.stores[j], vl.stores[i]
		}
		for k, s := range vl.stores {
			vl.seen[s.ID] = true
			t := s.Aux.(*types.Type)
			if !vl.elem(t) {
				return false
			}
			a, ok := vl.access(s.Args[0], t)
			if !ok {
				return false
			}
			vl.acc[s.ID] = &vecAccess{v: s, addr: a, mem: k}
			if !vl.lane(s.Args[1]) {
				return false
			}
		}
	}
	for _, r := range vl.reds {
		if !vl.lane(r.x) {
			return false
		}
	}
	if vl.es == 0 {
		return vl.fail("no element accesses")
	}
	vl.vf = vl.tgt.width / vl.es

	// Everything in the loop must be accounted for.
	vl.seen[vl.ind.ID] = true
	vl.seen[vl.nxt.ID] = true
	vl.seen[h.Controls[0].ID] = true
	if vl.memPhi != nil {
		vl.seen[vl.memPhi.ID] = true
	}
	if !vl.uniform(vl.max) {
		return vl.fail("loop bound changes in the loop")
	}
	for _, b := range vl.blocks() {
		for _, v := range b.Values {
			if vl.seen[v.ID] || vl.uni[v.ID] || isVecConst(v) {
				continue
			}
			if _, ok := vl.lanes[v.ID]; ok {
				continue
			}
			if vl.uses[v.ID] == 0 && v.Uses == 0 && !v.Type.IsMemory() && !ssaop.OpcodeTable[v.Op].HasSideEffects &&
				!ssaop.OpcodeTable[v.Op].NilCheck {
				continue
			}
			return vl.fail("unexpected %v", v.LongString())
		}
	}

	return vl.alias()
}

// blocks returns the blocks of the loop: the header, then the body.
func (vl *vecLoop) blocks() []*ssa.Block {
	return append([]*ssa.Block{vl.h}, vl.body...)
}

// walkBody checks the body of the loop, from its entry block, and records
// its blocks, bounds checks and joins.
func (vl *vecLoop) walkBody(b *ssa.Block) bool {
	n := 0
	for _, x := range vl.f.Blocks {
		if vl.inLoop(x) {
			n++
		}
	}
	for b != vl.h {
		if !vl.inLoop(b) || len(vl.body) >= n {
			return vl.fail("unexpected control flow")
		}
		vl.body = append(vl.body, b)
		switch b.Kind {
		case block.BlockPlain:
			b = b.Succs[0].B
		case block.BlockIf:
			s0, s1 := b.Succs[0].B, b.Succs[1].B
			c := b.Controls[0]
			if s1.Kind == block.BlockExit && !vl.inLoop(s1) && c.Op == ssaop.OpIsInBounds {
				// A bounds check.
				if len(s0.Preds) != 1 {
					return vl.fail("unexpected control flow")
				}
				idx, ok := vl.intAffine(c.Args[0])
				if !ok || idx.scale != 1 && idx.scale != 0 || !vl.uniform(c.Args[1]) {
					return vl.fail("bounds check of %v", c.Args[0].LongString())
				}
				vl.bounds = append(vl.bounds, vecBound{idx, c.Args[1]})
				vl.seen[c.ID] = true
				vl.markIndex(c.Args[0])
				b = s0
				continue
			}
			// An if-form of a select: a triangle or a diamond whose arms
			// are blocks with no side effects that end in a join.
			arm := func(x *ssa.Block) *ssa.Block {
				if x.Kind != block.BlockPlain || len(x.Preds) != 1 || !vl.inLoop(x) {
					return nil
				}
				for _, v := range x.Values {
					if !vecPure(v.Op) && !isVecConst(v) {
						return nil
					}
				}
				return x.Succs[0].B
			}
			var j *ssa.Block
			switch {
			case arm(s0) == s1:
				j = s1
				vl.body = append(vl.body, s0)
			case arm(s1) == s0:
				j = s0
				vl.body = append(vl.body, s1)
			case arm(s0) != nil && arm(s0) == arm(s1):
				j = arm(s0)
				vl.body = append(vl.body, s0, s1)
			default:
				return vl.fail("unexpected control flow")
			}
			if len(j.Preds) != 2 || !vl.inLoop(j) {
				return vl.fail("unexpected control flow")
			}
			t := -1
			for i, e := range j.Preds {
				if e.B == b && e.I == 0 || e.B == s0 && s0 != j {
					t = i
				}
			}
			if t < 0 {
				return vl.fail("unexpected control flow")
			}
			vl.joins[j.ID] = vecJoin{cond: c, t: t}
			vl.seen[c.ID] = true
			b = j
		default:
			return vl.fail("unexpected control flow")
		}
	}
	if len(vl.body)+1 != n {
		return vl.fail("unexpected control flow")
	}
	if vl.body[len(vl.body)-1] != vl.h.Preds[vl.pl].B {
		return vl.fail("unexpected control flow")
	}
	return true
}

// markIndex marks the index arithmetic of v as seen.
func (vl *vecLoop) markIndex(v *ssa.Value) {
	if !vl.inLoop(v.Block) || v == vl.ind || vl.seen[v.ID] {
		return
	}
	vl.seen[v.ID] = true
	for _, a := range v.Args {
		vl.markIndex(a)
	}
}

// elem reports whether t is a type of the loop's elements.
func (vl *vecLoop) elem(t *types.Type) bool {
	if !t.IsInteger() && !t.IsFloat() || t.IsComplex() {
		return vl.fail("element type %v", t)
	}
	if vl.es == 0 {
		switch t.Size() {
		case 1, 2, 4, 8:
		default:
			return vl.fail("element type %v", t)
		}
		vl.es = t.Size()
	}
	if t.Size() != vl.es {
		return vl.fail("mixed element sizes")
	}
	return true
}

// uniform reports whether v has the same value in every iteration: whether
// it is defined outside the loop, or computed in the loop from such values
// by pure ops, or loaded in the header from memory the loop doesn't write.
func (vl *vecLoop) uniform(v *ssa.Value) bool {
	if !vl.inLoop(v.Block) {
		return true
	}
	if u, ok := vl.uni[v.ID]; ok {
		return u
	}
	vl.uni[v.ID] = false
	u := false
	switch {
	case isVecConst(v):
		u = true
	case v.Block == vl.h && (v.Op == ssaop.OpLoad || v.Op == ssaop.OpNilCheck):
		u = !vl.inLoop(v.Args[1].Block) && vl.uniform(v.Args[0])
	case vecPure(v.Op):
		u = true
		for _, a := range v.Args {
			if !vl.uniform(a) {
				u = false
				break
			}
		}
	}
	vl.uni[v.ID] = u
	return u
}

// intAffine returns x as an affine function of the induction variable.
func (vl *vecLoop) intAffine(x *ssa.Value) (affine, bool) {
	const lim = 1 << 32
	if x == vl.ind {
		return affine{scale: 1}, true
	}
	if c, ok := intConst(x); ok {
		return affine{c: c}, true
	}
	if x.Type.Size() != 8 || !x.Type.IsInteger() {
		return affine{}, false
	}
	if vl.uniform(x) {
		return affine{u: x}, true
	}
	switch x.Op {
	case ssaop.OpAdd64:
		a, ok := vl.intAffine(x.Args[0])
		b, ok2 := vl.intAffine(x.Args[1])
		if !ok || !ok2 || a.u != nil && b.u != nil {
			return affine{}, false
		}
		if a.u == nil {
			a.u = b.u
		}
		a.scale += b.scale
		a.c += b.c
		if a.c < -lim || a.c > lim || a.scale > lim {
			return affine{}, false
		}
		return a, true
	case ssaop.OpSub64:
		k, ok := intConst(x.Args[1])
		if !ok || k < -lim || k > lim {
			return affine{}, false
		}
		a, ok := vl.intAffine(x.Args[0])
		a.c -= k
		return a, ok
	case ssaop.OpLsh64x64, ssaop.OpMul64:
		k, ok := intConst(x.Args[1])
		y := x.Args[0]
		if !ok && x.Op == ssaop.OpMul64 {
			k, ok = intConst(x.Args[0])
			y = x.Args[1]
		}
		if !ok {
			return affine{}, false
		}
		if x.Op == ssaop.OpLsh64x64 {
			if k < 0 || k > 8 {
				return affine{}, false
			}
			k = 1 << k
		}
		if k <= 0 || k > 256 {
			return affine{}, false
		}
		a, ok := vl.intAffine(y)
		if !ok || a.u != nil || a.c < -lim || a.c > lim {
			return affine{}, false
		}
		a.scale *= k
		a.c *= k
		return a, true
	}
	return affine{}, false
}

// ptrAffine returns pointer p as an affine function of the induction
// variable.
func (vl *vecLoop) ptrAffine(p *ssa.Value) (affine, bool) {
	if vl.uniform(p) {
		return affine{base: p}, true
	}
	switch p.Op {
	case ssaop.OpAddPtr:
		a, ok := vl.ptrAffine(p.Args[0])
		b, ok2 := vl.intAffine(p.Args[1])
		if !ok || !ok2 || a.u != nil && b.u != nil {
			return affine{}, false
		}
		if a.u == nil {
			a.u = b.u
		}
		a.scale += b.scale
		a.c += b.c
		return a, true
	case ssaop.OpOffPtr:
		a, ok := vl.ptrAffine(p.Args[0])
		a.c += p.AuxInt
		return a, ok
	case ssaop.OpNilCheck:
		if !vl.uniform(p.Args[0]) {
			return affine{}, false
		}
		if !slices.Contains(vl.nils, p.Args[0]) {
			vl.nils = append(vl.nils, p.Args[0])
		}
		return affine{base: p.Args[0]}, true
	}
	return affine{}, false
}

// access checks the address p of a load or store of an element of type t.
func (vl *vecLoop) access(p *ssa.Value, t *types.Type) (affine, bool) {
	a, ok := vl.ptrAffine(p)
	if !ok || a.base == nil || a.scale != t.Size() {
		vl.fail("address %v", p.LongString())
		return affine{}, false
	}
	vl.markIndex(p)
	return a, true
}

// memIndex returns the number of stores of the loop that precede memory
// state m.
func (vl *vecLoop) memIndex(m *ssa.Value) (int, bool) {
	if !vl.inLoop(m.Block) {
		return 0, vl.memPhi == nil
	}
	if m == vl.memPhi {
		return 0, true
	}
	for k, s := range vl.stores {
		if s == m {
			return k + 1, true
		}
	}
	return 0, false
}

// reduction checks header phi v as a reduction.
func (vl *vecLoop) reduction(v *ssa.Value) bool {
	back := v.Args[vl.pl]
	if !v.Type.IsInteger() {
		if v.Type.IsFloat() {
			return vl.fail("floating-point reduction")
		}
		return vl.fail("loop-carried %v", v.Type)
	}
	if !vl.inLoop(back.Block) || vl.uses[back.ID] != 1 {
		return vl.fail("unexpected loop-carried value")
	}
	r := &vecRed{phi: v, back: back, cls: lInt}
	uses := 1
	if o, _, _, ok := laneOp(back.Op); ok && back.Type.Size() == v.Type.Size() {
		switch {
		case o == vSub && back.Args[0] == v:
			r.op, r.sub, r.x = vAdd, true, back.Args[1]
		case (o == vAdd || o == vAnd || o == vOr || o == vXor) && len(back.Args) == 2:
			r.op = o
			switch v {
			case back.Args[0]:
				r.x = back.Args[1]
			case back.Args[1]:
				r.x = back.Args[0]
			}
		}
	} else if p, q, o, cls, ok := vl.minMax(back); ok {
		r.op, r.cls, uses = o, cls, 2
		switch v {
		case p:
			r.x = q
		case q:
			r.x = p
		}
		vl.seen[vl.selectCond(back).ID] = true
	}
	if r.x == nil || r.x == v || vl.uses[v.ID] != uses {
		return vl.fail("unsupported loop-carried value")
	}
	if !vl.elem(v.Type) {
		return false
	}
	if vl.tgt.op(r.op, v.Type.Size(), r.cls) == ssaop.OpInvalid {
		return vl.fail("no vector %s for %v", vopNames[r.op], v.Type)
	}
	vl.seen[back.ID] = true
	vl.seen[v.ID] = true
	vl.redOf[v.ID] = len(vl.reds)
	vl.reds = append(vl.reds, r)
	return true
}

// selectCond returns the condition of select v, a CondSelect or a phi of a
// join, and the arguments it selects when it is true and when it is false.
func (vl *vecLoop) selectOf(v *ssa.Value) (cond, t, f *ssa.Value, ok bool) {
	switch v.Op {
	case ssaop.OpCondSelect:
		return v.Args[2], v.Args[0], v.Args[1], true
	case ssaop.OpPhi:
		if j, ok := vl.joins[v.Block.ID]; ok {
			return j.cond, v.Args[j.t], v.Args[1-j.t], true
		}
	}
	return nil, nil, nil, false
}

func (vl *vecLoop) selectCond(v *ssa.Value) *ssa.Value {
	c, _, _, _ := vl.selectOf(v)
	return c
}

// minMax matches v as the min or max of p and q.
func (vl *vecLoop) minMax(v *ssa.Value) (p, q *ssa.Value, o vop, cls lclass, ok bool) {
	c, t, f, ok := vl.selectOf(v)
	if !ok {
		return
	}
	cls, es, ok := minMaxCompare(c.Op)
	if !ok || v.Type.Size() != es || !v.Type.IsInteger() {
		return nil, nil, 0, 0, false
	}
	p, q = c.Args[0], c.Args[1]
	switch {
	case t == p && f == q:
		o = vMin // p < q ? p : q
	case t == q && f == p:
		o = vMax // p < q ? q : p
	default:
		return nil, nil, 0, 0, false
	}
	return p, q, o, cls, true
}

// lane checks that v can be computed lane by lane, and records how.
func (vl *vecLoop) lane(v *ssa.Value) bool {
	if _, ok := vl.lanes[v.ID]; ok {
		return true
	}
	r, ok := vl.recipe(v)
	if !ok {
		return false
	}
	vl.lanes[v.ID] = r
	return true
}

func (vl *vecLoop) recipe(v *ssa.Value) (*lrecipe, bool) {
	tgt := vl.tgt
	if !vl.elem(v.Type) {
		return nil, false
	}
	if vl.uniform(v) {
		return &lrecipe{kind: rBroadcast, args: [3]*ssa.Value{v}, nargs: 1}, true
	}
	if _, ok := vl.redOf[v.ID]; ok {
		return nil, vl.fail("reduction used as an element")
	}
	if v.Op == ssaop.OpLoad {
		a, ok := vl.access(v.Args[0], v.Type)
		if !ok {
			return nil, false
		}
		k, ok := vl.memIndex(v.Args[1])
		if !ok {
			return nil, vl.fail("load of unexpected memory")
		}
		la := &vecAccess{v: v, addr: a, mem: k}
		vl.acc[v.ID] = la
		vl.loads = append(vl.loads, la)
		return &lrecipe{kind: rLoad}, true
	}
	if p, q, o, cls, ok := vl.minMax(v); ok {
		vl.seen[vl.selectCond(v).ID] = true
		op := tgt.op(o, vl.es, cls)
		if op == ssaop.OpInvalid {
			return nil, vl.fail("no vector %s for %v", vopNames[o], v.Type)
		}
		if !vl.lane(p) || !vl.lane(q) {
			return nil, false
		}
		return &lrecipe{kind: rOp, op: op, nargs: 2, args: [3]*ssa.Value{p, q}}, true
	}
	o, es, cls, ok := laneOp(v.Op)
	if !ok {
		return nil, vl.fail("unsupported op %v", v.Op)
	}
	if es != vl.es {
		return nil, vl.fail("mixed element sizes")
	}
	r := &lrecipe{kind: rOp, nargs: len(v.Args)}
	copy(r.args[:], v.Args)
	switch o {
	case vRotl:
		k, ok := intConst(v.Args[1])
		if !ok {
			return nil, vl.fail("rotate by a variable")
		}
		k &= es*8 - 1
		if k == 0 || tgt.op(vShl, es, lInt) == ssaop.OpInvalid || tgt.op(vShr, es, lUnsigned) == ssaop.OpInvalid {
			return nil, vl.fail("no vector rotate for %v", v.Type)
		}
		r.kind, r.nargs, r.c, r.op = rRotate, 1, k, tgt.op(vOr, es, lInt)
	case vShl, vShr:
		k, ok := intConst(v.Args[1])
		if !ok {
			return nil, vl.fail("shift by a variable")
		}
		w := v.Args[1].Type.Size() * 8
		n := uint64(k)
		if w < 64 {
			n &= 1<<w - 1
		}
		if n == 0 || n >= uint64(es*8) {
			if o == vShl || cls == lUnsigned || n == 0 {
				return nil, vl.fail("shift by %d", n)
			}
			n = uint64(es*8 - 1)
		}
		r.kind, r.nargs, r.c = rShift, 1, int64(n)
	case vNeg:
		if cls == lFloat && tgt.fma && vl.fusable(v) {
			return nil, vl.fail("negated multiply-add")
		}
		if tgt.op(vNeg, es, cls) == ssaop.OpInvalid {
			if cls == lFloat {
				r.kind, r.op, r.c = rXorConst, tgt.op(vXor, es, lInt), -1<<(es*8-1)
			} else {
				r.kind, r.op = rNeg, tgt.op(vSub, es, lInt)
			}
		}
	case vNot:
		if tgt.op(vNot, es, cls) == ssaop.OpInvalid {
			r.kind, r.op, r.c = rXorConst, tgt.op(vXor, es, lInt), -1
		}
	case vAnd:
		// x &^ y is And(x, Com(y)).
		for i, a := range v.Args {
			if o, _, _, ok := laneOp(a.Op); ok && o == vNot && vl.inLoop(a.Block) && vl.uses[a.ID] == 1 &&
				!vl.uniform(a) && tgt.op(vAndNot, es, lInt) != ssaop.OpInvalid {
				vl.seen[a.ID] = true
				r.op = tgt.op(vAndNot, es, lInt)
				r.args[0], r.args[1] = v.Args[1-i], a.Args[0]
			}
		}
	case vAdd, vSub:
		if cls == lFloat && tgt.fmaVaries && (vl.isFMul(v.Args[0]) || vl.isFMul(v.Args[1])) && vl.f.UseFMA(v) {
			return nil, vl.fail("multiply-add that may be fused")
		}
		if cls == lFloat && tgt.fma && vl.f.UseFMA(v) {
			if vl.isFMul(v.Args[0]) && vl.isFMul(v.Args[1]) {
				return nil, vl.fail("ambiguous multiply-add")
			}
			for i, a := range v.Args {
				if !vl.isFMul(a) {
					continue
				}
				if o == vSub {
					return nil, vl.fail("multiply-subtract")
				}
				vl.seen[a.ID] = true
				r.op = tgt.op(vFMA, es, lFloat)
				r.nargs = 3
				r.args = [3]*ssa.Value{a.Args[0], a.Args[1], v.Args[1-i]}
			}
			for _, a := range v.Args {
				if a.Op == ssaop.OpNeg32F || a.Op == ssaop.OpNeg64F {
					return nil, vl.fail("negated multiply-add")
				}
			}
		}
	case vMul:
		if cls == lFloat && tgt.fma {
			for _, a := range v.Args {
				if a.Op == ssaop.OpNeg32F || a.Op == ssaop.OpNeg64F {
					return nil, vl.fail("negated multiply")
				}
			}
		}
	}
	if (r.kind == rOp || r.kind == rShift) && r.op == ssaop.OpInvalid {
		r.op = tgt.op(o, es, cls)
	}
	if r.op == ssaop.OpInvalid {
		return nil, vl.fail("no vector %s for %v", vopNames[o], v.Type)
	}
	for _, a := range r.args[:r.nargs] {
		if !vl.lane(a) {
			return nil, false
		}
	}
	return r, true
}

// isFMul reports whether v is a floating-point multiply the backend could
// fuse with an add of its result.
func (vl *vecLoop) isFMul(v *ssa.Value) bool {
	return v.Op == ssaop.OpMul32F || v.Op == ssaop.OpMul64F
}

// fusable reports whether float negation v takes or feeds a multiply.
func (vl *vecLoop) fusable(v *ssa.Value) bool {
	return vl.isFMul(v.Args[0])
}

// alias decides which pairs of accesses need a run-time distance check.
//
// Within a vector of iterations, the vector loop does all of an access's
// iterations before any of the next access's, rather than all of an
// iteration's accesses before any of the next iteration's. For accesses e
// and l of which at least one is a store, e before l in an iteration, at
// byte distance d = addr(l) - addr(e) in the same iteration, that changes
// the result only if some l of an earlier iteration overlaps the e of a later
// one in the same vector, that is, iff 0 < d < chunk, where chunk is the size
// of the vector in bytes.
func (vl *vecLoop) alias() bool {
	loads := vl.loads
	chunk := vl.tgt.width
	seen := map[[5]any]bool{}
	pair := func(e, l *vecAccess) bool {
		if e.addr.base == l.addr.base && e.addr.u == l.addr.u {
			if d := l.addr.c - e.addr.c; d > 0 && d < chunk {
				return vl.fail("loop-carried dependence")
			}
			return true
		}
		k := [5]any{e.addr.base, e.addr.u, l.addr.base, l.addr.u, l.addr.c - e.addr.c}
		if seen[k] {
			return true
		}
		seen[k] = true
		vl.pairs = append(vl.pairs, [2]*vecAccess{e, l})
		return true
	}
	for k, s := range vl.stores {
		sa := vl.acc[s.ID]
		for _, l := range loads {
			var ok bool
			if l.mem <= k {
				ok = pair(l, sa)
			} else {
				ok = pair(sa, l)
			}
			if !ok {
				return false
			}
		}
		for _, s2 := range vl.stores[k+1:] {
			if !pair(sa, vl.acc[s2.ID]) {
				return false
			}
		}
	}
	if len(vl.pairs) > 16 {
		return vl.fail("too many possible aliases")
	}
	return true
}

// vecGen generates the vector loop.
type vecGen struct {
	vl  *vecLoop
	f   *ssa.Func
	typ *ssa.Types

	g1, vp, vh, vb, vx, m *ssa.Block

	end    *ssa.Value // exclusive end of the scalar loop
	vecEnd *ssa.Value // end of the iterations the vector loop runs
	vi     *ssa.Value // the vector loop's induction variable
	vmem   *ssa.Value
	accs   [][]*ssa.Value

	scalars map[ssa.ID]*ssa.Value
	bcasts  map[ssa.ID]*ssa.Value
	lanesV  map[ssa.ID]*ssa.Value
	mems    map[ssa.ID]*ssa.Value
	bases   map[[2]*ssa.Value]*ssa.Value
	scaled  *ssa.Value

	k int64 // which of the vectors of an unrolled iteration the body works on
}

func (vl *vecLoop) transform() {
	f := vl.f
	g := &vecGen{
		vl:      vl,
		f:       f,
		typ:     &f.Config.Types,
		scalars: map[ssa.ID]*ssa.Value{},
		bcasts:  map[ssa.ID]*ssa.Value{},
		lanesV:  map[ssa.ID]*ssa.Value{},
		mems:    map[ssa.ID]*ssa.Value{},
		bases:   map[[2]*ssa.Value]*ssa.Value{},
	}
	g.gen()
}

func (g *vecGen) newBlock(kind block.BlockKind) *ssa.Block {
	b := g.f.NewBlock(kind)
	b.Pos = g.vl.pos
	return b
}

func (g *vecGen) c64(c int64) *ssa.Value {
	return g.f.ConstInt64(g.typ.Int64, c)
}

func (g *vecGen) gen() {
	vl, f, typ := g.vl, g.f, g.typ
	h := vl.h
	pos := vl.pos.WithNotStmt()
	tgt := vl.tgt
	step := vl.vf

	// Splice the checks in front of the loop, and a merge block between
	// them and the header.
	pre := h.Preds[vl.pe]
	g.g1 = g.newBlock(block.BlockIf)
	pre.B.Succs[pre.I] = ssa.Edge{B: g.g1, I: 0}
	g.g1.Preds = append(g.g1.Preds, ssa.Edge{B: pre.B, I: pre.I})
	g.m = g.newBlock(block.BlockPlain)
	h.Preds[vl.pe] = ssa.Edge{B: g.m, I: 0}
	g.m.Succs = append(g.m.Succs, ssa.Edge{B: h, I: vl.pe})
	f.InvalidateCFG()

	var fails []*ssa.Block

	// The trip count check.
	g1 := g.g1
	g.end = g.scalar(vl.max)
	if vl.maxInc {
		g.end = g1.NewValue2(pos, ssaop.OpAdd64, typ.Int64, g.end, g.c64(1))
	}
	i0 := vl.i0
	trip := g.end
	var cond *ssa.Value
	if c, ok := intConst(i0); ok && c == 0 {
		cond = g1.NewValue2(pos, ssaop.OpLeq64, typ.Bool, g.c64(step), trip)
	} else {
		trip = g1.NewValue2(pos, ssaop.OpSub64, typ.Int64, g.end, i0)
		cond = g1.NewValue2(pos, ssaop.OpAndB, typ.Bool,
			g1.NewValue2(pos, ssaop.OpLess64, typ.Bool, i0, g.end),
			g1.NewValue2(pos, ssaop.OpLeq64U, typ.Bool, g.c64(step), trip))
	}
	g1.SetControl(cond)
	g1.Likely = ssa.BranchLikely
	rem := g1.NewValue2(pos, ssaop.OpAnd64, typ.Int64, trip, g.c64(step-1))
	g.vecEnd = g1.NewValue2(pos, ssaop.OpSub64, typ.Int64, g.end, rem)
	last := g1
	fails = append(fails, g1)

	// The CPU feature check.
	if tgt.guard {
		g2 := g.newBlock(block.BlockIf)
		last.AddEdgeTo(g2)
		g2.SetControl(g2.NewValue0A(pos, ssaop.OpHasCPUFeature, typ.Bool, ir.Syms.X86HasAVX2))
		g2.Likely = ssa.BranchLikely
		last = g2
		fails = append(fails, g2)
	}

	// The run-time checks.
	if len(vl.nils)+len(vl.bounds)+len(vl.pairs) > 0 {
		g3 := g.newBlock(block.BlockIf)
		last.AddEdgeTo(g3)
		var conds []*ssa.Value
		for _, p := range vl.nils {
			conds = append(conds, g3.NewValue1(pos, ssaop.OpIsNonNil, typ.Bool, g.scalar(p)))
		}
		vlast := g3.NewValue2(pos, ssaop.OpSub64, typ.Int64, g.vecEnd, g.c64(1))
		for _, b := range vl.bounds {
			n := g.scalar(b.len)
			idx := func(i *ssa.Value) *ssa.Value {
				x := i
				if b.idx.u != nil {
					x = g3.NewValue2(pos, ssaop.OpAdd64, typ.Int64, x, g.scalar(b.idx.u))
				}
				if b.idx.c != 0 {
					x = g3.NewValue2(pos, ssaop.OpAdd64, typ.Int64, x, g.c64(b.idx.c))
				}
				return x
			}
			if b.idx.scale == 0 {
				conds = append(conds, g3.NewValue2(pos, ssaop.OpLess64U, typ.Bool, idx(g.c64(0)), n))
				continue
			}
			if c, ok := intConst(i0); !ok || b.idx.u != nil || c+b.idx.c < 0 {
				conds = append(conds, g3.NewValue2(pos, ssaop.OpLess64U, typ.Bool, idx(i0), n))
			}
			conds = append(conds, g3.NewValue2(pos, ssaop.OpLess64U, typ.Bool, idx(vlast), n))
		}
		for _, p := range vl.pairs {
			e, l := p[0].addr, p[1].addr
			d := g3.NewValue2(pos, ssaop.OpSubPtr, typ.Int64, g.basePtr(l), g.basePtr(e))
			d = g3.NewValue2(pos, ssaop.OpAdd64, typ.Int64, d, g.c64(l.c-e.c-1))
			conds = append(conds, g3.NewValue2(pos, ssaop.OpLeq64U, typ.Bool, g.c64(tgt.width-1), d))
		}
		c := conds[0]
		for _, x := range conds[1:] {
			c = g3.NewValue2(pos, ssaop.OpAndB, typ.Bool, c, x)
		}
		g3.SetControl(c)
		g3.Likely = ssa.BranchLikely
		last = g3
		fails = append(fails, g3)
	}

	// The vector loop. Loops that only reduce run several vectors per
	// iteration into separate sets of accumulators, which hides the latency
	// of the reduction ops, and then a loop of single vectors for the rest.
	uf := int64(1)
	if len(vl.reds) > 0 && vl.memPhi == nil {
		uf = tgt.unroll
	}
	g.vp = g.newBlock(block.BlockPlain)
	g.vh = g.newBlock(block.BlockIf)
	g.vb = g.newBlock(block.BlockPlain)
	g.vx = g.newBlock(block.BlockPlain)
	last.AddEdgeTo(g.vp)
	g.vp.AddEdgeTo(g.vh)
	g.vh.AddEdgeTo(g.vb)
	var vt, vt1 *ssa.Block
	if uf > 1 {
		vt = g.newBlock(block.BlockIf)
		vt1 = g.newBlock(block.BlockPlain)
		g.vh.AddEdgeTo(vt)
		vt.AddEdgeTo(vt1)
		vt.AddEdgeTo(g.vx)
		vt1.AddEdgeTo(vt)
		vt.Likely = ssa.BranchLikely
	} else {
		g.vh.AddEdgeTo(g.vx)
	}
	g.vb.AddEdgeTo(g.vh)
	g.vh.Likely = ssa.BranchLikely

	g.vi = g.vh.NewValue0(pos, ssaop.OpPhi, typ.Int64)
	if vl.memPhi != nil {
		g.vmem = g.vh.NewValue0(pos, ssaop.OpPhi, types.TypeMem)
	}
	vt0 := tgt.vt
	for _, r := range vl.reds {
		var init *ssa.Value
		switch r.op {
		case vAdd, vXor:
			init = f.ConstSIMD(vt0)
		default:
			init = g.broadcast(r.phi.Args[vl.pe])
		}
		var accs []*ssa.Value
		for range uf {
			phi := g.vh.NewValue0(pos, ssaop.OpPhi, vt0)
			phi.AddArg(init)
			accs = append(accs, phi)
		}
		g.accs = append(g.accs, accs)
	}
	if uf > 1 {
		left := g.vh.NewValue2(pos, ssaop.OpSub64, typ.Int64, g.vecEnd, g.vi)
		g.vh.SetControl(g.vh.NewValue2(pos, ssaop.OpLeq64U, typ.Bool, g.c64(step*uf), left))
	} else {
		g.vh.SetControl(g.vh.NewValue2(pos, ssaop.OpLess64, typ.Bool, g.vi, g.vecEnd))
	}

	// The body.
	var vmemBack *ssa.Value
	if vl.memPhi != nil {
		vmemBack = g.mem(vl.memPhi.Args[vl.pl])
	}
	for k := range uf {
		g.k = k
		clear(g.lanesV)
		for i, r := range vl.reds {
			acc := g.accs[i][k]
			acc.AddArg(g.reduce(r, acc))
		}
	}
	g.vi.AddArg2(vl.i0, g.vb.NewValue2(pos, ssaop.OpAdd64, typ.Int64, g.vi, g.c64(step*uf)))
	if vl.memPhi != nil {
		g.vmem.AddArg2(vl.memPhi.Args[vl.pe], vmemBack)
	}

	// The exit: reduce the accumulators.
	finals := make([]*ssa.Value, len(vl.reds))
	for i := range vl.reds {
		finals[i] = g.accs[i][0]
	}
	if uf > 1 {
		ti := vt.NewValue1(pos, ssaop.OpPhi, typ.Int64, g.vi)
		vt.SetControl(vt.NewValue2(pos, ssaop.OpLess64, typ.Bool, ti, g.vecEnd))
		g.vb, g.vi, g.scaled, g.k = vt1, ti, nil, 0
		clear(g.lanesV)
		for i, r := range vl.reds {
			phi := vt.NewValue1(pos, ssaop.OpPhi, vt0, finals[i])
			phi.AddArg(g.reduce(r, phi))
			finals[i] = phi
		}
		ti.AddArg(vt1.NewValue2(pos, ssaop.OpAdd64, typ.Int64, ti, g.c64(step)))
		for i, r := range vl.reds {
			for _, a := range g.accs[i][1:] {
				finals[i] = g.vx.NewValue2(pos, tgt.op(r.op, vl.es, r.cls), vt0, finals[i], a)
			}
		}
	}
	results := make([]*ssa.Value, len(vl.reds))
	for i, r := range vl.reds {
		s := g.hreduce(finals[i], r.op, r.cls, r.phi.Type)
		switch r.op {
		case vAdd:
			s = g.vx.NewValue2(pos, scalarOp(vAdd, vl.es), r.phi.Type, r.phi.Args[vl.pe], s)
		case vXor:
			s = g.vx.NewValue2(pos, scalarOp(vXor, vl.es), r.phi.Type, r.phi.Args[vl.pe], s)
		}
		results[i] = s
	}
	vmem := g.vmem
	if tgt.amd64 && vl.memPhi != nil {
		// Clean the upper halves of the vector registers, so the scalar
		// code that follows doesn't run with a false dependency on them.
		// It gets a block of its own so it comes after any vector values
		// of the exit.
		vz := g.newBlock(block.BlockPlain)
		g.vx.AddEdgeTo(vz)
		vmem = vz.NewValue1(pos, ssaop.OpAMD64VZEROUPPER, types.TypeMem, vmem)
		vz.AddEdgeTo(g.m)
	} else {
		g.vx.AddEdgeTo(g.m)
	}
	for _, b := range fails {
		b.AddEdgeTo(g.m)
	}

	// The merge: the scalar loop continues where the vector loop stopped,
	// or starts over if it didn't run.
	merge := func(t *types.Type, init, vec *ssa.Value) *ssa.Value {
		phi := g.m.NewValue0(pos, ssaop.OpPhi, t)
		phi.AddArg(vec)
		for range fails {
			phi.AddArg(init)
		}
		return phi
	}
	vl.ind.SetArg(vl.pe, merge(vl.ind.Type, vl.i0, g.vecEnd))
	if vl.memPhi != nil {
		vl.memPhi.SetArg(vl.pe, merge(types.TypeMem, vl.memPhi.Args[vl.pe], vmem))
	}
	for i, r := range vl.reds {
		r.phi.SetArg(vl.pe, merge(r.phi.Type, r.phi.Args[vl.pe], results[i]))
	}
	f.InvalidateCFG()
}

// reduce returns acc combined with the next vector of r's values.
func (g *vecGen) reduce(r *vecRed, acc *ssa.Value) *ssa.Value {
	vl := g.vl
	op := vl.tgt.op(r.op, vl.es, r.cls)
	if r.sub {
		op = vl.tgt.op(vSub, vl.es, lInt)
	}
	return g.vb.NewValue2(r.back.Pos.WithNotStmt(), op, vl.tgt.vt, acc, g.lane(r.x))
}

// scalarOp returns the generic op for o on es-byte integers.
func scalarOp(o vop, es int64) ssaop.Op {
	i := bits.Len64(uint64(es)) - 1
	switch o {
	case vAdd:
		return []ssaop.Op{ssaop.OpAdd8, ssaop.OpAdd16, ssaop.OpAdd32, ssaop.OpAdd64}[i]
	case vXor:
		return []ssaop.Op{ssaop.OpXor8, ssaop.OpXor16, ssaop.OpXor32, ssaop.OpXor64}[i]
	}
	panic("unreachable")
}

// scalar returns the value of uniform v outside the loop.
func (g *vecGen) scalar(v *ssa.Value) *ssa.Value {
	if !g.vl.inLoop(v.Block) {
		return v
	}
	if s := g.scalars[v.ID]; s != nil {
		return s
	}
	s := g.g1.NewValue0IA(v.Pos.WithNotStmt(), v.Op, v.Type, v.AuxInt, v.Aux)
	for _, a := range v.Args {
		s.AddArg(g.scalar(a))
	}
	g.scalars[v.ID] = s
	return s
}

// basePtr returns base+u of an address.
func (g *vecGen) basePtr(a affine) *ssa.Value {
	k := [2]*ssa.Value{a.base, a.u}
	if p := g.bases[k]; p != nil {
		return p
	}
	p := g.scalar(a.base)
	if a.u != nil {
		p = g.g1.NewValue2(g.vl.pos.WithNotStmt(), ssaop.OpAddPtr, p.Type, p, g.scalar(a.u))
	}
	g.bases[k] = p
	return p
}

// elemPtr returns the address of the k'th vector of an access.
func (g *vecGen) elemPtr(a affine, pt *types.Type, k int64, pos src.XPos) *ssa.Value {
	vl := g.vl
	if g.scaled == nil {
		g.scaled = g.vi
		if vl.es > 1 {
			g.scaled = g.vb.NewValue2(pos, ssaop.OpLsh64x64, g.typ.Int64, g.vi,
				g.f.ConstInt64(g.typ.UInt64, int64(bits.TrailingZeros64(uint64(vl.es)))))
		}
	}
	p := g.vb.NewValue2(pos, ssaop.OpAddPtr, pt, g.basePtr(a), g.scaled)
	if off := a.c + k*vl.tgt.width; off != 0 {
		p = g.vb.NewValue1I(pos, ssaop.OpOffPtr, pt, off, p)
	}
	return p
}

// broadcast returns a vector with uniform v in every lane.
func (g *vecGen) broadcast(v *ssa.Value) *ssa.Value {
	if b := g.bcasts[v.ID]; b != nil {
		return b
	}
	vl := g.vl
	s := g.scalar(v)
	pos := v.Pos.WithNotStmt()
	es := vl.es
	flt := v.Type.IsFloat()
	var set, bc ssaop.Op
	switch {
	case es == 1:
		set = ssaop.OpSetElemInt8x16
		bc = ssaop.Opbroadcast1To16Int8x16
		if vl.tgt.amd64 {
			bc = ssaop.Opbroadcast1To32Int8x16
		}
	case es == 2:
		set = ssaop.OpSetElemInt16x8
		bc = ssaop.Opbroadcast1To8Int16x8
		if vl.tgt.amd64 {
			bc = ssaop.Opbroadcast1To16Int16x8
		}
	case es == 4 && flt:
		set = ssaop.OpSetElemFloat32x4
		bc = ssaop.Opbroadcast1To4Float32x4
		if vl.tgt.amd64 {
			bc = ssaop.Opbroadcast1To8Float32x4
		}
	case es == 4:
		set = ssaop.OpSetElemInt32x4
		bc = ssaop.Opbroadcast1To4Int32x4
		if vl.tgt.amd64 {
			bc = ssaop.Opbroadcast1To8Int32x4
		}
	case flt:
		set = ssaop.OpSetElemFloat64x2
		bc = ssaop.Opbroadcast1To2Float64x2
		if vl.tgt.amd64 {
			bc = ssaop.Opbroadcast1To4Float64x2
		}
	default:
		set = ssaop.OpSetElemInt64x2
		bc = ssaop.Opbroadcast1To2Int64x2
		if vl.tgt.amd64 {
			bc = ssaop.Opbroadcast1To4Int64x2
		}
	}
	x := g.vp.NewValue2I(pos, set, types.TypeVec128, 0, g.f.ConstSIMD(types.TypeVec128), s)
	b := g.vp.NewValue1(pos, bc, vl.tgt.vt, x)
	g.bcasts[v.ID] = b
	return b
}

// constVec returns a vector with integer c in every lane.
func (g *vecGen) constVec(c int64) *ssa.Value {
	var k *ssa.Value
	switch g.vl.es {
	case 1:
		k = g.f.ConstInt8(g.typ.Int8, int8(c))
	case 2:
		k = g.f.ConstInt16(g.typ.Int16, int16(c))
	case 4:
		k = g.f.ConstInt32(g.typ.Int32, int32(c))
	default:
		k = g.f.ConstInt64(g.typ.Int64, c)
	}
	return g.broadcast(k)
}

// lane returns the vector of lane value v.
func (g *vecGen) lane(v *ssa.Value) *ssa.Value {
	if x := g.lanesV[v.ID]; x != nil {
		return x
	}
	vl := g.vl
	r := vl.lanes[v.ID]
	vt := vl.tgt.vt
	pos := v.Pos.WithNotStmt()
	var x *ssa.Value
	switch r.kind {
	case rBroadcast:
		x = g.broadcast(r.args[0])
	case rLoad:
		a := vl.acc[v.ID]
		x = g.vb.NewValue2(pos, ssaop.OpLoad, vt, g.elemPtr(a.addr, v.Args[0].Type, g.k, pos), g.mem(v.Args[1]))
	case rOp:
		x = g.vb.NewValue0(pos, r.op, vt)
		for _, a := range r.args[:r.nargs] {
			x.AddArg(g.lane(a))
		}
	case rRotate:
		y := g.lane(r.args[0])
		l := g.vb.NewValue2(pos, vl.tgt.op(vShl, vl.es, lInt), vt, y, g.f.ConstInt64(g.typ.UInt64, r.c))
		rr := g.vb.NewValue2(pos, vl.tgt.op(vShr, vl.es, lUnsigned), vt, y, g.f.ConstInt64(g.typ.UInt64, vl.es*8-r.c))
		x = g.vb.NewValue2(pos, r.op, vt, l, rr)
	case rShift:
		x = g.vb.NewValue2(pos, r.op, vt, g.lane(r.args[0]), g.f.ConstInt64(g.typ.UInt64, r.c))
	case rNeg:
		x = g.vb.NewValue2(pos, r.op, vt, g.f.ConstSIMD(vt), g.lane(r.args[0]))
	case rXorConst:
		x = g.vb.NewValue2(pos, r.op, vt, g.lane(r.args[0]), g.constVec(r.c))
	}
	g.lanesV[v.ID] = x
	return x
}

// mem returns the memory state of the vector loop that corresponds to
// memory state m of the scalar loop.
func (g *vecGen) mem(m *ssa.Value) *ssa.Value {
	vl := g.vl
	if !vl.inLoop(m.Block) {
		return m
	}
	if m == vl.memPhi {
		return g.vmem
	}
	if x := g.mems[m.ID]; x != nil {
		return x
	}
	prev := g.mem(m.Args[2])
	pos := m.Pos.WithNotStmt()
	a := vl.acc[m.ID]
	x := g.vb.NewValue3A(pos, ssaop.OpStore, types.TypeMem, vl.tgt.vt, g.elemPtr(a.addr, m.Args[0].Type, g.k, pos), g.lane(m.Args[1]), prev)
	g.mems[m.ID] = x
	return x
}

// hreduce returns the scalar of type t that combines the lanes of vector v
// with o.
func (g *vecGen) hreduce(v *ssa.Value, o vop, cls lclass, t *types.Type) *ssa.Value {
	vl := g.vl
	b := g.vx
	pos := vl.pos.WithNotStmt()
	es := vl.es
	v128 := types.TypeVec128
	op128 := func(x, y *ssa.Value) *ssa.Value {
		var op ssaop.Op
		if vl.tgt.amd64 {
			c := cls
			if o != vMin && o != vMax {
				c = lInt
			}
			op = vecOpsAMD64x128[vecKey{o, es, c}]
		} else {
			op = vl.tgt.op(o, es, cls)
		}
		return b.NewValue2(pos, op, v128, x, y)
	}
	signed := t.IsSigned()
	elemOp := [4][2]ssaop.Op{
		{ssaop.OpElemUint8x16, ssaop.OpElemInt8x16},
		{ssaop.OpElemUint16x8, ssaop.OpElemInt16x8},
		{ssaop.OpElemUint32x4, ssaop.OpElemInt32x4},
		{ssaop.OpElemUint64x2, ssaop.OpElemInt64x2},
	}[bits.Len64(uint64(es))-1][b2i(signed)]
	if vl.tgt.amd64 {
		lo := b.NewValue1(pos, ssaop.OpLoInt8x32, v128, v)
		hi := b.NewValue1(pos, ssaop.OpHiInt8x32, v128, v)
		v = op128(lo, hi)
	} else if es <= 4 && (o == vAdd || o == vMin || o == vMax) {
		var red ssaop.Op
		i := bits.Len64(uint64(es)) - 1
		switch {
		case o == vAdd:
			red = [3]ssaop.Op{ssaop.OpreduceSumInt8x16, ssaop.OpreduceSumInt16x8, ssaop.OpreduceSumInt32x4}[i]
		case o == vMin && cls == lSigned:
			red = [3]ssaop.Op{ssaop.OpreduceMinInt8x16, ssaop.OpreduceMinInt16x8, ssaop.OpreduceMinInt32x4}[i]
		case o == vMin:
			red = [3]ssaop.Op{ssaop.OpreduceMinUint8x16, ssaop.OpreduceMinUint16x8, ssaop.OpreduceMinUint32x4}[i]
		case cls == lSigned:
			red = [3]ssaop.Op{ssaop.OpreduceMaxInt8x16, ssaop.OpreduceMaxInt16x8, ssaop.OpreduceMaxInt32x4}[i]
		default:
			red = [3]ssaop.Op{ssaop.OpreduceMaxUint8x16, ssaop.OpreduceMaxUint16x8, ssaop.OpreduceMaxUint32x4}[i]
		}
		return b.NewValue1I(pos, elemOp, t, 0, b.NewValue1(pos, red, v128, v))
	}
	v = op128(v, b.NewValue2(pos, ssaop.OpInterleaveHiInt64x2, v128, v, v))
	for sh := int64(32); sh >= es*8; sh /= 2 {
		v = op128(v, b.NewValue2(pos, ssaop.OpShiftAllRightUint64x2, v128, v, g.f.ConstInt64(g.typ.UInt64, sh)))
	}
	return b.NewValue1I(pos, elemOp, t, 0, v)
}

func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}
