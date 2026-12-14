// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package inline

import (
	"cmd/compile/internal/ir"
	"cmd/compile/internal/pgoir"
	"cmd/compile/internal/typecheck"
)

// SpecializeCost returns the cost of fn's body, regardless of the
// inlining budget, and whether calls to fn can be inlined at any cost
// (see InlineCallAnyCost).
func SpecializeCost(fn *ir.Func, profile *pgoir.Profile) (int32, bool) {
	if fn.Pragma != 0 || fn.ClosureParent != nil || fn.Typecheck() == 0 || InlineImpossible(fn) != "" {
		return 0, false
	}
	if ir.Any(fn, func(n ir.Node) bool { return n.Op() == ir.ORECOVER }) {
		return 0, false
	}
	const budget = 1 << 30
	v := hairyVisitor{
		curFunc:       fn,
		isBigFunc:     IsBigFunc(fn),
		budget:        budget,
		maxBudget:     budget,
		extraCallCost: inlineExtraCallCost,
		profile:       profile,
	}
	if v.tooHairy(fn) {
		return 0, false
	}
	return budget - v.budget, true
}

// ClosureOrigin returns a key shared by the copies of the function
// literal fn that inlining makes, or nil.
var ClosureOrigin = func(fn *ir.Func) any { return nil }

// standIns holds the stand-ins of InlineCallAnyCost.
var standIns map[*ir.Func]*ir.Func

// InlineCallAnyCost inlines call, a call from callerfn to fn, whatever
// fn's cost. SpecializeCost must have accepted fn.
func InlineCallAnyCost(callerfn *ir.Func, call *ir.CallExpr, fn *ir.Func, profile *pgoir.Profile) *ir.InlinedCallExpr {
	typecheck.AssertFixedCall(call)
	precursor := fn
	if fn.Inl == nil {
		// fn stays not inlinable, for its callers here and in its
		// export data. DWARF describes the inlined fn from its
		// declarations before inlining, which InlineCall reads into
		// fn.Inl: give them to a stand-in for fn.
		precursor = standIns[fn]
		if precursor == nil {
			precursor = ir.NewFunc(fn.Pos(), fn.Nname.Pos(), fn.Sym(), fn.Type())
			precursor.Marks = fn.Marks
			precursor.Endlineno = fn.Endlineno
			precursor.Inl = &ir.Inline{}
			if standIns == nil {
				standIns = make(map[*ir.Func]*ir.Func)
			}
			standIns[fn] = precursor
		}
		fn.Inl = precursor.Inl
		defer func() { fn.Inl = nil }()
	}
	inlIndex := addInlTree(call, fn)
	res := InlineCall(callerfn, call, fn, inlIndex, profile)
	notePrecursor(callerfn, precursor)
	return res
}
