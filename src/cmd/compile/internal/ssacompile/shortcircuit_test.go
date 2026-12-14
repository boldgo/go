// Copyright 2016 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssacompile

import (
	"testing"

	"cmd/compile/internal/ssa/ssaop"
	"cmd/compile/internal/types"
)

func TestShortCircuit(t *testing.T) {
	c := testConfig(t)

	fun := c.Fun("entry",
		Bloc("entry",
			Valu("mem", ssaop.OpInitMem, types.TypeMem, 0, nil),
			Valu("arg1", ssaop.OpArg, c.config.Types.Int64, 0, nil),
			Valu("arg2", ssaop.OpArg, c.config.Types.Int64, 0, nil),
			Valu("arg3", ssaop.OpArg, c.config.Types.Int64, 0, nil),
			Goto("b1")),
		Bloc("b1",
			Valu("cmp1", ssaop.OpLess64, c.config.Types.Bool, 0, nil, "arg1", "arg2"),
			If("cmp1", "b2", "b3")),
		Bloc("b2",
			Valu("cmp2", ssaop.OpLess64, c.config.Types.Bool, 0, nil, "arg2", "arg3"),
			Goto("b3")),
		Bloc("b3",
			Valu("phi2", ssaop.OpPhi, c.config.Types.Bool, 0, nil, "cmp1", "cmp2"),
			If("phi2", "b4", "b5")),
		Bloc("b4",
			Valu("cmp3", ssaop.OpLess64, c.config.Types.Bool, 0, nil, "arg3", "arg1"),
			Goto("b5")),
		Bloc("b5",
			Valu("phi3", ssaop.OpPhi, c.config.Types.Bool, 0, nil, "phi2", "cmp3"),
			If("phi3", "b6", "b7")),
		Bloc("b6",
			Exit("mem")),
		Bloc("b7",
			Exit("mem")))

	CheckFunc(fun.f)
	shortcircuit(fun.f)
	CheckFunc(fun.f)

	for _, b := range fun.f.Blocks {
		for _, v := range b.Values {
			if v.Op == ssaop.OpPhi {
				t.Errorf("phi %s remains", v)
			}
		}
	}
}

// TestShortCircuitConstCmp checks that when an If compares a phi of
// constants with a constant, as cmp.Compare(x, y) < 0 does once inlined,
// each pred jumps straight to the successor its constant selects.
func TestShortCircuitConstCmp(t *testing.T) {
	for _, tc := range []struct {
		name     string
		op       ssaop.Op
		constArg int // the comparison's constant argument
		k        int64
		not      bool // the If tests the negated comparison
		want     [3]string
	}{
		{"phi<0", ssaop.OpLess64, 1, 0, false, [3]string{"t", "u", "u"}},
		{"0<u phi", ssaop.OpLess64U, 0, 0, false, [3]string{"t", "t", "u"}},
		{"!(phi==0)", ssaop.OpEq64, 1, 0, true, [3]string{"t", "t", "u"}},
		{"1<=phi", ssaop.OpLeq64, 0, 1, false, [3]string{"u", "t", "u"}},
		{"phi<=u 1", ssaop.OpLeq64U, 1, 1, false, [3]string{"u", "t", "t"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := testConfig(t)
			i64 := c.config.Types.Int64
			args := []string{"phi", "k"}
			if tc.constArg == 0 {
				args = []string{"k", "phi"}
			}
			mvals := []any{
				Valu("phi", ssaop.OpPhi, i64, 0, nil, "m1", "p1", "z"),
				Valu("cmp", tc.op, c.config.Types.Bool, 0, nil, args...),
				If("cmp", "t", "u"),
			}
			if tc.not {
				mvals[2] = Valu("not", ssaop.OpNot, c.config.Types.Bool, 0, nil, "cmp")
				mvals = append(mvals, If("not", "t", "u"))
			}
			fun := c.Fun("entry",
				Bloc("entry",
					Valu("mem", ssaop.OpInitMem, types.TypeMem, 0, nil),
					Valu("x", ssaop.OpArg, i64, 0, nil),
					Valu("y", ssaop.OpArg, i64, 0, nil),
					Valu("m1", ssaop.OpConst64, i64, -1, nil),
					Valu("p1", ssaop.OpConst64, i64, 1, nil),
					Valu("z", ssaop.OpConst64, i64, 0, nil),
					Valu("k", ssaop.OpConst64, i64, tc.k, nil),
					Goto("b0")),
				Bloc("b0",
					Valu("lt", ssaop.OpLess64, c.config.Types.Bool, 0, nil, "x", "y"),
					If("lt", "bm", "b1")),
				Bloc("b1",
					Valu("gt", ssaop.OpLess64, c.config.Types.Bool, 0, nil, "y", "x"),
					If("gt", "bp", "bz")),
				Bloc("bm", Goto("m")),
				Bloc("bp", Goto("m")),
				Bloc("bz", Goto("m")),
				Bloc("m", mvals...),
				Bloc("t", Exit("mem")),
				Bloc("u", Exit("mem")))
			CheckFunc(fun.f)
			for i, p := range []string{"bm", "bp", "bz"} {
				if got := fun.blocks["m"].Preds[i].B; got != fun.blocks[p] {
					t.Fatalf("pred %d of m is %v, want %s", i, got, p)
				}
			}
			// Call shortcircuitBlock alone: the pass also fuses the
			// preds into their successors.
			m := fun.blocks["m"]
			for shortcircuitBlock(m) {
			}
			CheckFunc(fun.f)

			// The last pred may stay: once the phi has a single
			// argument, m's control is a constant for later passes.
			stay := 0
			for i, p := range []string{"bm", "bp", "bz"} {
				got := fun.blocks[p].Succs[0].B
				if got == m {
					stay++
					continue
				}
				if want := fun.blocks[tc.want[i]]; got != want {
					t.Errorf("%s goes to %v, want %s", p, got, tc.want[i])
				}
			}
			if stay > 1 || len(m.Preds) != stay {
				t.Errorf("m keeps %d preds, %d of them from bm, bp and bz", len(m.Preds), stay)
			}
		})
	}
}
