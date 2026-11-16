// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// Opaque values: an initializer may compute values from what the program
// finds at startup, the time and the environment. Arithmetic, conversions
// and stores may handle such a value; any other use stops the census. A
// package whose state holds one keeps its initializer, and the rest of
// its state is as the initializer leaves it at startup too.

import (
	"go/token"

	"golang.org/x/tools/go/ssa"
)

type opaque struct{ what string }

// opaqueUse checks a use of o by instr.
func opaqueUse(instr ssa.Instruction, o opaque) {
	switch in := instr.(type) {
	case *ssa.BinOp:
		switch in.Op {
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM, token.AND, token.OR, token.XOR, token.SHL, token.SHR, token.AND_NOT:
			return
		}
	case *ssa.UnOp:
		if in.Op == token.SUB || in.Op == token.XOR {
			return
		}
	case *ssa.Convert, *ssa.ChangeType, *ssa.Store, *ssa.Extract:
		return
	}
	abortf("uses %s", o.what)
}

func init() {
	clock := opaque{"the time"}
	env := opaque{"the environment"}
	externals["time.runtimeNano"] = func(fr *frame, args []value) value { return clock }
	externals["time.Now"] = func(fr *frame, args []value) value {
		local := fr.i.prog.ImportedPackage("time").Var("Local")
		cell := fr.i.globals[local]
		rcell(cell)
		return structure{clock, clock, *cell}
	}
	externals["syscall.runtime_envs"] = func(fr *frame, args []value) value { return env }
	externals["os.runtime_args"] = func(fr *frame, args []value) value { return env }
}
