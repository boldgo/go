// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"strings"

	"cmd/link/internal/loader"
)

// Reflection's API, as code outside the reflect packages calls it.
//
// Outside reflect and internal/reflectlite the summaries track a
// reflect.Value as a handle, and a call of reflect's API, inlined or not,
// as a call of that function. Inside them a Value is reflection's own
// memory, which the summaries do not follow, so such a call is not bound
// to the callee's summary: what its args refer to reaches R, and its
// results are R's.

// reflFn reports whether fn is a function of reflect or
// internal/reflectlite.
func (s *flowSolver) reflFn(fn loader.Sym) bool {
	p := symPkg(s.ldr.SymName(fn))
	return p == "reflect" || p == "internal/reflectlite"
}

// reflCall models the call at site c, from outside the reflect packages,
// of fn, a function of reflect. recv, if not -1, is the receiver of a
// method value or an interface call.
func (s *flowSolver) reflCall(c int32, fn loader.Sym, recv int32) {
	key := [3]int32{c, int32(fn), recv}
	if _, ok := s.bound[key]; ok {
		return
	}
	s.bound[key] = struct{}{}
	call := s.calls[c]
	if recv >= 0 {
		s.edge(recv, s.R)
	}
	for _, a := range call.args {
		if a >= 0 {
			s.edge(a, s.R)
		}
	}
	for _, r := range call.results {
		if r >= 0 {
			s.addLabel(r, s.rl)
		}
	}
}

// reflKey reports whether the field key k is a struct type of the reflect
// packages: reflect's code fills its fields (a Method's Func, a
// StructField's Type) in ways the summaries do not follow, and reads them
// (a SelectCase's values), so they are R's both ways.
func (s *flowSolver) reflKey(k int32) bool {
	name := s.nameStr[k]
	return strings.HasPrefix(name, "reflect.") || strings.HasPrefix(name, "internal/reflectlite.")
}

// reflInit puts the types of reflect.Type's dynamic values in R: the
// Types reflect's API gives are R's, and their methods are called through
// the interface.
func (s *flowSolver) reflInit() {
	for _, name := range []string{"type:*reflect.rtype", "type:internal/reflectlite.rtype"} {
		if t := s.ldr.Lookup(name, 0); t != 0 {
			s.addLabel(s.R, s.label(flabel{kind: lType, sym: t}))
		}
	}
}
