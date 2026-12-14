// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build goexperiment.regabiargs && !wasm.stackswitch

package abi

const (
	// See abi_generic.go and ResultRegsOnly.

	// Wasm globals RET0 through RET7.
	IntArgRegs = 8

	FloatArgRegs = 0

	EffectiveFloatRegSize = 0
)
