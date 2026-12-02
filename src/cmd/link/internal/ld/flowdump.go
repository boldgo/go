// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"fmt"
	"os"
	"strings"

	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
)

// flowDump prints the flow summaries of the reachable functions and the
// init functions whose names contain pat, and totals over all of them.
func (ctxt *Link) flowDump(pat string) {
	ldr := ctxt.loader
	var funcs, with, bytes, ops, bad int
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		if !ldr.SymType(s).IsText() || !ldr.AttrReachable(s) && !isInitFunc(ldr.SymName(s)) {
			continue
		}
		funcs++
		fs := ldr.FlowSym(s)
		if fs == 0 {
			continue
		}
		with++
		data := ldr.Data(fs)
		bytes += len(data)
		sum, err := flowsum.Decode(data)
		if err != nil {
			bad++
			fmt.Fprintf(os.Stderr, "flow %s: %v\n", ldr.SymName(s), err)
			continue
		}
		ops += len(sum.Ops)
		name := ldr.SymName(s)
		if pat == "*" || !strings.Contains(name, pat) {
			continue
		}
		relocs := ldr.Relocs(fs)
		sym := func(i int64) string {
			if i < 0 || int(i) >= relocs.Count() {
				return fmt.Sprintf("sym%d?", i)
			}
			return ldr.SymName(relocs.At(int(i)).Sym())
		}
		fmt.Printf("flow %s: %d params, %d closure vars, %d nodes, %d ops\n", name, sum.NParam, sum.NClosure, sum.NNodes, len(sum.Ops))
		for _, op := range sum.Ops {
			fmt.Printf("\t%s\n", sum.Format(op, sym))
		}
	}
	fmt.Printf("flow: %d reachable functions, %d with summaries (%d bytes, %d ops), %d malformed\n", funcs, with, bytes, ops, bad)
}
