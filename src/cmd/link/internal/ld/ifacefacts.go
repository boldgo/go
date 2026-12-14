// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"bytes"
	"cmd/internal/objabi"
	"cmd/link/internal/loader"
	"os"
	"slices"
	"strings"
)

// An ifaceCall is a method of an interface type that the program calls.
type ifaceCall struct {
	iface loader.Sym
	name  string
}

// writeIfaceFacts writes the interface facts of the program: for each
// interface method the program calls that at least one and at most
// objabi.IfaceFactsMaxImpls types the program converts to interfaces
// implement, one line of tab-separated fields: the interface's type
// symbol, the method name, then the type symbol and method symbol of each
// implementation.
//
// A second build gives the facts to the compiler (-ifacefacts), which
// makes such interface calls guarded direct calls that it can inline.
// The fallback keeps the indirect call, so the facts only steer the
// choice: types that only reflection reaches (*T when the program
// converts T, say), types made at run time, plugins and shared libraries
// are still called correctly.
func (d *deadcodePass) writeIfaceFacts(file string) {
	// The methods of every type the program converts to an interface.
	type method struct {
		sig methodsig
		ref methodref
	}
	methods := map[loader.Sym][]method{}
	bySig := map[methodsig][]loader.Sym{}
	for _, ms := range [][]methodref{d.markedMethods, d.markableMethods} {
		for _, m := range ms {
			if !d.converted[m.src] || slices.ContainsFunc(methods[m.src], func(o method) bool { return o.sig == m.m }) {
				continue
			}
			methods[m.src] = append(methods[m.src], method{m.m, m})
			bySig[m.m] = append(bySig[m.m], m.src)
		}
	}

	impls := map[loader.Sym][]loader.Sym{}
	var lines []string
	for c := range d.ifaceCalls {
		ts, ok := impls[c.iface]
		if !ok {
			ts = d.implementers(c.iface, bySig, func(t loader.Sym, sig methodsig) bool {
				return slices.ContainsFunc(methods[t], func(m method) bool { return m.sig == sig })
			})
			impls[c.iface] = ts
		}
		if len(ts) == 0 || len(ts) > objabi.IfaceFactsMaxImpls {
			continue
		}
		f := []string{d.ldr.SymName(c.iface), c.name}
		for _, t := range ts {
			i := slices.IndexFunc(methods[t], func(m method) bool { return m.sig.name == c.name })
			if i < 0 {
				continue
			}
			relocs := d.ldr.Relocs(t)
			f = append(f, d.ldr.SymName(t), d.ldr.SymName(relocs.At(methods[t][i].ref.r+1).Sym()))
		}
		lines = append(lines, strings.Join(f, "\t"))
	}
	slices.Sort(lines)
	var b bytes.Buffer
	b.WriteString(objabi.IfaceFactsHeader + "\n")
	for _, l := range lines {
		b.WriteString(l)
		b.WriteByte('\n')
	}
	if err := os.WriteFile(file, b.Bytes(), 0666); err != nil {
		Exitf("-ifacefacts: %v", err)
	}
}

// implementers returns the types that have every method of interface
// type iface, of those in bySig, by has, up to one more than
// objabi.IfaceFactsMaxImpls.
func (d *deadcodePass) implementers(iface loader.Sym, bySig map[methodsig][]loader.Sym, has func(loader.Sym, methodsig) bool) []loader.Sym {
	arch := d.ctxt.Arch
	p := d.ldr.Data(iface)
	n := int(decodetypeIfaceMethodCount(arch, p))
	off := commonsize(arch) + 4*arch.PtrSize
	if decodetypeHasUncommon(arch, p) {
		off += uncommonSize(arch)
	}
	sigs := make([]methodsig, n)
	for i := range sigs {
		sigs[i] = d.decodeIfaceMethod(d.ldr, arch, iface, int64(off+8*i))
	}
	if n == 0 {
		return nil
	}
	var ts []loader.Sym
	for _, t := range bySig[sigs[0]] {
		if !slices.ContainsFunc(sigs[1:], func(s methodsig) bool { return !has(t, s) }) {
			ts = append(ts, t)
			if len(ts) > objabi.IfaceFactsMaxImpls {
				break
			}
		}
	}
	return ts
}
