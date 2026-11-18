// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"bufio"
	"cmd/internal/goobj"
	"cmd/internal/objabi"
	"cmd/link/internal/loader"
	"encoding/binary"
	"os"
)

// captureGraph writes, in a capture link, deadcode's view of the program
// to the report's file plus ".graph": for each symbol the link keeps, what
// it refers to, the types it converts to interfaces, the methods it calls
// through interfaces or reflection by name, and for a type converted to
// an interface, its methods. The image tool floods it from the
// initializers that run at startup, as deadcode does from the entry, to
// find the state they can reach.
//
// The file is "initcapture graph 1\n", the number of symbols, then each
// symbol: its name, flags (1 a type, 2 converted to an interface, 4 a
// reflective call, 8 code), its references, its interface conversions,
// its interface calls as name and type, its calls by name, and its
// methods as name, type, and the two functions. Symbols are numbered in
// the order of the file; a symbol the link dropped, or DWARF, is 1<<32-1. Numbers
// are little-endian uint32s, strings a length then the bytes.
func (d *deadcodePass) captureGraph() {
	ldr := d.ldr
	none := ^uint32(0)
	ids := make([]uint32, ldr.NSym())
	var syms []loader.Sym
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		ids[s] = none
		// DWARF is never mapped, so no code reaches anything through it.
		if ldr.AttrReachable(s) && !ldr.SymType(s).IsDWARF() {
			ids[s] = uint32(len(syms))
			syms = append(syms, s)
		}
	}
	f, err := os.Create(*flagInitCapture + ".graph")
	if err != nil {
		Exitf("-initcapture: %v", err)
	}
	w := bufio.NewWriterSize(f, 1<<20)
	var tmp [4]byte
	u32 := func(v uint32) {
		binary.LittleEndian.PutUint32(tmp[:], v)
		w.Write(tmp[:])
	}
	str := func(s string) {
		u32(uint32(len(s)))
		w.WriteString(s)
	}
	id := func(s loader.Sym) uint32 {
		if s == 0 {
			return none
		}
		return ids[s]
	}
	list := func(l []uint32) {
		u32(uint32(len(l)))
		for _, v := range l {
			u32(v)
		}
	}
	w.WriteString("initcapture graph 1\n")
	u32(uint32(len(syms)))
	var refs, ifaces []uint32
	var calls []methodsig
	var named []string
	var methods []methodref
	for _, s := range syms {
		refs, ifaces, calls, named, methods = refs[:0], ifaces[:0], calls[:0], named[:0], methods[:0]
		isType := ldr.IsGoType(s)
		used := isType && ldr.AttrUsedInIface(s)
		relocs := ldr.Relocs(s)
		for i := 0; i < relocs.Count(); i++ {
			r := relocs.At(i)
			if r.Weak() {
				continue
			}
			switch r.Type() {
			case objabi.R_METHODOFF:
				if used {
					methods = append(methods, methodref{src: s, r: i})
				}
				i += 2
				continue
			case objabi.R_USETYPE, objabi.R_INITORDER:
				continue
			case objabi.R_USEIFACE:
				rs := r.Sym()
				if ldr.IsItab(rs) {
					rs = decodeItabType(ldr, d.ctxt.Arch, rs)
				}
				ifaces = append(ifaces, id(rs))
				continue
			case objabi.R_USEIFACEMETHOD:
				calls = append(calls, d.decodeIfaceMethod(ldr, d.ctxt.Arch, r.Sym(), r.Add()))
				continue
			case objabi.R_USENAMEDMETHOD:
				named = append(named, d.decodeGenericIfaceMethod(ldr, r.Sym()))
				continue
			}
			if t := id(r.Sym()); t != none {
				refs = append(refs, t)
			}
		}
		for i := 0; i < ldr.NAux(s); i++ {
			a := ldr.Aux(s, i)
			if a.Type() == goobj.AuxGotype {
				continue
			}
			if t := id(a.Sym()); t != none {
				refs = append(refs, t)
			}
		}
		var flags byte
		if isType {
			flags |= 1
		}
		if used {
			flags |= 2
		}
		if ldr.IsReflectMethod(s) {
			flags |= 4
		}
		if ldr.SymType(s).IsText() {
			flags |= 8
		}
		str(ldr.SymName(s))
		w.WriteByte(flags)
		list(refs)
		list(ifaces)
		u32(uint32(len(calls)))
		for _, m := range calls {
			str(m.name)
			u32(id(m.typ))
		}
		u32(uint32(len(named)))
		for _, n := range named {
			str(n)
		}
		var sigs []methodsig
		if len(methods) > 0 {
			sigs = d.decodetypeMethods(ldr, d.ctxt.Arch, s, &relocs)
		}
		u32(uint32(len(sigs)))
		for i, m := range sigs {
			str(m.name)
			u32(id(m.typ))
			u32(id(relocs.At(methods[i].r + 1).Sym()))
			u32(id(relocs.At(methods[i].r + 2).Sym()))
		}
	}
	if err := w.Flush(); err != nil {
		Exitf("-initcapture: %v", err)
	}
	if err := f.Close(); err != nil {
		Exitf("-initcapture: %v", err)
	}
}
