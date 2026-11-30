// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/link/internal/loader"
	"fmt"
	"internal/abi"
	"os"
	"sort"
	"strings"
	"unicode"
)

// Experiment (GOLINK_REFLECTROOTS): when every reached reflect method caller
// is a known sink whose receivers are all derived from a known set of root
// types, keep the exported methods of the types those roots can reach
// instead of the exported methods of every type converted to an interface.
//
// The roots come from the environment for now, as a comma-separated list of
// type symbol names (type:main.T); FuncMap funcs are listed by their func
// type. GOLINK_REFLECTROOTS_FUNCS=1 makes every func type converted to an
// interface a root instead.

var reflectSinks = map[string]bool{
	// MethodByName on the value a template field chain is evaluated on.
	"text/template.(*state).evalField": true,
	// Method on the receiver passed to Register / RegisterName.
	"net/rpc.suitableMethods": true,
}

var (
	reflectRootsEnv = os.Getenv("GOLINK_REFLECTROOTS")
	reflectRootsV   = os.Getenv("GOLINK_REFLECTROOTS_V") != ""
)

// GOLINK_REFLECTROOTS_OPT (measurement only, unsound): no interface-typed
// position adds types, as if a flow analysis showed that only types already
// in the closure reach each one. Each position reached is listed once, with
// how the closure got there, as what a real flow analysis has to resolve.
var (
	reflectRootsOpt = os.Getenv("GOLINK_REFLECTROOTS_OPT") != ""
	optListed       = make(map[string]bool)
)

var skipIfaces = func() map[string]bool {
	m := make(map[string]bool)
	for _, n := range strings.Split(os.Getenv("GOLINK_REFLECTROOTS_NOIMPL"), "|") {
		m[n] = true
	}
	return m
}()

func (d *deadcodePass) reflectRootsMode() bool { return reflectRootsEnv != "" }

// reflectSinksOnly reports whether every reached reflect method caller is a
// known sink.
func (d *deadcodePass) reflectSinksOnly() bool {
	ok := true
	for _, s := range d.reflectCallers {
		if !reflectSinks[d.ldr.SymName(s)] {
			if reflectRootsV {
				fmt.Fprintf(os.Stderr, "reflectroots: unknown reflect method caller %s\n", d.ldr.SymName(s))
			}
			ok = false
		}
	}
	return ok
}

// reflectClosure returns the reachable types whose exported methods the sinks
// can call, or nil if that is every type converted to an interface.
func (d *deadcodePass) reflectClosure() map[loader.Sym]bool {
	ldr, arch := d.ldr, d.ctxt.Arch
	if f := os.Getenv("GOLINK_REFLECTKEEP"); f != "" {
		// The closure computed elsewhere (refpta), as type symbol names.
		data, err := os.ReadFile(f)
		if err != nil {
			Exitf("GOLINK_REFLECTKEEP: %v", err)
		}
		keep := make(map[loader.Sym]bool)
		found, missing := 0, 0
		for _, name := range strings.Split(string(data), "\n") {
			if name == "" {
				continue
			}
			if s := ldr.Lookup(name, 0); s != 0 {
				keep[s] = true
				found++
			} else {
				missing++
				if os.Getenv("GOLINK_REFLECTROOTS_V") == "2" {
					fmt.Fprintf(os.Stderr, "reflectroots: keep: not in the program: %s\n", name)
				}
			}
		}
		if reflectRootsV {
			fmt.Fprintf(os.Stderr, "reflectroots: keep file: %d types found, %d not in the program\n", found, missing)
		}
		return keep
	}
	seen := make(map[loader.Sym]bool)
	var work []loader.Sym
	why := make(map[loader.Sym]loader.Sym)
	add := func(s, from loader.Sym) {
		if s == 0 || seen[s] || !ldr.AttrReachable(s) {
			return
		}
		seen[s] = true
		why[s] = from
		work = append(work, s)
	}
	for _, name := range strings.Split(reflectRootsEnv, "|") {
		if name == "" || name == "-" {
			continue
		}
		s := ldr.Lookup(name, 0)
		if s == 0 && reflectRootsV {
			fmt.Fprintf(os.Stderr, "reflectroots: no root %s\n", name)
		}
		add(s, 0)
	}
	// Shallow roots: only their own methods are called (net/rpc receivers).
	for _, name := range strings.Split(os.Getenv("GOLINK_REFLECTROOTS_SHALLOW"), "|") {
		if s := ldr.Lookup(name, 0); s != 0 && ldr.AttrReachable(s) {
			seen[s] = true
			if ps := ldr.Lookup("type:*"+strings.TrimPrefix(name, "type:"), 0); ps != 0 && ldr.AttrReachable(ps) {
				seen[ps] = true
			}
		}
	}
	if os.Getenv("GOLINK_REFLECTROOTS_FUNCS") != "" {
		for _, f := range d.ifaceFuncs {
			add(f, 0)
		}
	}
	errorType := ldr.Lookup("type:error", 0)
	// funcResult adds what a template can get from calling a func of type f:
	// its result if it has one, or two with the second an error; the values
	// a range over f yields if f is an iterator.
	funcResult := func(f, from loader.Sym) {
		p := ldr.Data(f)
		relocs := ldr.Relocs(f)
		in, out := decodetypeFuncInCount(arch, p), decodetypeFuncOutCount(arch, p)
		if out == 1 || out == 2 && decodetypeFuncOutType(ldr, arch, f, &relocs, 1) == errorType {
			add(decodetypeFuncOutType(ldr, arch, f, &relocs, 0), from)
		}
		if in == 1 && out == 0 {
			y := decodetypeFuncInType(ldr, arch, f, &relocs, 0)
			if yp := ldr.Data(y); len(yp) > 0 && decodetypeKind(arch, yp) == abi.Func {
				yrel := ldr.Relocs(y)
				for i := 0; i < decodetypeFuncInCount(arch, yp); i++ {
					add(decodetypeFuncInType(ldr, arch, y, &yrel, i), from)
				}
			}
		}
	}

	var ifaces []loader.Sym
	empty := false
	ifaceDone := make(map[loader.Sym]bool)
	for {
		for len(work) > 0 {
			s := work[len(work)-1]
			work = work[:len(work)-1]
			p := ldr.Data(s)
			if len(p) == 0 {
				continue
			}
			add(ldr.Lookup("type:*"+strings.TrimPrefix(ldr.SymName(s), "type:"), 0), s)
			relocs := ldr.Relocs(s)
			switch decodetypeKind(arch, p) {
			case abi.Pointer:
				add(decodetypePtrElem(ldr, arch, s), s)
			case abi.Array, abi.Slice:
				add(decodetypeArrayElem(d.ctxt, arch, s), s)
			case abi.Chan:
				add(decodetypeChanElem(ldr, arch, s), s)
			case abi.Map:
				add(decodetypeMapKey(ldr, arch, s), s)
				add(decodetypeMapValue(ldr, arch, s), s)
			case abi.Struct:
				for i := 0; i < decodetypeStructFieldCount(ldr, arch, s); i++ {
					if isExportedName(decodetypeStructFieldName(ldr, arch, s, i)) || decodetypeStructFieldEmbedded(ldr, arch, s, i) {
						add(decodetypeStructFieldType(d.ctxt, arch, s, i), s)
					}
				}
			case abi.Func:
				funcResult(s, s)
			case abi.Interface:
				if reflectRootsOpt {
					if n := ldr.SymName(s); !optListed[n] {
						optListed[n] = true
						fmt.Fprintf(os.Stderr, "reflectroots: open %s\n", d.reflectWhy(why, s))
					}
					continue
				}
				if decodetypeIfaceMethodCount(arch, p) == 0 {
					// Measurement only, unsound: an empty interface adds no
					// types, as if a flow analysis showed only types already
					// in the closure reach it.
					if os.Getenv("GOLINK_REFLECTROOTS_EMPTYOK") != "" {
						continue
					}
					empty = true
					if !reflectRootsV {
						return nil
					}
					fmt.Fprintf(os.Stderr, "reflectroots: empty interface reached: %s\n", d.reflectWhy(why, s))
					continue
				}
				ifaces = append(ifaces, s)
			}
			if decodetypeHasUncommon(arch, p) {
				for _, m := range d.decodetypeMethods(ldr, arch, s, &relocs) {
					if isExportedName(m.name) && m.typ != 0 && ldr.AttrReachable(m.typ) {
						funcResult(m.typ, s)
					}
				}
			}
		}
		// A value in an interface-typed position can be any type converted to
		// an interface whose method set covers it.
		grew := false
		for _, it := range ifaces {
			if ifaceDone[it] {
				continue
			}
			ifaceDone[it] = true
			// Measurement only, unsound: pretend no implementer reaches
			// these interface positions.
			if skipIfaces[ldr.SymName(it)] {
				continue
			}
			relocs := ldr.Relocs(it)
			p := ldr.Data(it)
			n := int(decodetypeIfaceMethodCount(arch, p))
			off := int(decodeReloc(ldr, it, &relocs, int32(commonsize(arch)+arch.PtrSize)).Add())
			want := append([]methodsig(nil), d.decodeMethodSig(ldr, arch, it, &relocs, off, 8, n)...)
			for _, t := range d.methodTypes {
				if seen[t] {
					continue
				}
				trel := ldr.Relocs(t)
				have := make(map[methodsig]bool)
				for _, m := range d.decodetypeMethods(ldr, arch, t, &trel) {
					have[m] = true
				}
				all := true
				for _, m := range want {
					if !have[m] {
						all = false
						break
					}
				}
				if all {
					add(t, it)
					grew = true
				}
			}
		}
		if !grew && len(work) == 0 {
			break
		}
	}
	if empty {
		return nil
	}
	if reflectRootsV {
		var names []string
		for s := range seen {
			names = append(names, ldr.SymName(s))
		}
		sort.Strings(names)
		fmt.Fprintf(os.Stderr, "reflectroots: closure %d types, %d interfaces\n", len(seen), len(ifaces))
		for _, n := range strings.Split(os.Getenv("GOLINK_REFLECTROOTS_WHY"), "|") {
			if s := ldr.Lookup(n, 0); s != 0 && seen[s] {
				fmt.Fprintf(os.Stderr, "reflectroots: why %s\n", d.reflectWhy(why, s))
			}
		}
		if os.Getenv("GOLINK_REFLECTROOTS_V") == "2" {
			for _, n := range names {
				fmt.Fprintf(os.Stderr, "reflectroots:   %s\n", n)
			}
		}
	}
	return seen
}

func (d *deadcodePass) reflectWhy(why map[loader.Sym]loader.Sym, s loader.Sym) string {
	var b []string
	for i := 0; s != 0 && i < 60; i++ {
		b = append(b, d.ldr.SymName(s))
		s = why[s]
	}
	return strings.Join(b, " <- ")
}

func isExportedName(s string) bool {
	for _, r := range s {
		return unicode.IsUpper(r)
	}
	return false
}
