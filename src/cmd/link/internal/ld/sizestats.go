// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/link/internal/loader"
	"cmd/link/internal/sym"
	"fmt"
	"hash/maphash"
	"internal/abi"
	"os"
	"slices"
	"strings"
)

// sizeStats reports, when GOLINK_SIZESTATS is set, how much of the
// reachable text identical code folding could remove, and where type
// data goes. It is a measurement aid for the binsize work.
func sizeStats(ctxt *Link) {
	if os.Getenv("GOLINK_SIZESTATS") == "" {
		return
	}
	ldr := ctxt.loader
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		if ldr.AttrReachable(s) && ldr.IsReflectMethod(s) {
			fmt.Fprintf(os.Stderr, "sizestats: reflect method call in %s\n", ldr.SymName(s))
		}
	}
	icfStats(ctxt, ldr)
	typeStats(ldr)
	descriptorStats(ctxt, ldr)
}

// descriptorStats splits the reachable type descriptors into their
// parts: the common header, the kind-specific part, the uncommon part
// and method table, and the arrays that follow (struct fields, function
// parameters, interface methods).
func descriptorStats(ctxt *Link, ldr *loader.Loader) {
	arch := ctxt.Arch
	var n, header, kind, uncommon, methods, deadMethods, trailing, nmethods, ndead int64
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		if !ldr.AttrReachable(s) || !ldr.IsGoType(s) || ldr.SymType(s) == sym.STEXT {
			continue
		}
		p := ldr.Data(s)
		if len(p) < commonsize(arch) {
			continue
		}
		n++
		size := int64(len(p))
		header += int64(commonsize(arch))
		off := abi.RTypeSize(decodetypeKind(arch, p), arch.PtrSize)
		kind += int64(off - commonsize(arch))
		used := int64(off)
		if decodetypeHasUncommon(arch, p) {
			uncommon += int64(uncommonSize(arch))
			mcount := int(decodeInuxi(arch, p[off+4:], 2))
			moff := int(decodeInuxi(arch, p[off+8:], 4))
			methods += int64(mcount * 16)
			nmethods += int64(mcount)
			used += int64(moff + mcount*16)
			relocs := ldr.Relocs(s)
			for j := 0; j < mcount; j++ {
				mo := int32(off + moff + 16*j)
				ifn := decodeRelocSym(ldr, s, &relocs, mo+8)
				tfn := decodeRelocSym(ldr, s, &relocs, mo+12)
				if (ifn == 0 || !ldr.AttrReachable(ifn)) && (tfn == 0 || !ldr.AttrReachable(tfn)) {
					deadMethods += 16
					ndead++
				}
			}
		}
		trailing += size - used
	}
	fmt.Fprintf(os.Stderr, "sizestats: descriptors %d: header %d, kind-specific %d, uncommon %d, method tables %d (%d entries, %d with no reachable code: %d bytes), trailing arrays %d\n",
		n, header, kind, uncommon, methods, nmethods, ndead, deadMethods, trailing)
}

func icfKind(ldr *loader.Loader, s loader.Sym) string {
	name := ldr.SymName(s)
	fi := ldr.FuncInfo(s)
	switch {
	case strings.HasPrefix(name, "type:.eq.") || strings.HasPrefix(name, "type:.hash."):
		return "type eq/hash"
	case fi.Valid() && fi.FuncID() == abi.FuncIDWrapper:
		return "wrapper"
	case strings.Contains(name, "["):
		return "generic instance"
	case strings.Contains(name, ".func"):
		return "closure"
	}
	return "other"
}

// icfStats partitions the reachable text symbols into classes of symbols
// with the same code, relocations, stack maps and pc-value tables other
// than file/line, refining by the classes of relocation targets until
// the partition is stable, as an iterative identical code folding would.
func icfStats(ctxt *Link, ldr *loader.Loader) {
	seed := maphash.MakeSeed()
	// ctxt.Textp is not built yet.
	var text []loader.Sym
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		if ldr.SymType(s) == sym.STEXT && ldr.AttrReachable(s) && len(ldr.Data(s)) > 0 {
			text = append(text, s)
		}
	}
	class := make(map[loader.Sym]uint64, len(text))
	var tmp []loader.Sym
	auxHash := func(h *maphash.Hash, a loader.Sym) {
		if a != 0 {
			h.Write(ldr.Data(a))
			relocs := ldr.Relocs(a)
			for j := 0; j < relocs.Count(); j++ {
				r := relocs.At(j)
				fmt.Fprintf(h, "%d/%d/%d;", r.Off(), r.Add(), r.Sym())
			}
		}
		h.WriteByte(0xff)
	}
	// Initial classes: everything except relocation targets.
	for _, s := range text {
		var h maphash.Hash
		h.SetSeed(seed)
		h.Write(ldr.Data(s))
		relocs := ldr.Relocs(s)
		for j := 0; j < relocs.Count(); j++ {
			r := relocs.At(j)
			fmt.Fprintf(&h, "%d/%d/%d/%d;", r.Off(), r.Siz(), r.Type(), r.Add())
		}
		fi := ldr.FuncInfo(s)
		if fi.Valid() {
			fmt.Fprintf(&h, "a%d l%d f%d %d;", fi.Args(), fi.Locals(), fi.FuncFlag(), fi.FuncID())
		}
		pcsp, _, _, _, pcdata := ldr.PcdataAuxs(s, tmp)
		auxHash(&h, pcsp)
		for i, p := range pcdata {
			if i != abi.PCDATA_InlTreeIndex {
				auxHash(&h, p)
			}
		}
		// The linker adds inline trees later; these are the
		// compiler's stack maps, stack objects and argument info.
		for _, fd := range ldr.Funcdata(s, tmp) {
			auxHash(&h, fd)
		}
		class[s] = h.Sum64()
	}
	count := func() int {
		m := map[uint64]bool{}
		for _, c := range class {
			m[c] = true
		}
		return len(m)
	}
	n := count()
	for iter := 0; ; iter++ {
		next := make(map[loader.Sym]uint64, len(text))
		for _, s := range text {
			var h maphash.Hash
			h.SetSeed(seed)
			fmt.Fprintf(&h, "%d;", class[s])
			relocs := ldr.Relocs(s)
			for j := 0; j < relocs.Count(); j++ {
				t := relocs.At(j).Sym()
				if c, ok := class[t]; ok {
					fmt.Fprintf(&h, "c%d;", c)
				} else {
					fmt.Fprintf(&h, "s%d;", t)
				}
			}
			next[s] = h.Sum64()
		}
		class = next
		m := count()
		if m == n || iter > 50 {
			break
		}
		n = m
	}

	type group struct {
		syms []loader.Sym
		size int64
	}
	groups := map[uint64]*group{}
	for _, s := range text {
		g := groups[class[s]]
		if g == nil {
			g = &group{}
			groups[class[s]] = g
		}
		g.syms = append(g.syms, s)
		g.size = int64(len(ldr.Data(s)))
	}
	var total, foldable int64
	nfold := 0
	byKind := map[string]int64{}
	nbyKind := map[string]int{}
	var big []*group
	for _, s := range text {
		total += int64(len(ldr.Data(s)))
	}
	for _, g := range groups {
		if len(g.syms) < 2 {
			continue
		}
		extra := g.size * int64(len(g.syms)-1)
		foldable += extra
		nfold += len(g.syms) - 1
		// Charge the group to the kind of its members; a mixed
		// group counts as the kind of its first member.
		k := icfKind(ldr, g.syms[0])
		byKind[k] += extra
		nbyKind[k] += len(g.syms) - 1
		big = append(big, g)
	}
	fmt.Fprintf(os.Stderr, "sizestats: text %d funcs %d bytes; icf could drop %d funcs, %d bytes (%.1f%%)\n",
		len(text), total, nfold, foldable, 100*float64(foldable)/float64(total))
	for _, k := range []string{"type eq/hash", "wrapper", "generic instance", "closure", "other"} {
		fmt.Fprintf(os.Stderr, "sizestats:   icf %-16s %6d funcs %9d bytes\n", k, nbyKind[k], byKind[k])
	}
	slices.SortFunc(big, func(a, b *group) int {
		return int(b.size*int64(len(b.syms)-1) - a.size*int64(len(a.syms)-1))
	})
	for i, g := range big {
		if i == 15 {
			break
		}
		names := []string{}
		for j, s := range g.syms {
			if j == 3 {
				names = append(names, "...")
				break
			}
			names = append(names, ldr.SymName(s))
		}
		fmt.Fprintf(os.Stderr, "sizestats:   %3d x %5d bytes: %s\n", len(g.syms), g.size, strings.Join(names, ", "))
	}
}

// typeStats breaks down the reachable type data.
func typeStats(ldr *loader.Loader) {
	by := map[string]int64{}
	n := map[string]int{}
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		if !ldr.AttrReachable(s) {
			continue
		}
		name := ldr.SymName(s)
		t := ldr.SymType(s)
		if t == sym.STEXT || !strings.HasPrefix(name, "type:") && !strings.HasPrefix(name, "go:itab.") {
			continue
		}
		var k string
		switch {
		case strings.HasPrefix(name, "go:itab."):
			k = "itabs"
		case strings.HasPrefix(name, "type:.namedata."):
			k = "names"
		case strings.HasPrefix(name, "type:.importpath."):
			k = "import paths"
		case strings.HasPrefix(name, "type:.typelink") || name == "type:*":
			k = "other"
		case ldr.IsGoType(s):
			k = "descriptors"
		default:
			k = "other " + strings.SplitN(strings.TrimPrefix(name, "type:."), ".", 2)[0]
		}
		by[k] += ldr.SymSize(s)
		n[k]++
	}
	keys := make([]string, 0, len(by))
	for k := range by {
		keys = append(keys, k)
	}
	slices.SortFunc(keys, func(a, b string) int { return int(by[b] - by[a]) })
	for _, k := range keys {
		fmt.Fprintf(os.Stderr, "sizestats: type data %-20s %6d syms %9d bytes\n", k, n[k], by[k])
	}
}
