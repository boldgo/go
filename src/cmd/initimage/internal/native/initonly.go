// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

import (
	"cmd/internal/objabi"
	"fmt"
	"runtime"
	"strings"

	"golang.org/x/arch/x86/x86asm"
)

// initOnlyState lists standard library state that only its package's
// initializers write, nor anything it points to: tables and error values.
// Initializers that run at startup cannot change it, so it is not frozen
// for them. "pkg.*" is every unexported global of pkg, and its static
// data, but those of initOnlyExcept; pools are scratch, which an image
// empties.
//
// The list is a claim about the standard library, which initOnly checks
// against the program's machine code: a function other than the package's
// initializers that stores to one of these globals removes it, and so does
// one that takes the address of an exported one. The check cannot see a
// write through an address computed from an unexported global or a
// pointer loaded from one; the claim is that the package's own code makes
// none, which initOnlyExcept keeps true, and others need unsafe or
// linkname to.
var initOnlyState = []string{
	"unicode.*",
	"unicode/utf8.*",
	"unicode/utf16.*",
	"regexp/syntax.*",
	"regexp.*",
	"strconv.*",
	"strings.*",
	"math.*",
	"math/bits.*",
	"fmt.*",
	"errors.*",
	"embed.*",
	"encoding/xml.*",
	"image/color.*",
	"io.EOF",
	"io.ErrUnexpectedEOF",
	"io.ErrShortWrite",
	"io.ErrShortBuffer",
	"io.ErrNoProgress",
	"io.ErrClosedPipe",
	"strconv.ErrSyntax",
	"strconv.ErrRange",
	"context.Canceled",
	"encoding/base64.StdEncoding",
	"encoding/base64.URLEncoding",
	"encoding/base64.RawStdEncoding",
	"encoding/base64.RawURLEncoding",
	"encoding/base32.StdEncoding",
	"encoding/base32.HexEncoding",
	"encoding/binary.LittleEndian",
	"encoding/binary.BigEndian",
	"encoding/binary.NativeEndian",
}

// initOnlyExcept is the state of the packages initOnlyState names whole
// that their code writes after init.
var initOnlyExcept = map[string]bool{
	"regexp/syntax.aliases":      true, // filled on first use
	"encoding/xml.tinfoMap":      true, // filled on first use
	"encoding/xml.htmlEntity":    true, // shared with HTMLEntity
	"encoding/xml.htmlAutoClose": true, // shared with HTMLAutoClose
}

// initOnly finds the globals of initOnlyState the program has and writes
// only as the list claims, and marks them in the graph not to be followed
// but to code.
func (c *conv) initOnly() {
	c.initOnlyAt = map[uint64]bool{}
	if runtime.GOARCH != "amd64" {
		// The check reads only amd64 code.
		return
	}
	type cand struct {
		s        *symInfo
		prefix   string // its package's symbol prefix
		exported bool
	}
	cands := map[uint32]*cand{} // by graph symbol
	for i := range c.in.syms {
		s := &c.in.syms[i]
		if sec := c.in.section(s.addr); sec == nil || !sec.write || sec.exec {
			continue
		}
		for _, e := range initOnlyState {
			dot := strings.LastIndex(e, ".")
			prefix := objabi.PathToPrefix(e[:dot])
			id, ok := strings.CutPrefix(s.name, prefix+".")
			// The compiler's static data, ".stmp_N", is unexported.
			if !ok || id == "" || strings.Contains(strings.TrimPrefix(id, ".stmp_"), ".") {
				continue
			}
			exported := id[0] >= 'A' && id[0] <= 'Z'
			if e[dot+1:] == "*" && (exported || initOnlyExcept[e[:dot]+"."+id]) {
				continue
			}
			if e[dot+1:] != "*" && e[dot+1:] != id {
				continue
			}
			for _, g := range c.graph.byName[s.name] {
				cands[g] = &cand{s, prefix, exported}
			}
		}
	}
	drop := func(g uint32, why string) {
		if k := cands[g]; k != nil && c.opt.Log != nil {
			fmt.Fprintf(c.opt.Log, "not init-only: %s: %s\n", k.s.name, why)
		}
		delete(cands, g)
	}
	for i := range c.graph.syms {
		r := &c.graph.syms[i]
		for _, t := range r.refs {
			k := cands[t]
			if k == nil || uint32(i) == t {
				continue
			}
			if r.flags&gText == 0 {
				// Data may hold the address of unexported state of its
				// own package, unless it is exported itself.
				id, own := strings.CutPrefix(r.name, k.prefix+".")
				if k.exported || !own || id != "" && 'A' <= id[0] && id[0] <= 'Z' {
					drop(t, "data "+r.name+" holds its address")
				}
				continue
			}
			if initFunc(r.name, k.prefix) {
				continue
			}
			if why := c.storesTo(r.name, k.s, k.exported); why != "" {
				drop(t, why)
			}
		}
	}
	for g, k := range cands {
		c.initOnlyAt[k.s.addr] = true
		c.graph.syms[g].flags |= gInitOnly
	}
}

// initFunc reports whether the function name is one of the initializers
// of the package with the symbol prefix, or of their closures.
func initFunc(name, prefix string) bool {
	rest, ok := strings.CutPrefix(name, prefix+".")
	return ok && (rest == "init" || strings.HasPrefix(rest, "init.") || strings.HasPrefix(rest, "map.init."))
}

// storesTo tells how the code of the function name writes the global s, or
// takes its address if it is exported, or "" if it does neither.
func (c *conv) storesTo(name string, s *symInfo, exported bool) string {
	fns := c.textByName(name)
	if len(fns) == 0 {
		return "code of " + name + " not found"
	}
	lo, hi := s.addr, s.addr+max(s.size, 1)
	for _, f := range fns {
		code := make([]byte, f.size)
		if !c.in.text(f.addr, code) {
			return "code of " + name + " unreadable"
		}
		for pc := 0; pc < len(code); {
			inst, err := x86asm.Decode(code[pc:], 64)
			if err != nil {
				return fmt.Sprintf("%s+%d undecodable", name, pc)
			}
			next := pc + inst.Len
			for i, a := range inst.Args {
				m, ok := a.(x86asm.Mem)
				if !ok || m.Base != x86asm.RIP {
					continue
				}
				if t := f.addr + uint64(next) + uint64(m.Disp); t < lo || t >= hi {
					continue
				}
				if !loads(inst, i, exported) {
					return fmt.Sprintf("%s+%d: %v", name, pc, inst)
				}
			}
			pc = next
		}
	}
	return ""
}

// loads reports whether inst only reads the memory of its argument i, or
// computes its address when that may be.
func loads(inst x86asm.Inst, i int, exported bool) bool {
	for _, p := range inst.Prefix {
		if p&0xFF == x86asm.PrefixLOCK {
			return false
		}
	}
	switch inst.Op {
	case x86asm.LEA:
		return !exported
	case x86asm.XCHG, x86asm.XADD, x86asm.CMPXCHG, x86asm.CMPXCHG8B, x86asm.CMPXCHG16B:
		return false
	case x86asm.CMP, x86asm.TEST, x86asm.BT, x86asm.PUSH, x86asm.UCOMISS, x86asm.UCOMISD, x86asm.COMISS, x86asm.COMISD,
		x86asm.PREFETCHT0, x86asm.PREFETCHT1, x86asm.PREFETCHT2, x86asm.PREFETCHNTA, x86asm.PREFETCHW:
		return true
	}
	// Intel order: the first argument is the one written.
	return i > 0
}

// textByName returns the functions of a name; a content-addressed one may
// have several copies.
func (c *conv) textByName(name string) []*symInfo {
	if c.texts == nil {
		c.texts = map[string][]*symInfo{}
		for i := range c.in.syms {
			s := &c.in.syms[i]
			if sec := c.in.section(s.addr); sec != nil && sec.exec && s.size > 0 {
				c.texts[s.name] = append(c.texts[s.name], s)
			}
		}
	}
	return c.texts[name]
}
