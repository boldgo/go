// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

import (
	"encoding/binary"
	"fmt"
	"internal/abi"
	"io"
	"maps"
	"os"
	"slices"
	"sort"
	"strings"
)

// Image is what the linker reads (cmd/link/internal/ld/initimage.go).
type Image struct {
	Packages []ImagePkg
	Syms     []*ImageSym
	// Strict makes the linker fail on a global the image names that the
	// program does not have.
	Strict bool `json:",omitempty"`
}

type ImagePkg struct {
	Path string
	// Inits are the package's initializers that still run at startup.
	Inits []string `json:",omitempty"`
}

type ImageSym struct {
	Name   string
	Global bool    `json:",omitempty"`
	Size   int64   // a global's must agree
	Data   []byte  `json:",omitempty"`
	Ptrs   []int64 `json:",omitempty"` // a new object's pointer words
	Relocs []ImageReloc
	RO     bool   `json:",omitempty"`
	Align  int64  `json:",omitempty"` // a new object's; 0 is 8
	Pkg    string `json:",omitempty"` // whose state a new object is
	Type   string `json:",omitempty"` // a new object's Go type, for reports
}

type ImageReloc struct {
	Off  int64
	Sym  string
	Add  int64  `json:",omitempty"`
	Text bool   `json:",omitempty"`
	Kind string `json:",omitempty"`
	// Pkg, for a function, is the package whose copy of it this is, for
	// one of which several have their own, such as a closure inlined.
	Pkg string `json:",omitempty"`
}

type Options struct {
	// Kept, if set, reports for a package and an initializer in it
	// whether it must run at startup, as another analysis found.
	Kept func(pkg, name string) bool
	Log  io.Writer // if set, gets a report of what stays out and why
	// Plan, if set, is the file to write what the next run must close
	// for each initializer, for reads of the reach of those that run at
	// startup.
	Plan string
	// Composed, if set, is the file to keep the composition of the
	// capture's effect summaries in, for the build's later runs.
	Composed string
	// After, if set, is the plan the capture ran with, from the round
	// before, whose initializers that run at startup still do.
	After string
}

type conv struct {
	in    *input
	opt   Options
	graph *graph // nil without the linker's graph
	fx    *effects
	reach *reach
	types map[uint64]*rtype
	// patched holds the words the undo of the startup initializers'
	// writes changed, with what they held.
	patched []writeRec
	// writer is the initializer whose value a word of the image holds.
	writer map[uint64]int32
	roots  []*root
	cur    *root
	syms   []*ImageSym
	objs   map[uint64]*obj
	work   []*obj
	strs   map[string]string
	fvals  map[string]string
	maps   map[uint64]string
	n      int

	// unhashed are the maps whose keys static maps cannot hash, with
	// their types, which the program makes ordinary at startup.
	unhashed [][2]string
	// keep is what this pass found must run at startup, and why.
	keep  map[int32]string
	paths map[int32]string // how what a kept one writes is reached, for the log
	// texts are functions by name.
	texts     map[string][]*symInfo
	gwrites   map[string]gwrites
	floodSeen map[string]bool // for the log
	// planWhy is how the round before reached what it froze, by plan
	// key, for the log.
	planWhy  map[string]string
	unblamed []string
	semantic map[string]bool
	rtTypes  map[uint64]bool // types of the runtime's own objects
}

type root struct {
	sym     *symInfo
	writers []int32
}

type obj struct {
	sym       *ImageSym
	rec       *allocRec
	addr, end uint64
	typ       *rtype
}

// Convert reads the report a capture wrote, its dumps, and the binary that
// made them, and returns the image.
func Convert(report, bin string, opt Options) (*Image, error) {
	in, err := read(report, bin)
	if err != nil {
		return nil, err
	}
	c := &conv{
		in:      in,
		opt:     opt,
		types:   map[uint64]*rtype{},
		rtTypes: map[uint64]bool{},
		gwrites: map[string]gwrites{},
		// Settings of the runtime a program sets as variables.
		semantic: map[string]bool{"runtime.MemProfileRate": true},
	}
	if in.diverged != "" {
		return nil, fmt.Errorf("%s: the run went another way than the one its plan came from (%s)", report, in.diverged)
	}
	for _, f := range in.fns {
		if f.effect == "frozen" {
			f.why = "reads " + c.where(f.arg) + ", which an earlier initializer that runs at startup can write"
			if f.frame != "" {
				f.why += ", at " + f.frame
			}
		}
	}
	if opt.After != "" {
		if err := c.readAfter(opt.After); err != nil {
			return nil, err
		}
	}
	if opt.Kept != nil {
		for _, f := range in.fns {
			if !f.kept && opt.Kept(f.pkg, f.name) {
				f.kept, f.why = true, "kept by the analysis"
			}
		}
	} else if _, err := os.Stat(report + ".graph"); err == nil {
		if c.graph, err = readGraph(report + ".graph"); err != nil {
			return nil, err
		}
		if _, err := os.Stat(report + ".effects"); err == nil {
			if c.fx, err = c.composeEffects(report+".effects", report+".graph"); err != nil {
				return nil, err
			}
		}
	}
	c.paths = map[int32]string{}
	for pass := 1; ; pass++ {
		c.keep = map[int32]string{}
		c.restore()
		if c.graph != nil {
			c.reachPass()
		}
		if len(c.keep) == 0 {
			c.undo()
		}
		if len(c.keep) == 0 {
			c.walk()
		}
		if len(c.keep) == 0 {
			if opt.Log != nil {
				fmt.Fprintf(opt.Log, "native image: %d passes\n", pass)
			}
			break
		}
		for f, why := range c.keep {
			in.fns[f].kept, in.fns[f].why = true, why
		}
	}
	if c.planWhy != nil {
		for i, f := range in.fns {
			if f.effect != "frozen" {
				continue
			}
			key := ""
			if o, _ := in.object(f.arg); o != nil && in.isHeap(f.arg) {
				key = fmt.Sprintf("a %d", o.seq)
			} else if s, _ := in.symAt(f.arg); s != nil {
				key = "g " + s.name
			}
			if p, ok := c.planWhy[key]; ok {
				c.paths[int32(i)] = p
			}
		}
	}
	if opt.Plan != "" && c.reach != nil {
		if err := c.writePlan(opt.Plan); err != nil {
			return nil, err
		}
	}
	c.listUnhashed()
	img := &Image{Strict: true, Syms: c.syms}
	for _, t := range in.tasks {
		fns := in.fns[t.base : t.base+t.n]
		var kept []string
		for _, f := range fns {
			if f.kept {
				kept = append(kept, f.name)
			}
		}
		if len(kept) < len(fns) {
			img.Packages = append(img.Packages, ImagePkg{Path: t.pkg, Inits: kept})
		}
	}
	sort.Slice(img.Syms, func(a, b int) bool { return img.Syms[a].Name < img.Syms[b].Name })
	c.report(img)
	return img, nil
}

// transparent reports whether a write at a is not program state: the
// runtime's own, in a value an image resets, or in an object from before
// the initializers ran.
func (c *conv) transparent(a uint64) bool {
	if r := c.in.region(a); r != nil && r.heap {
		o, _ := c.in.object(a)
		if o == nil || o.fn < 0 || c.runtimeObj(o) {
			return true
		}
		if o.typ == 0 {
			return false
		}
		t, err := c.typeAt(o.typ)
		return err == nil && t.size > 0 && resetAt(t, (a-o.addr)%t.size)
	}
	s, _ := c.in.symAt(a)
	if s == nil {
		return true
	}
	return c.transparentGlobal(s) || !c.semantic[s.name] && resetAt(c.globalType(s), a-s.addr)
}

// transparentGlobal reports whether none of the global s is program state.
func (c *conv) transparentGlobal(s *symInfo) bool {
	if c.semantic[s.name] {
		return false
	}
	if strings.Contains(s.name, "..typeAssert.") || strings.Contains(s.name, "..interfaceSwitch.") {
		// The runtime's caches of type switches and assertions.
		return true
	}
	return runtimePkg(s.pkg) || resetType(c.globalType(s))
}

// resetType reports whether an image leaves values of type t zero, as
// their package documents: an internal/sync.Cache holds only values its
// users make again, and sync's lists of Pools hold only Pools, which an
// image empties.
func resetType(t *rtype) bool {
	return t != nil && (t.name == "internal/sync.Cache" || t.name == "sync.poolList")
}

// resetAt reports whether the byte at off in a value of type t is in a
// value an image resets.
func resetAt(t *rtype, off uint64) bool {
	for t != nil {
		if resetType(t) {
			return true
		}
		switch t.kind {
		case abi.Array:
			if t.elem == nil || t.elem.size == 0 {
				return false
			}
			t, off = t.elem, off%t.elem.size
		case abi.Struct:
			var in *rtype
			for _, f := range t.fields {
				if off >= f.off && off < f.off+f.typ.size {
					in, off = f.typ, off-f.off
					break
				}
			}
			t = in
		default:
			return false
		}
	}
	return false
}

// runtimeObj reports whether o is one the runtime allocated for itself
// while an initializer ran, such as a goroutine's.
func (c *conv) runtimeObj(o *allocRec) bool {
	if o.typ == 0 {
		return false
	}
	rt, ok := c.rtTypes[o.typ]
	if !ok {
		if t, err := c.typeAt(o.typ); err == nil {
			n := strings.TrimLeft(t.name, "*[]0123456789")
			// A pool's own objects hold what it caches, which the
			// image's empty pools do not.
			rt = strings.HasPrefix(n, "runtime.") || strings.HasPrefix(n, "sync.pool") || n == "sync.eface"
		}
		c.rtTypes[o.typ] = rt
	}
	return rt
}

func runtimePkg(p string) bool {
	return p == "runtime" || strings.HasPrefix(p, "internal/runtime/")
}

// undo makes memory hold what the initializers that run at startup had
// not written yet when the capture ran them, and finds the others that
// wrote over or into what those wrote or allocated.
func (c *conv) undo() {
	in := c.in
	keptWrote := map[uint64]int32{}
	trans := make([]bool, len(in.writes))
	for i, w := range in.writes {
		if w.fn < 0 || c.transparent(w.addr) {
			trans[i] = true
			continue
		}
		f := in.fns[w.fn]
		if s, _ := in.symAt(w.addr); s != nil && c.semantic[s.name] && !f.kept {
			c.keep[w.fn] = "sets " + s.name
			continue
		}
		if f.kept {
			if _, ok := keptWrote[w.addr]; !ok {
				keptWrote[w.addr] = w.fn
			}
			continue
		}
		if c.graph != nil {
			// The reach pass kept those that write what the initializers
			// that run at startup can reach, which holds all they write
			// and allocate but what pools cache.
			continue
		}
		if k, ok := keptWrote[w.addr]; ok {
			c.keep[w.fn] = "writes " + c.where(w.addr) + " after " + c.fnName(k) + ", which runs at startup"
			continue
		}
		if o, _ := in.object(w.addr); o != nil && in.fns[o.fn].kept {
			c.keep[w.fn] = "writes into an object of " + c.fnName(o.fn) + ", which runs at startup"
		}
	}
	c.writer = map[uint64]int32{}
	for i := len(in.writes) - 1; i >= 0; i-- {
		w := in.writes[i]
		if trans[i] {
			continue
		}
		_, settled := c.writer[w.addr]
		if !in.fns[w.fn].kept {
			if !settled {
				c.writer[w.addr] = w.fn
			}
			continue
		}
		if !settled {
			cur, _ := in.word(w.addr)
			c.patched = append(c.patched, writeRec{addr: w.addr, old: cur})
			c.put(w.addr, w.old)
		}
	}
}

// restore brings memory back to what the capture left.
func (c *conv) restore() {
	for i := len(c.patched) - 1; i >= 0; i-- {
		c.put(c.patched[i].addr, c.patched[i].old)
	}
	c.patched = c.patched[:0]
}

func (c *conv) put(a, v uint64) {
	if r := c.in.region(a); r != nil && a+8 <= r.base+r.n {
		binary.LittleEndian.PutUint64(r.data[a-r.base:], v)
	}
}

func (c *conv) bytes(a, n uint64) []byte { return c.in.bytes(a, n) }

func (c *conv) word(a uint64) (uint64, bool) { return c.in.word(a) }

// walk lays out the globals the image changes and what they reach.
func (c *conv) walk() {
	c.syms = nil
	c.objs = map[uint64]*obj{}
	c.work = nil
	c.strs = map[string]string{}
	c.fvals = map[string]string{}
	c.maps = map[uint64]string{}
	c.unhashed = nil
	c.n = 0
	c.unblamed = nil
	c.roots = nil
	byAddr := map[uint64]*root{}
	for a, f := range c.writer {
		if r := c.in.region(a); r == nil || r.heap {
			continue
		}
		s, _ := c.in.symAt(a)
		if s == nil {
			continue
		}
		rt := byAddr[s.addr]
		if rt == nil {
			rt = &root{sym: s}
			byAddr[s.addr] = rt
			c.roots = append(c.roots, rt)
		}
		if !slices.Contains(rt.writers, f) {
			rt.writers = append(rt.writers, f)
		}
	}
	sort.Slice(c.roots, func(a, b int) bool { return c.roots[a].sym.addr < c.roots[b].sym.addr })
	for _, rt := range c.roots {
		c.cur = rt
		s := rt.sym
		ts, ok := c.in.byName[s.gotype]
		if s.gotype == "" || !ok {
			c.reject(s.addr, "a global without a Go type")
			continue
		}
		t, err := c.typeAt(c.in.syms[ts].addr)
		if err != nil || t.size != s.size {
			c.reject(s.addr, fmt.Sprintf("a global whose type the tool cannot read (%v)", err))
			continue
		}
		sym := &ImageSym{Name: s.name, Global: true, Size: int64(s.size), Data: slices.Clone(c.bytes(s.addr, s.size))}
		c.fix(sym, 0, s.addr, t)
		c.add(sym)
		c.drain()
	}
}

func (c *conv) drain() {
	for len(c.work) > 0 {
		o := c.work[len(c.work)-1]
		c.work = c.work[:len(c.work)-1]
		if o.typ == nil {
			// Bytes: a heap address in them is a pointer the type
			// does not show.
			for p := o.addr; p+8 <= o.end; p += 8 {
				if v, _ := c.word(p); c.in.isHeap(v) {
					c.reject(p, "a heap address in an object without pointers")
					break
				}
			}
			continue
		}
		es := o.typ.size
		if o.typ.closure {
			code, _ := c.word(o.addr)
			name, pkg, ok := c.funcAt(code)
			if !ok {
				c.reject(o.addr, "a closure whose code the tool cannot find")
				continue
			}
			zero(o.sym, 0)
			reloc(o.sym, 0, name, 0, "")
			r := &o.sym.Relocs[len(o.sym.Relocs)-1]
			r.Text, r.Pkg = true, pkg
			// Its variables.
			for _, f := range o.typ.fields[1:] {
				c.fix(o.sym, f.off, o.addr+f.off, f.typ)
			}
			continue
		}
		for off := uint64(0); es > 0 && off+es <= o.end-o.addr; off += es {
			c.fix(o.sym, off, o.addr+off, o.typ)
		}
	}
}

func (c *conv) add(syms ...*ImageSym) { c.syms = append(c.syms, syms...) }

func zero(s *ImageSym, off uint64) { clear(s.Data[off : off+8]) }

func reloc(s *ImageSym, off uint64, sym string, add int64, kind string) {
	s.Relocs = append(s.Relocs, ImageReloc{Off: int64(off), Sym: sym, Add: add, Kind: kind})
}

// fix writes into s at off what the image needs for the value of type t
// at a: relocations for its pointers, and the objects they point to.
func (c *conv) fix(s *ImageSym, off, a uint64, t *rtype) {
	if resetType(t) {
		clear(s.Data[off : off+t.size])
		return
	}
	c.layout(t)
	if len(t.ptrs) == 0 && !t.ints {
		return
	}
	switch t.kind {
	case abi.Uintptr:
		if v, _ := c.word(a); c.in.isHeap(v) {
			c.reject(a, "a heap address in a uintptr")
		}
	case abi.String:
		p, _ := c.word(a)
		n, _ := c.word(a + 8)
		if p == 0 {
			return
		}
		zero(s, off)
		if n == 0 {
			return
		}
		if name, ok := c.str(a, p, n); ok {
			reloc(s, off, name, 0, "")
		}
	case abi.Slice, abi.Pointer, abi.UnsafePointer:
		p, _ := c.word(a)
		if p == 0 {
			return
		}
		zero(s, off)
		if name, add, ok := c.target(a, p, t.elem); ok {
			reloc(s, off, name, add, "")
		}
	case abi.Func:
		p, _ := c.word(a)
		if p == 0 {
			return
		}
		zero(s, off)
		if name, ok := c.funcval(a, p); ok {
			reloc(s, off, name, 0, "")
		}
	case abi.Chan:
		if p, _ := c.word(a); p != 0 {
			c.reject(a, "a channel")
		}
	case abi.Map:
		p, _ := c.word(a)
		if p == 0 {
			return
		}
		zero(s, off)
		if name, ok := c.mapSym(a, p, t); ok {
			reloc(s, off, name, 0, "")
		}
	case abi.Interface:
		tw, _ := c.word(a)
		dw, _ := c.word(a + 8)
		if tw == 0 {
			return
		}
		zero(s, off)
		var dyn *rtype
		if t.iface {
			name, it, ok := c.itab(a, tw)
			if !ok {
				return
			}
			reloc(s, off, name, 0, "itab")
			dyn = it
		} else {
			dt, err := c.typeAt(tw)
			if err != nil || dt.name == "" {
				c.reject(a, "an interface holding a type made at run time")
				return
			}
			reloc(s, off, "type:"+dt.name, 0, "type")
			dyn = dt
		}
		if dw == 0 {
			return
		}
		if dyn.tflag&abi.TFlagDirectIface != 0 {
			c.fix(s, off+8, a+8, dyn)
			return
		}
		zero(s, off+8)
		if name, add, ok := c.target(a+8, dw, dyn); ok {
			reloc(s, off+8, name, add, "")
		}
	case abi.Array:
		c.layout(t.elem)
		if len(t.elem.ptrs) == 0 && !t.elem.ints {
			return
		}
		for i := range t.len {
			c.fix(s, off+i*t.elem.size, a+i*t.elem.size, t.elem)
		}
	case abi.Struct:
		switch {
		case t.name == "sync.Pool":
			// The runtime empties pools at will; the image's are
			// empty, and not registered.
			for _, f := range t.fields {
				if f.name != "New" {
					clear(s.Data[off+f.off : off+f.off+f.typ.size])
				} else {
					c.fix(s, off+f.off, a+f.off, f.typ)
				}
			}
			return
		case t.name == "regexp.Regexp" && c.lazyRegexp(s, off, a, t):
			return
		case strings.HasPrefix(t.name, "internal/sync.HashTrieMap["):
			c.hashTrieMap(s, off, a, t)
			return
		case strings.HasPrefix(t.name, "weak.Pointer["):
			for p := a; p < a+t.size; p += 8 {
				if v, _ := c.word(p); v != 0 {
					c.reject(a, "a "+t.name[:strings.IndexByte(t.name, '[')]+", which depends on the run")
					return
				}
			}
			return
		}
		for _, f := range t.fields {
			c.fix(s, off+f.off, a+f.off, f.typ)
		}
	}
}

// lazyRegexp writes into s at off the compiled regexp.Regexp at a, of
// type t, without its programs, which the regexp package compiles again
// from the expression and mode when the program first uses them: the
// binary holds neither the programs nor the time to compile them.
func (c *conv) lazyRegexp(s *ImageSym, off, a uint64, t *rtype) bool {
	var prog, lazy *field
	n := 0
	for i := range t.fields {
		switch f := &t.fields[i]; f.name {
		case "prog":
			prog = f
		case "lazy":
			lazy = f
		case "onepass", "mode", "expr", "longest":
			n++
		}
	}
	if prog == nil || lazy == nil || n != 4 || lazy.typ.kind != abi.Pointer || lazy.typ.elem == nil {
		return false
	}
	if p, _ := c.word(a + prog.off); p == 0 {
		return false
	}
	if l, _ := c.word(a + lazy.off); l != 0 {
		return false
	}
	for _, f := range t.fields {
		switch f.name {
		case "prog", "onepass":
			zero(s, off+f.off)
		case "lazy":
			lt := f.typ.elem
			c.layout(lt)
			c.n++
			z := &ImageSym{Name: fmt.Sprintf("go:initimage.%d", c.n), Size: int64(lt.size), Data: make([]byte, lt.size), Pkg: s.Pkg, Type: lt.name}
			for _, p := range lt.ptrs {
				z.Ptrs = append(z.Ptrs, int64(p))
			}
			c.add(z)
			reloc(s, off+f.off, z.Name, 0, "")
		default:
			c.fix(s, off+f.off, a+f.off, f.typ)
		}
	}
	return true
}

// target returns the symbol and offset for pointer p, held at a, to a
// value of type t, if known.
func (c *conv) target(a, p uint64, t *rtype) (string, int64, bool) {
	if c.in.isHeap(p) {
		o, end := c.in.object(p)
		switch {
		case o == nil || o.fn < 0:
			c.reject(a, "a pointer to memory from before the initializers ran")
			return "", 0, false
		case c.in.fns[o.fn].kept:
			c.reject(a, "a pointer to an object of "+c.fnName(o.fn)+", which runs at startup")
			return "", 0, false
		case t != nil && (t.name == "internal/abi.Type" || t.name == "reflect.rtype"):
			c.reject(a, "a type made at run time")
			return "", 0, false
		}
		ob, ok := c.object(a, o, end)
		if !ok {
			return "", 0, false
		}
		return ob.sym.Name, int64(p - o.addr), true
	}
	s, off := c.in.symAt(p)
	sec := c.in.section(p)
	switch {
	case s == nil || sec == nil:
		c.reject(a, fmt.Sprintf("a pointer to %#x, outside the program's symbols", p))
		return "", 0, false
	case sec.exec:
		c.reject(a, "a pointer to code")
		return "", 0, false
	}
	return s.name, int64(off), true
}

// object returns the image's object for the one the initializers
// allocated at o.
func (c *conv) object(a uint64, o *allocRec, end uint64) (*obj, bool) {
	if ob := c.objs[o.addr]; ob != nil {
		return ob, true
	}
	var t *rtype
	if o.typ != 0 {
		var err error
		if t, err = c.typeAt(o.typ); err != nil {
			c.reject(a, fmt.Sprintf("an object whose type the tool cannot read (%v)", err))
			return nil, false
		}
		c.layout(t)
	}
	c.n++
	size := end - o.addr
	sym := &ImageSym{Name: fmt.Sprintf("go:initimage.%d", c.n), Size: int64(size), Data: slices.Clone(c.bytes(o.addr, size)), Pkg: c.in.fns[o.fn].pkg}
	if t != nil {
		sym.Type = t.name
		if t.size > 0 && len(t.ptrs) > 0 {
			for e := uint64(0); e+t.size <= size; e += t.size {
				for _, p := range t.ptrs {
					sym.Ptrs = append(sym.Ptrs, int64(e+p))
				}
			}
		}
	}
	ob := &obj{sym: sym, rec: o, addr: o.addr, end: end, typ: t}
	c.objs[o.addr] = ob
	c.add(sym)
	c.work = append(c.work, ob)
	return ob, true
}

// str returns a read-only symbol of the n bytes at p, which a string
// at a holds.
func (c *conv) str(a, p, n uint64) (string, bool) {
	if c.in.isHeap(p) {
		o, _ := c.in.object(p)
		switch {
		case o == nil || o.fn < 0:
			c.reject(a, "a string from before the initializers ran")
			return "", false
		case c.in.fns[o.fn].kept:
			c.reject(a, "a string of "+c.fnName(o.fn)+", which runs at startup")
			return "", false
		}
	}
	b := c.bytes(p, n)
	if b == nil {
		c.reject(a, fmt.Sprintf("a string at %#x, outside the program's memory", p))
		return "", false
	}
	if name, ok := c.strs[string(b)]; ok {
		return name, true
	}
	name := fmt.Sprintf("go:initimage.s%d", len(c.strs))
	c.strs[string(b)] = name
	c.add(&ImageSym{Name: name, Size: int64(n), Data: slices.Clone(b), RO: true, Align: 1})
	return name, true
}

// funcval returns the symbol for the func value p, held at a.
func (c *conv) funcval(a, p uint64) (string, bool) {
	if c.in.isHeap(p) {
		o, end := c.in.object(p)
		switch {
		case o == nil || o.fn < 0 || o.addr != p:
			c.reject(a, "a closure from before the initializers ran")
			return "", false
		case c.in.fns[o.fn].kept:
			c.reject(a, "a closure of "+c.fnName(o.fn)+", which runs at startup")
			return "", false
		}
		ob, ok := c.object(a, o, end)
		if !ok {
			return "", false
		}
		if ob.typ == nil || !ob.typ.closure {
			c.reject(a, "a closure the tool cannot read")
			return "", false
		}
		return ob.sym.Name, true
	}
	code, ok := c.word(p)
	if !ok {
		c.reject(a, "a func value outside the program's memory")
		return "", false
	}
	fn, pkg, ok := c.funcAt(code)
	if !ok {
		c.reject(a, "a func value whose code the tool cannot find")
		return "", false
	}
	key := fn + "\x00" + pkg
	if name, ok := c.fvals[key]; ok {
		return name, true
	}
	name := fmt.Sprintf("go:initimage.f%d", len(c.fvals))
	c.fvals[key] = name
	c.add(&ImageSym{Name: name, Size: 8, Data: make([]byte, 8), RO: true,
		Relocs: []ImageReloc{{Off: 0, Sym: fn, Text: true, Pkg: pkg}}})
	return name, true
}

// funcAt returns the function whose code starts at pc, and the package
// whose copy it is.
func (c *conv) funcAt(pc uint64) (name, pkg string, ok bool) {
	s, off := c.in.symAt(pc)
	sec := c.in.section(pc)
	if s == nil || off != 0 || sec == nil || !sec.exec {
		return "", "", false
	}
	return s.name, s.pkg, true
}

// itab returns the symbol of the itab at p, held at a, and its type.
func (c *conv) itab(a, p uint64) (string, *rtype, bool) {
	var inter, typ uint64
	var name string
	if s, off := c.in.symAt(p); s != nil && off == 0 && strings.HasPrefix(s.name, "go:itab.") {
		name = s.name
		inter, _ = c.word(p)
		typ, _ = c.word(p + 8)
	} else if it, ok := c.in.itabs[p]; ok {
		inter, typ = it[0], it[1]
	} else {
		c.reject(a, "an interface holding an itab the tool cannot find")
		return "", nil, false
	}
	t, err := c.typeAt(typ)
	it, err2 := c.typeAt(inter)
	if err != nil || err2 != nil || t.name == "" || it.name == "" {
		c.reject(a, "an interface holding a type made at run time")
		return "", nil, false
	}
	if name == "" {
		name = "go:itab." + t.name + "," + it.name
	}
	return name, t, true
}

// reject makes the initializers whose writes put what is at a in the
// image's state run at startup instead.
func (c *conv) reject(a uint64, why string) {
	why += " in " + c.where(a)
	var fns []int32
	if f, ok := c.writer[a&^7]; ok {
		fns = []int32{f}
	} else if o, _ := c.in.object(a); o != nil && o.fn >= 0 {
		fns = []int32{o.fn}
	} else if c.cur != nil {
		fns = c.cur.writers
	}
	for _, f := range fns {
		if _, ok := c.keep[f]; !ok && !c.in.fns[f].kept {
			c.keep[f] = why
		}
	}
	if len(fns) == 0 {
		c.unblamed = append(c.unblamed, why)
	}
}

func (c *conv) where(a uint64) string {
	if s, off := c.in.symAt(a); s != nil {
		if off == 0 {
			return s.name
		}
		return fmt.Sprintf("%s+%d", s.name, off)
	}
	if o, _ := c.in.object(a); o != nil {
		tn := "bytes"
		if o.typ != 0 {
			if t, err := c.typeAt(o.typ); err == nil && t.name != "" {
				tn = t.name
			}
		}
		return fmt.Sprintf("an object of %s (%s)+%d", c.fnName(o.fn), tn, a-o.addr)
	}
	return fmt.Sprintf("%#x", a)
}

func (c *conv) fnName(f int32) string {
	if f < 0 {
		return "the runtime"
	}
	fn := c.in.fns[f]
	return fn.pkg + "." + fn.name
}

func (c *conv) report(img *Image) {
	w := c.opt.Log
	if w == nil {
		return
	}
	in := c.in
	kept, effect := 0, 0
	byWhy := map[string]int{}
	for _, f := range in.fns {
		if !f.kept {
			continue
		}
		kept++
		if f.effect != "" {
			effect++
			byWhy["effect: "+f.effect]++
			continue
		}
		byWhy[whyKind(f.why)]++
	}
	var size, nobj int64
	for _, s := range img.Syms {
		size += s.Size
		if !s.Global {
			nobj++
		}
	}
	fmt.Fprintf(w, "native image: %d initializers, %d run at startup (%d for their effects); %d packages imaged; %d symbols, %d new, %d bytes\n",
		len(in.fns), kept, effect, len(img.Packages), len(img.Syms), nobj, size)
	if c.reach != nil {
		fmt.Fprintf(w, "native image: startup initializers reach %d globals and %d objects; %d symbols in the graph\n",
			len(c.reach.globals), len(c.reach.objs), len(c.graph.syms))
	}
	if in.frozen[0] > 0 {
		reads := 0
		for _, f := range in.fns {
			if f.effect == "frozen" {
				reads++
			}
		}
		fmt.Fprintf(w, "native image: the run closed %d ranges, %d objects alone; %d initializers read in them\n",
			in.frozen[0], in.frozen[1], reads)
	}
	for _, k := range slices.SortedFunc(maps.Keys(byWhy), func(a, b string) int { return byWhy[b] - byWhy[a] }) {
		fmt.Fprintf(w, "  %5d %s\n", byWhy[k], k)
	}
	for _, f := range in.fns {
		if f.kept && f.effect == "" {
			fmt.Fprintf(w, "keep %s.%s: %s\n", f.pkg, f.name, f.why)
		}
	}
	for i, f := range in.fns {
		if p, ok := c.paths[int32(i)]; ok && f.kept {
			fmt.Fprintf(w, "path %s.%s: %s\n", f.pkg, f.name, p)
		}
	}
	for _, u := range c.unblamed {
		fmt.Fprintf(w, "unblamed: %s\n", u)
	}
}

// whyKind is the kind of reason why, for counts.
func whyKind(why string) string {
	switch {
	case strings.Contains(why, " after "):
		return "writes over what a startup initializer wrote"
	case strings.HasPrefix(why, "writes into an object of"):
		return "writes into an object of a startup initializer"
	case strings.HasSuffix(why, "can reach at startup"):
		return "writes what a startup initializer can reach"
	case strings.HasPrefix(why, "reads ") && strings.Contains(why, "runs at startup can reach"):
		return "reads what a startup initializer can reach"
	case strings.HasPrefix(why, "sets "):
		return "sets a runtime setting"
	}
	for _, sep := range []string{" in ", " of ", ", which"} {
		if i := strings.Index(why, sep); i > 0 {
			why = why[:i]
		}
	}
	return why
}
