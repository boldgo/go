// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// Build-time evaluation of package initializers, one package at a time, in
// the order the linker runs them. A package evaluates if its initializer
// writes only its own globals and memory it allocated, reads only state
// whose value is known at build time, and does nothing whose effect
// depends on the machine or the environment. Anything else aborts it: its
// writes are undone and its globals become unknown to the packages after.

import (
	"fmt"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"time"
	"unsafe"

	"golang.org/x/tools/go/ssa"
)

// Abort stops the evaluation of a package.
type Abort struct {
	Reason string
	Pos    token.Pos
	Stack  []string
}

// targetError is a run-time error of the target program, which it may
// recover from, as opposed to an Abort or an interpreter failure.
type targetError string

func (e targetError) Error() string { return string(e) }

// uptr is an unsafe.Pointer: the cell and the pointer type it came from.
type uptr struct {
	p *value
	t types.Type
}

type undoRec struct {
	cell *value
	old  value
	m    value // a map, if not cell
	key  value
	had  bool
}

// Owner codes: index<<ownShift | flags.
const (
	ownFailed   = 1 // the package did not evaluate: the value is not known
	ownExtern   = 2 // set outside Go initialization: linker, runtime, -X
	ownInitOnly = 4 // only its package's initializer writes it
	ownShift    = 3
)

type censusState struct {
	i      *interpreter
	cur    int32
	curPkg *ssa.Package
	owner  map[*value]cellState
	maps   map[unsafe.Pointer]int32
	undo   []undoRec
	steps  int64
	budget int64
	top    *frame
	reads  map[int32]int
	xvars  map[*value]*ssa.Global
	pkgs   []*ssa.Package
	resid  []string
	// writes counts the writes of other packages' state, in the cells
	// fcells and the maps fmaps.
	writes map[int32]int
	fcells []*value
	fmaps  []fmap
	// startup is what an opaque value in the state of the package just
	// sealed holds.
	startup string
	xreads  map[*ssa.Global]bool
	nmaps   int
	nent    int
	mapit   bool
	// seq numbers packages in the order they were initialized; failed
	// lists the initializers that did not evaluate, which run at startup,
	// in that order, with the packages whose state they can reach.
	seq    map[int32]int32
	failed []failedInit
	// mapWalk and stored label, with 1 + an index in failed, the maps a
	// failed initializer's reach went through and the storage it writes;
	// pkgReach, the packages whose state a failed initializer run after
	// them can write.
	mapWalk  map[unsafe.Pointer]int32
	stored   map[*value]int32
	pkgReach []int32
	// startup lists the initializers of the current package left to run
	// at startup.
	startupFns []*ssa.Function
}

type failedInit struct {
	seq int32
	pkg *ssa.Package
	// fns, if not nil, are the only initializers of pkg run at startup,
	// after the image holds pkg's state.
	fns []*ssa.Function
	// reach holds the packages whose state it can write; via, the
	// failed initializers whose labeled state beyond them it can (see
	// walkReach).
	reach map[int32]bool
	via   intSet
}

// cellState is what the census knows of a cell: the package that owns it,
// with flags, and the failed initializer whose reach walked it first (1 +
// its index in failed, or 0).
type cellState struct {
	o    int32
	walk int32
}

func (s *censusState) ownerOf(c *value) (int32, bool) {
	st, ok := s.owner[c]
	return st.o, ok
}

var cs *censusState

// Census evaluates package initializers.
type Census struct {
	i     *interpreter
	index map[*ssa.Package]int32
	pkgs  []*ssa.Package
	// Budget is the instruction limit per package.
	Budget int64
	// Work reports whether a package has initialization work at startup
	// (default: all do).
	Work func(*ssa.Package) bool
	// Links holds, for each package, the packages it reaches by
	// //go:linkname rather than by import.
	Links map[*ssa.Package][]*ssa.Package
	// GlobalNames holds the linker's names of the globals //go:linkname
	// renames.
	GlobalNames map[*ssa.Global]string
	// LinkFuncs maps a function declared without a body to the function
	// //go:linkname gives it as its body.
	LinkFuncs map[*ssa.Function]*ssa.Function

	// Dropped lists the standard library state taken as written only by
	// initializers that the program writes elsewhere.
	Dropped []string

	extern   func(string) bool
	initOnly map[*ssa.Global]bool
	byPath   map[string]*ssa.Package
	effects  *effects
	// linked holds the globals //go:linkname gives other storage.
	linked map[*ssa.Global]bool
	// inits holds the link names of each package's initializers that run
	// at startup although the image holds the package's state.
	inits map[*ssa.Package][]string
}

// Result is the outcome of one package's initializer.
type Result struct {
	OK    bool
	Abort *Abort
	Steps int64
	Reads map[*ssa.Package]int // loads of other packages' state
	Cells int                  // cells reachable from the package's globals
	// Reach is the time spent finding what the initializer, left to
	// startup, can write.
	Reach time.Duration
	// Residual lists calls that must still run at startup, such as
	// registrations with the runtime, whose arguments are static.
	Residual []string
	// Startup says what the package's state holds that only its
	// initializer, run at startup, can compute.
	Startup string
	// Inits lists the package's initializers that still run at startup.
	Inits []string
	// Writes counts the writes of other packages' state: the image holds
	// them with those packages' state, so it holds both or neither.
	Writes map[*ssa.Package]int
	// XReads lists the strings read or written that the linker may set
	// with -X.
	XReads []*ssa.Global
	// Maps and MapEntries count the maps reachable from the package's
	// globals, which static data cannot hold as they are.
	Maps, MapEntries int
	// MapIter reports whether the initializer iterated over a map, whose
	// order differs from run to run.
	MapIter bool
}

// NewCensus prepares to evaluate the packages of prog. extern lists
// globals whose values are set outside Go initialization: linkname'd
// variables, and strings the linker may set with -X are in xvars.
func NewCensus(prog *ssa.Program, sizes types.Sizes, extern, xvars []*ssa.Global, externPkgs func(string) bool) *Census {
	i := &interpreter{
		prog:       prog,
		globals:    make(map[*ssa.Global]*value),
		sizes:      sizes,
		goroutines: 1,
	}
	if rt := prog.ImportedPackage("runtime"); rt != nil {
		i.runtimeErrorString = rt.Type("errorString").Object().Type()
	}
	reflInit(prog)
	c := &Census{i: i, index: make(map[*ssa.Package]int32), Budget: 500_000_000, extern: externPkgs, byPath: map[string]*ssa.Package{}, inits: map[*ssa.Package][]string{}}
	c.initOnly, c.Dropped = initOnlyGlobals(prog)
	all := prog.AllPackages()
	slices.SortFunc(all, func(a, b *ssa.Package) int { return strings.Compare(a.Pkg.Path(), b.Pkg.Path()) })
	for _, pkg := range all {
		c.byPath[pkg.Pkg.Path()] = pkg
		c.index[pkg] = int32(len(c.pkgs))
		c.pkgs = append(c.pkgs, pkg)
		for _, m := range pkg.Members {
			if v, ok := m.(*ssa.Global); ok {
				var cell value = huge{mustDeref(v.Type())}
				if cellCount(mustDeref(v.Type()), maxCells) <= maxCells {
					cell = zero(mustDeref(v.Type()))
				}
				i.globals[v] = &cell
			}
		}
	}
	syncMapInit(i)
	cs = &censusState{
		i:        i,
		cur:      -1,
		owner:    make(map[*value]cellState),
		maps:     make(map[unsafe.Pointer]int32),
		xvars:    make(map[*value]*ssa.Global),
		pkgs:     c.pkgs,
		seq:      make(map[int32]int32),
		mapWalk:  make(map[unsafe.Pointer]int32),
		stored:   make(map[*value]int32),
		pkgReach: make([]int32, len(c.pkgs)),
	}
	c.linked = map[*ssa.Global]bool{}
	for _, g := range extern {
		cs.seal(i.globals[g], c.index[g.Pkg]<<ownShift|ownFailed|ownExtern)
		c.linked[g] = true
	}
	for _, pkg := range c.pkgs {
		if externPkgs(pkg.Pkg.Path()) {
			for _, m := range pkg.Members {
				if g, ok := m.(*ssa.Global); ok {
					cs.seal(i.globals[g], c.index[pkg]<<ownShift|ownFailed|ownExtern)
				}
			}
		}
	}
	for _, g := range xvars {
		cs.xvars[i.globals[g]] = g
	}
	return c
}

// Init evaluates pkg's initializer. The initializers of the packages it
// imports must have been given to Init before.
func (c *Census) Init(pkg *ssa.Package) (res Result) {
	idx := c.index[pkg]
	s := cs
	s.cur, s.curPkg = idx, pkg
	s.undo = s.undo[:0]
	s.steps, s.budget = 0, c.Budget
	s.reads = make(map[int32]int)
	s.writes = make(map[int32]int)
	s.fcells, s.fmaps = nil, nil
	s.resid = nil
	s.startupFns = nil
	s.mapit = false
	s.xreads = map[*ssa.Global]bool{}
	s.top = nil
	s.seq[idx] = int32(len(s.seq))
	func() {
		defer func() {
			p := recover()
			if p == nil {
				return
			}
			if _, ok := p.(string); ok && showStack {
				fmt.Fprintf(os.Stderr, "%s: interpreter panic %q\n%s", pkg.Pkg.Path(), p, debug.Stack())
			}
			res.Abort = s.toAbort(p)
		}()
		call(c.i, nil, token.NoPos, pkg.Func("init"), nil)
	}()
	res.Steps = s.steps
	res.Residual = s.resid
	res.MapIter = s.mapit
	for g := range s.xreads {
		res.XReads = append(res.XReads, g)
	}
	slices.SortFunc(res.XReads, func(a, b *ssa.Global) int { return strings.Compare(a.RelString(nil), b.RelString(nil)) })
	res.Reads = make(map[*ssa.Package]int)
	for o, n := range s.reads {
		res.Reads[c.pkgs[o]] = n
	}
	flag := int32(0)
	if res.Abort != nil {
		for k := len(s.undo) - 1; k >= 0; k-- {
			u := &s.undo[k]
			if u.cell != nil {
				*u.cell = u.old
			} else {
				mapRestore(u.m, u.key, u.old, u.had)
			}
		}
		flag = ownFailed
		// An extern package's initializer writes only its own state,
		// which no initializer reads at build time.
		w, known := writesOf(pkg.Pkg.Path())
		switch {
		case c.Work != nil && !c.Work(pkg) || c.extern(pkg.Pkg.Path()):
		case !known || len(w) > 0:
			s.failed = append(s.failed, failedInit{seq: s.seq[idx], pkg: pkg})
		}
	} else {
		res.OK = true
		if len(s.startupFns) > 0 {
			for _, fn := range s.startupFns {
				res.Inits = append(res.Inits, initLinkName(fn))
			}
			c.inits[pkg] = res.Inits
			s.failed = append(s.failed, failedInit{seq: s.seq[idx], pkg: pkg, fns: s.startupFns})
		}
	}
	before := len(s.owner)
	s.nmaps, s.nent = 0, 0
	s.startup = ""
	// State reachable from both init-only and other globals is not
	// init-only: seal the others first.
	for _, only := range []bool{false, true} {
		for _, m := range pkg.Members {
			if g, ok := m.(*ssa.Global); ok && c.initOnly[g] == only {
				o := idx<<ownShift | flag
				if only && flag == 0 {
					o |= ownInitOnly
				}
				s.seal(c.i.globals[g], o)
			}
		}
	}
	res.Startup = s.startup
	if res.OK {
		// What the package stored in other packages' state is theirs.
		for _, cell := range s.fcells {
			s.sealValue(*cell, s.owner[cell].o)
		}
		for _, f := range s.fmaps {
			s.sealEntries(f.m, f.o)
		}
		res.Writes = make(map[*ssa.Package]int)
		for o, n := range s.writes {
			res.Writes[c.pkgs[o]] = n
		}
	}
	if len(s.failed) > 0 && s.failed[len(s.failed)-1].pkg == pkg && (flag != 0 || s.failed[len(s.failed)-1].fns != nil) {
		fns := s.failed[len(s.failed)-1].fns
		t := time.Now()
		defer func() { res.Reach = time.Since(t) }()
		info := c.effectReach(idx, fns)
		if w, ok := writesOf(pkg.Pkg.Path()); ok && fns == nil {
			r := map[int32]bool{idx: true}
			for _, p := range w {
				if !strings.HasSuffix(p, "/") {
					if q := c.byPath[p]; q != nil {
						r[c.index[q]] = true
					}
					continue
				}
				for path, q := range c.byPath {
					if strings.HasPrefix(path, p) {
						r[c.index[q]] = true
					}
				}
			}
			s.failed[len(s.failed)-1].reach = r
			s.walkReach(len(s.failed)-1, nil, nil, nil)
		} else {
			s.failed[len(s.failed)-1].reach = info.pkgs
			s.walkReach(len(s.failed)-1, info.globals, info.sglobals, info.rglobals)
		}
	}
	res.Cells = len(s.owner) - before
	res.Maps, res.MapEntries = s.nmaps, s.nent
	// The log of the largest initializer would stay for the rest.
	s.undo = nil
	s.fcells, s.fmaps = nil, nil
	s.cur, s.curPkg = -1, nil
	return res
}

func (s *censusState) toAbort(p any) *Abort {
	a, ok := p.(*Abort)
	if !ok {
		var msg string
		switch p := p.(type) {
		case targetPanic:
			msg = "panic: " + toString(p.v)
		case targetError:
			msg = "run-time error: " + string(p)
		case runtime.Error:
			msg = "run-time error: " + p.Error()
		case string:
			msg = "interp: " + p
		case exitPanic:
			msg = "os.Exit"
		default:
			msg = fmt.Sprintf("interp: %T %v", p, p)
		}
		a = &Abort{Reason: msg}
	}
	if a.Stack == nil {
		s.where(a)
	}
	return a
}

// where records the stack of the census's interpretation in a.
func (s *censusState) where(a *Abort) {
	for fr := s.top; fr != nil && len(a.Stack) < 12; fr = fr.caller {
		pos := token.NoPos
		if fr.instr != nil {
			pos = fr.instr.Pos()
		}
		if a.Pos == token.NoPos {
			a.Pos = pos
		}
		a.Stack = append(a.Stack, fr.fn.String()+loc(fr.fn.Prog.Fset, pos))
	}
}

// initWrites lists standard packages whose initializers, which the census
// cannot run, write only their own state and that of the packages listed.
// A path ending in a slash stands for the packages under it.
var initWrites = map[string][]string{
	"context":              nil,
	"internal/bytealg":     nil,
	"internal/godebug":     nil,
	"internal/reflectlite": nil,
	"math":                 nil,
	"math/big":             nil,
	"os":                   {"internal/poll"},
	"reflect":              nil,
	"syscall":              nil,
	"time":                 nil,
	// GODEBUG settings, registrations of implementations, and the
	// self-tests of FIPS mode, which compute and may fill tables of the
	// module lazily.
	"crypto/fips140":               {"internal/godebug"},
	"crypto/internal/fips140":      {"internal/godebug"},
	"crypto/internal/fips140/":     {"crypto/internal/fips140/", "crypto/internal/impl", "internal/godebug"},
	"crypto/internal/fips140deps/": {"internal/godebug"},
}

// writesOf returns what initWrites says the initializer of path writes,
// besides its own state.
func writesOf(path string) ([]string, bool) {
	if w, ok := initWrites[path]; ok {
		return w, true
	}
	for p, w := range initWrites {
		if strings.HasSuffix(p, "/") && strings.HasPrefix(path, p) {
			return w, true
		}
	}
	return nil, false
}

func abortf(format string, args ...any) {
	a := &Abort{Reason: fmt.Sprintf(format, args...)}
	if cs != nil {
		cs.where(a)
	}
	panic(a)
}

func (s *censusState) pkgName(o int32) string { return s.pkgs[o>>ownShift].Pkg.Path() }

// wcell checks and records a write to cell.
func wcell(cell *value) {
	s := cs
	if s == nil || s.cur < 0 {
		return
	}
	if g := s.xvars[cell]; g != nil {
		s.xreads[g] = true
	}
	if o, ok := s.ownerOf(cell); ok {
		if o&ownExtern != 0 {
			// The image does not hold it: see [Census.Image].
			abortf("writes state of %s set outside initialization", s.pkgName(o))
		}
		if o>>ownShift != s.cur {
			s.foreign(o, cell, nil)
			s.fcells = append(s.fcells, cell)
		}
	}
	s.undo = append(s.undo, undoRec{cell: cell, old: *cell})
}

// foreign checks a write of the state of the package o, which, as a
// registration does, the image holds with o's state.
func (s *censusState) foreign(o int32, cell *value, m unsafe.Pointer) {
	switch {
	case o&ownFailed != 0:
		abortf("writes state of %s, not initialized at build time", s.pkgName(o))
	case o&ownInitOnly != 0:
		abortf("writes state of %s, which only its initializer writes", s.pkgName(o))
	}
	s.interfere(o, cell, m)
	s.writes[o>>ownShift]++
}

// rcell checks a load from cell.
func rcell(cell *value) {
	s := cs
	if s == nil || s.cur < 0 {
		return
	}
	if g := s.xvars[cell]; g != nil {
		s.xreads[g] = true
	}
	o, ok := s.ownerOf(cell)
	if !ok || o>>ownShift == s.cur {
		return
	}
	if o&ownFailed != 0 {
		if o&ownExtern != 0 {
			abortf("reads state of %s set outside initialization", s.pkgName(o))
		}
		abortf("reads state of %s, not initialized at build time", s.pkgName(o))
	}
	s.interfere(o, cell, nil)
	s.reads[o>>ownShift]++
}

// rcells checks loads of the cells of s.
func rcells(s []value) {
	if cs == nil || cs.cur < 0 {
		return
	}
	for k := range s {
		rcell(&s[k])
	}
}

func mapPtr(m value) unsafe.Pointer {
	switch m := m.(type) {
	case map[value]value:
		return *(*unsafe.Pointer)(unsafe.Pointer(&m))
	case *hashmap:
		return unsafe.Pointer(m)
	}
	return nil
}

// wmap checks and records a write of key in map m.
func wmap(m value, key value) {
	s := cs
	if s == nil || s.cur < 0 {
		return
	}
	if o, ok := s.maps[mapPtr(m)]; ok && o>>ownShift != s.cur {
		s.foreign(o, nil, mapPtr(m))
		s.fmaps = append(s.fmaps, fmap{m, o})
	}
	var old value
	had := false
	switch m := m.(type) {
	case map[value]value:
		old, had = m[key]
	case *hashmap:
		old = m.lookup(key.(hashable))
		had = old != nil
	}
	s.undo = append(s.undo, undoRec{m: m, key: key, old: old, had: had})
}

// rmap checks a read of map m.
func rmap(m value) {
	s := cs
	if s == nil || s.cur < 0 {
		return
	}
	if mapPtr(m) == nil {
		return
	}
	o, ok := s.maps[mapPtr(m)]
	if !ok || o>>ownShift == s.cur {
		return
	}
	if o&ownFailed != 0 {
		abortf("reads a map of %s, not initialized at build time", s.pkgName(o))
	}
	s.interfere(o, nil, mapPtr(m))
	s.reads[o>>ownShift]++
}

// interfere stops a use of cell or map m, state of the package o, that an
// initializer run at startup between o's and the current one can reach.
func (s *censusState) interfere(o int32, cell *value, m unsafe.Pointer) {
	if o&ownInitOnly != 0 {
		return
	}
	l := s.pkgReach[o>>ownShift]
	if l == 0 && cell != nil {
		l = s.reachLabel(cell)
	}
	if l == 0 && m != nil {
		l = s.mapWalk[m]
	}
	if l != 0 {
		abortf("reads state of %s, which %s's initializer, run at startup, can reach", s.pkgName(o), s.failed[l-1].pkg.Pkg.Path())
	}
}

// after reports whether f runs at startup after the initializer of the
// package numbered seq, whose state the image holds: f's own package's
// state counts if f runs after the image holds it.
func (f *failedInit) after(seq int32) bool {
	return f.seq > seq || f.seq == seq && f.fns != nil
}

// walkReach labels the cells and maps that the initializer failed[n], run
// at startup, can write: through globals, whose address it lets out, in
// the storage of sglobals, which it stores to, or through the pointers in
// rglobals, which it loads. What it labels is state of packages
// initialized before it, and its own if it runs after the image holds
// that, which interfere checks.
//
// No initializer evaluated after failed[n] reads or writes what it labels
// (interfere stops it), so that state stays as it is: a later walk stops
// where an earlier one went and takes over the earlier initializer's
// labels in its via set, as if it could write all the earlier one can.
// That keeps the work linear in the state. The over-approximation only
// matters to writers.
func (s *censusState) walkReach(n int, globals, sglobals, rglobals []*ssa.Global) {
	f := &s.failed[n]
	label := int32(n + 1)
	f.via = f.via.set(n)
	join := func(l int32) {
		if l != label {
			f.via = f.via.or(s.failed[l-1].via)
		}
	}
	// seen holds the cells without an owner it went through.
	seen := map[*value]bool{}
	// work holds values in cells it can write; inline, values whose own
	// storage it cannot, as in rglobals, interfaces and maps.
	var work, inline []value
	cell := func(c *value) {
		if c == nil {
			return
		}
		st, ok := s.owner[c]
		switch {
		case !ok:
			if seen[c] {
				return
			}
			seen[c] = true
		case st.walk != 0:
			join(st.walk)
			return
		default:
			st.walk = label
			s.owner[c] = st
		}
		work = append(work, *c)
	}
	mp := func(p unsafe.Pointer) bool {
		if p == nil {
			return false
		}
		if l := s.mapWalk[p]; l != 0 {
			join(l)
			return false
		}
		s.mapWalk[p] = label
		return true
	}
	for _, g := range globals {
		cell(s.i.globals[g])
	}
	var own func(c *value)
	own = func(c *value) {
		if st, ok := s.owner[c]; ok && kept(st.o) {
			if l := s.stored[c]; l != 0 {
				join(l)
			} else {
				s.stored[c] = label
			}
		}
		switch x := (*c).(type) {
		case structure:
			for k := range x {
				own(&x[k])
			}
		case array:
			for k := range x {
				own(&x[k])
			}
		}
	}
	for _, g := range sglobals {
		own(s.i.globals[g])
	}
	for _, g := range rglobals {
		inline = append(inline, *s.i.globals[g])
	}
	for len(work) > 0 || len(inline) > 0 {
		var v value
		ro := len(work) == 0
		if ro {
			v, inline = inline[len(inline)-1], inline[:len(inline)-1]
		} else {
			v, work = work[len(work)-1], work[:len(work)-1]
		}
		switch v := v.(type) {
		case *value:
			cell(v)
		case structure:
			for k := range v {
				if ro {
					inline = append(inline, v[k])
				} else {
					cell(&v[k])
				}
			}
			if t := syncEntries(v); t != nil {
				work = append(work, t.h)
			}
		case array:
			for k := range v {
				if ro {
					inline = append(inline, v[k])
				} else {
					cell(&v[k])
				}
			}
		case []value:
			v = v[:cap(v)]
			for k := range v {
				cell(&v[k])
			}
		case iface:
			inline = append(inline, v.v)
		case *closure:
			if v != nil {
				inline = append(inline, v.Env...)
			}
		case uptr:
			cell(v.p)
		case map[value]value:
			if v != nil && mp(mapPtr(v)) {
				for k, e := range v {
					inline = append(inline, k, e)
				}
			}
		case *hashmap:
			if v != nil && mp(mapPtr(v)) {
				for _, e := range v.entries() {
					for ; e != nil; e = e.next {
						inline = append(inline, e.key, e.value)
					}
				}
			}
		}
	}
	for p := range f.reach {
		if seq, ok := s.seq[p]; ok && f.after(seq) && s.pkgReach[p] == 0 {
			s.pkgReach[p] = label
		}
	}
}

// kept reports whether a failed initializer's reach counts state of owner
// o: state a failed initializer or only its own writes is not in the
// image.
func kept(o int32) bool {
	return o&(ownFailed|ownInitOnly) == 0
}

// reachLabel returns the label of a failed initializer that can write
// cell c, or 0.
func (s *censusState) reachLabel(c *value) int32 {
	st, ok := s.owner[c]
	if !ok || !kept(st.o) {
		return 0
	}
	if st.walk != 0 {
		return st.walk
	}
	return s.stored[c]
}

// reaches reports whether the initializer failed[n] may write cell c.
func (s *censusState) reaches(n int, c *value) bool {
	st, ok := s.owner[c]
	if !ok || !kept(st.o) {
		return false
	}
	via := s.failed[n].via
	return st.walk != 0 && via.has(int(st.walk-1)) || s.stored[c] != 0 && via.has(int(s.stored[c]-1))
}

// intSet is a set of small integers.
type intSet []uint64

func (b intSet) set(i int) intSet {
	for len(b) <= i/64 {
		b = append(b, 0)
	}
	b[i/64] |= 1 << (i % 64)
	return b
}

func (b intSet) has(i int) bool {
	return i/64 < len(b) && b[i/64]&(1<<(i%64)) != 0
}

func (b intSet) or(c intSet) intSet {
	for len(b) < len(c) {
		b = append(b, 0)
	}
	for i, w := range c {
		b[i] |= w
	}
	return b
}

func mapRestore(m, key, old value, had bool) {
	switch m := m.(type) {
	case map[value]value:
		if had {
			m[key] = old
		} else {
			delete(m, key)
		}
	case *hashmap:
		if had {
			m.insert(key.(hashable), old)
		} else {
			m.delete(key.(hashable))
		}
	}
}

type fmap struct {
	m value
	o int32
}

// sealEntries gives the cells reachable from the entries of map m to
// owner o, unless they have one.
func (s *censusState) sealEntries(m value, o int32) {
	switch m := m.(type) {
	case map[value]value:
		for k, e := range m {
			s.sealValue(k, o)
			s.sealValue(e, o)
		}
	case *hashmap:
		for _, e := range m.entries() {
			for ; e != nil; e = e.next {
				s.sealValue(e.key, o)
				s.sealValue(e.value, o)
			}
		}
	}
}

// seal gives the cells reachable from cell to owner o, unless they have
// one.
func (s *censusState) seal(cell *value, o int32) {
	if _, ok := s.owner[cell]; ok {
		return
	}
	if x, ok := (*cell).(opaque); ok {
		s.owner[cell] = cellState{o: o | ownFailed | ownExtern}
		s.startup = x.what
		return
	}
	s.owner[cell] = cellState{o: o}
	s.sealValue(*cell, o)
}

func (s *censusState) sealValue(v value, o int32) {
	switch v := v.(type) {
	case *value:
		if v != nil {
			s.seal(v, o)
		}
	case structure:
		for k := range v {
			s.seal(&v[k], o)
		}
		if t := syncEntries(v); t != nil && !t.cache {
			s.sealValue(t.h, o)
		}
	case array:
		for k := range v {
			s.seal(&v[k], o)
		}
	case []value:
		v = v[:cap(v)]
		for k := range v {
			s.seal(&v[k], o)
		}
	case iface:
		s.sealValue(v.v, o)
	case *closure:
		if v != nil {
			for _, e := range v.Env {
				s.sealValue(e, o)
			}
		}
	case uptr:
		if v.p != nil {
			s.seal(v.p, o)
		}
	case map[value]value:
		if v == nil {
			return
		}
		p := mapPtr(v)
		if _, ok := s.maps[p]; ok {
			return
		}
		s.maps[p] = o
		s.nmaps++
		s.nent += len(v)
		for k, e := range v {
			s.sealValue(k, o)
			s.sealValue(e, o)
		}
	case *hashmap:
		if v == nil {
			return
		}
		p := mapPtr(v)
		if _, ok := s.maps[p]; ok {
			return
		}
		s.maps[p] = o
		s.nmaps++
		s.nent += v.len()
		for _, e := range v.entries() {
			for ; e != nil; e = e.next {
				s.sealValue(e.key, o)
				s.sealValue(e.value, o)
			}
		}
	}
}

// step counts an instruction against the budget.
func step() {
	s := cs
	s.steps++
	if s.steps > s.budget {
		abortf("over the instruction budget")
	}
}

// skipCall reports whether a call to fn is another package's initializer,
// which has already run.
func skipCall(fn *ssa.Function) bool {
	if cs == nil || cs.curPkg == nil || fn.Pkg != cs.curPkg {
		return cs != nil && cs.curPkg != nil && fn.Synthetic == "package initializer"
	}
	return fn.Synthetic == "" && fn.Parent() == nil && strings.HasPrefix(fn.Name(), "init#") && cs.startupInit(fn)
}

// startupInits are the initializers, by package path and file, whose work
// is for the runtime or the process rather than the program's state: an
// image leaves them to run at startup. What they can write, by the effect
// analysis, is state no initializer may read at build time.
var startupInits = map[string]bool{
	"syscall rlimit.go":           true, // raises the open file limit
	"sync pool.go":                true, // registers the pool cleanup
	"sync runtime.go":             true, // checks notifyList's size
	"internal/godebug godebug.go": true, // registers the GODEBUG updates
}

// startupInit reports whether the current package's initializer fn runs
// at startup instead of now. An initializer after such a one cannot run
// now: it would run before it at startup.
func (s *censusState) startupInit(fn *ssa.Function) bool {
	if startupInits[fn.Pkg.Pkg.Path()+" "+filepath.Base(fn.Prog.Fset.Position(fn.Pos()).Filename)] {
		s.startupFns = append(s.startupFns, fn)
		return true
	}
	if len(s.startupFns) > 0 {
		abortf("%s runs after %s, which runs at startup", fn.Name(), s.startupFns[0].Name())
	}
	return false
}

// initLinkName is the linker's name, in its package, of the initializer
// fn, init#N: the compiler numbers a package's initializers from 0 in the
// same order.
func initLinkName(fn *ssa.Function) string {
	n, err := strconv.Atoi(strings.TrimPrefix(fn.Name(), "init#"))
	if err != nil || n < 1 {
		panic("initimage: initializer " + fn.Name())
	}
	return "init." + strconv.Itoa(n-1)
}

func isPkg(fn *ssa.Function, paths ...string) bool {
	if fn.Pkg == nil {
		return false
	}
	p := fn.Pkg.Pkg.Path()
	for _, x := range paths {
		if p == x || strings.HasSuffix(x, "/") && strings.HasPrefix(p, x) {
			return true
		}
	}
	return false
}
