// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

// What the code an initializer that runs at startup reaches can write.
// The compiler summarizes each function's effects (cmd/internal/effsum):
// what it writes and exposes of the memory its params, closure context,
// globals and calls' results point to, and how those flow into its
// results, calls' arguments and the func values it calls. The capture
// link writes the summaries of the functions it keeps next to the graph.
//
// This composes them bottom up over the call graph, each call to every
// function it can call (a static callee, the methods of the types in
// interfaces of the name and type, the functions of the type of a func
// value), into what each function and its callees write of the globals
// it refers to. A function without a summary, or one it cannot follow,
// exposes what its arguments point to, but for machine code that writes
// nothing but its stack. What the code reached writes of a global is
// then the memory at the written depths from it (needWalk).

import (
	"bufio"
	"cmd/internal/effsum"
	"cmp"
	"encoding/binary"
	"fmt"
	"internal/abi"
	"io"
	"maps"
	"os"
	"runtime"
	"slices"
	"strings"
	"time"

	"golang.org/x/arch/x86/x86asm"
)

// fxEff is what a function can write of the memory of one of its roots:
// the depths it writes, and the least it exposes, from which every depth
// counts as written (-1 for none).
type fxEff struct {
	w effsum.Depths
	e int
}

func (x *fxEff) add(w effsum.Depths, e int) bool {
	changed := false
	if x.w|w != x.w {
		x.w |= w
		changed = true
	}
	if e >= 0 && (x.e < 0 || e < x.e) {
		x.e = e
		changed = true
	}
	return changed
}

func (x fxEff) none() bool { return x.w == 0 && x.e < 0 }

// depths returns every depth x writes.
func (x fxEff) depths() effsum.Depths {
	d := x.w
	if x.e >= 0 {
		d.AddFrom(x.e)
	}
	return d
}

// tEff is what code writes of a value, and what it writes of it only
// while an interface in its memory holds some type: by typeKey.
type tEff struct {
	fxEff
	typed map[uint64]fxEff
}

// typeKey is the type t held by the interface at depth d of a value.
func typeKey(t uint32, d int) uint64 { return uint64(t) | uint64(d)<<32 }

// maxTypeDepth bounds the depth of the interfaces types are kept for.
const maxTypeDepth = 3

func (x *tEff) addTyped(k uint64, e fxEff) bool {
	if e.none() || covers(x.fxEff, e) {
		return false
	}
	if x.typed == nil {
		x.typed = map[uint64]fxEff{}
	}
	old, ok := x.typed[k]
	if !ok {
		old.e = -1
	}
	if old.add(e.w, e.e) {
		x.typed[k] = old
		return true
	}
	return false
}

// covers reports whether x writes all e does.
func covers(x, e fxEff) bool {
	return e.w&^x.depths() == 0 && (e.e < 0 || x.e >= 0 && x.e <= e.e)
}

func (x *tEff) addAll(o tEff) bool {
	changed := x.add(o.w, o.e)
	for k, e := range o.typed {
		if x.addTyped(k, e) {
			changed = true
		}
	}
	return changed
}

// holding returns what x writes of a value that holds only the types ts.
func (x tEff) holding(ts typeSet) tEff {
	if ts.top || len(x.typed) == 0 {
		return x
	}
	y := tEff{fxEff: x.fxEff}
	for k, e := range x.typed {
		if k>>32 != 0 || ts.has(uint32(k)) {
			y.addTyped(k, e)
		}
	}
	return y
}

// addHolding adds to x what o writes of a value that holds only the
// types ts.
func (x *tEff) addHolding(o tEff, ts typeSet) bool {
	return x.addAll(o.holding(ts))
}

// allTypes in a set of typeKeys stands for all of them.
const allTypes = ^uint64(0)

// writesThrough adds to x what pe writes of a value rel relates x's to.
// An interface at a depth of the value is one at the depth of x's the
// pair relates it to, unless a conversion can have put it there: conv.
func (x *tEff) writesThrough(rel *effsum.Rel, pe tEff, conv map[uint64]bool) bool {
	changed := x.fxEff.writesThrough(rel, pe.fxEff)
	if len(pe.typed) == 0 {
		return changed
	}
	if rel.Over != 0 {
		o := effsum.Rel{Over: rel.Over, OverX: rel.OverX}
		if x.fxEff.writesThrough(&o, pe.all()) {
			changed = true
		}
	}
	rel.Each(func(rx, fl int, sat bool) {
		var one effsum.Rel
		one.Add(rx, fl)
		for k, e := range pe.typed {
			t, d := uint32(k), int(k>>32)
			// The memory at depth d is, or holds a copy of what is
			// in, the root's at d+rx.
			keep := !sat && !conv[k] && !conv[allTypes] && fl <= d+1 && d+rx >= 0 && d+rx <= maxTypeDepth
			if keep {
				var m fxEff
				m.e = -1
				if m.writesThrough(&one, e) && x.addTyped(typeKey(t, d+rx), m) {
					changed = true
				}
			} else if x.fxEff.writesThrough(&one, e) {
				changed = true
			}
		}
	})
	return changed
}

// dropTypes0 drops what x writes while the value itself is an interface
// that holds a type: for a value that is not one.
func (x *tEff) dropTypes0() {
	for k := range x.typed {
		if k>>32 == 0 {
			delete(x.typed, k)
		}
	}
}

// all is every depth x writes, whatever the value holds.
func (x tEff) all() fxEff {
	a := x.fxEff
	for _, e := range x.typed {
		a.add(e.w, e.e)
	}
	return a
}

// Keys of a function's roots: its callers see params, the context,
// globals and nodes; a local is only the function's.
const (
	keyParam  = 1 << 32
	keyCtx    = 2 << 32
	keyGlobal = 3 << 32
	keyLocal  = 4 << 32 // a local the function's root of the index is
	keyNode   = 5 << 32 // a node: what a function's result points to
)

// An rnode is what the result j of a function or set points to, of the
// memory its callers cannot see otherwise.
type rnode struct {
	f *fxFunc
	j int
}

// node returns the key of the node of f's result j.
func (x *effects) node(f *fxFunc, j int) uint64 {
	n := rnode{f, j}
	i, ok := x.nodeIdx[n]
	if !ok {
		i = uint32(len(x.nodes))
		x.nodes = append(x.nodes, n)
		x.nodeIdx[n] = i
	}
	return keyNode | uint64(i)
}

// relMap relates a value to the roots of a function, by key.
type relMap map[uint64]effsum.Rel

func (m relMap) widen() bool {
	changed := false
	for k, r := range m {
		w := r
		w.Widen()
		if w != r {
			m[k] = w
			changed = true
		}
	}
	return changed
}

// A function summarized more than widenAfter times is in a cycle whose
// relations go deeper each time round: its summary then relates and
// writes every depth deeper than the least it has, so that it converges.
const widenAfter = 8

func (f *fxFunc) widen() {
	for _, m := range f.res {
		if m.widen() {
			f.resVer++
		}
	}
	for _, m := range f.resG {
		m.widen()
	}
	for _, m := range f.ps {
		if m.widen() {
			f.gen++
			f.psGen++
		}
	}
	f.widenRel()
	for i := range f.params {
		f.params[i].widen()
	}
	f.ctx.widen()
	for k, e := range f.ge {
		e.w.Widen()
		f.ge[k] = e
	}
	for k, e := range f.ne {
		e.w.Widen()
		f.ne[k] = e
	}
}

func (t *tEff) widen() {
	t.w.Widen()
	for k, e := range t.typed {
		e.w.Widen()
		t.typed[k] = e
	}
}

func (m relMap) add(k uint64, r effsum.Rel) bool {
	if r.Empty() {
		return false
	}
	old, ok := m[k]
	if !ok {
		m[k] = r
		return true
	}
	if old.Union(&r) {
		m[k] = old
		return true
	}
	return false
}

// fxFunc is a function with a summary, or the set of the functions a call
// can call.
type fxFunc struct {
	id    uint32
	s     *effsum.Summary // nil without a summary the composition can use
	syms  []uint32        // the summary's symbols in the graph
	calls []*fxFunc       // what each call can call; nil: nothing

	// A set's functions with a summary, and whether it has some without
	// one whose code writes, or writes nothing but its stack.
	members          []*fxFunc
	writes, readOnly bool

	// For a set of an interface's methods, the types each of its
	// functions is the method of, and those without a summary.
	recv map[uint32][]uint32
	bare []bareFunc

	// The dynamic types of each call's args, as far as known, and the
	// interfaces f's conversions can put in the memory of each sink.
	argTypes map[[2]int]typeSet
	conv     map[sinkKey]map[uint64]bool
	resolve  map[sinkKey]bool

	// What the function and its callees write: of its params, its
	// context and the globals it refers to; and what its results hold.
	params []tEff
	ctx    tEff
	res    []relMap
	ge     map[uint32]fxEff

	// What the function's results are of the globals it refers to, and
	// what its callers write of what its results point to.
	resG   []relMap
	demand []tEff
	// For the log, the caller that first made each demand grow, and the
	// sink that first made what f writes of a call's result grow.
	demandBy []*fxFunc
	drWhy    map[int]string

	// The dynamic types each result can hold.
	rtypes []typeSet

	// What the function stores in the memory of globals of its own
	// globals and nodes, by the global or node stored.
	st map[uint64]map[stKey]effsum.Rel

	// What the function and its callees store in the memory of its
	// params and context; what they write of nodes; and whether the
	// memory each result points to can be other than the result's.
	ps     map[psKey]relMap
	ne     map[uint32]fxEff
	shared []bool
	sx     relMap // what it stores where other code can have it

	// For each local by its root: where its storage is, in what memory
	// at what depth of which root; and the least depth of its memory
	// other code can reach. rel holds what is stored in it.
	alias map[int][]aliasRef
	lexp  map[int]int
	local map[int]int // the root of each local

	// The closures the function makes, at their sinks; whether code the
	// composition does not follow can call it; and whether only
	// closures the composition sees can make it.
	makes   []sinkKey
	made    []madeClosure
	open    bool
	ctxMade bool
	statics map[uint32]bool

	// At each call of a function value that comes from f's params, the
	// functions it can be but theirs: f's callers write the contexts of
	// those, at their calls, by funcArgs, the functions they give such
	// params, funcParams, by the params' signatures.
	ctxAt      map[int]*fxFunc
	funcParams map[int]string
	funcArgs   []funcArg

	// Whether resolving its stores did not converge: it exposes what it
	// stores.
	storesExposed bool
	// The memory of params where it stores too much to follow, and
	// exposes what it stores instead.
	psWide map[psKey]bool
	// How many times what it stores in its params' memory grew.
	psGrowths int
	// How many times it was summarized.
	passes int

	// The summary, indexed: each root's key (0 for a call's result), the
	// flows into each sink, the root of each call's result, whether f has
	// each call's results, and what each call's result is in terms of f's
	// roots.
	keys       []uint64
	sinks      map[sinkKey][]flowRef
	storeSinks []sinkKey
	results    map[[2]int]int
	hasResult  []bool
	rel        []relMap

	// What flows into the sinks the composition asked for, while f's
	// component is composed; and how many times res grew.
	sc     *sinkCache
	resVer uint32

	// Generations of what resolving f's stores reads of f, and of what
	// its callers' resolving reads of it; what the last resolving that
	// changed nothing of f exposed, and what it read; and each root's
	// keys in order, as far as they are known.
	gen, psGen uint64
	stores     *storeCache
	relKeys    [][]uint64

	callers         []*fxFunc
	index, low, scc int32
	onStack, queued bool
}

type sinkKey struct{ kind, a, b int }

type storeCache struct {
	in      storeInputs
	exposed relMap
}

type storeInputs struct {
	gen, callees uint64
	all          bool
}

// A sinkCache keeps what flows into a function's sinks up to date as what
// its roots hold grows: recomputing them each time the function was
// summarized cost one with many calls whose args come through a local
// what the local holds times its calls, on every pass.
type sinkCache struct {
	m    map[sinkKey]relMap
	from map[int][]sinkFlow  // what each root flows into
	pass map[int][]sinkKey   // the sinks whose relations are each root's
	same map[string]*sinkVal // what the same flows feed, by flowsKey
	log  []rootKey           // what roots gained since m was brought up to date
	seen []uint32            // each call's callee's resVer+1 when composed
}

// passRel relates a value to itself.
var passRel = func() effsum.Rel {
	var r effsum.Rel
	r.Add(0, 1)
	return r
}()

// A sinkVal is what flows into the sinks that share it.
type sinkVal struct {
	m     relMap
	sinks []sinkKey
}

type sinkFlow struct {
	v   *sinkVal
	rel *effsum.Rel
}

type sameFlow struct {
	root int
	rel  effsum.Rel
}

type rootKey struct {
	root int
	key  uint64
}

// A madeClosure is a closure a function makes, at the sink k.
type madeClosure struct {
	k sinkKey
	f *fxFunc
}

// psKey is the memory at depth d of the param h, or with h -1 the
// context.
type psKey struct{ h, d int }

// An aliasRef says a local's storage is in the memory of the root k: its
// memory at depth j is k's at j+off, for every j >= 0.
type aliasRef struct {
	k   uint64
	off int
}

// addRecv records the types n's functions are the methods of.
func (n *fxFunc) addRecv(recv map[uint32][]uint32) {
	if n.recv == nil {
		n.recv = map[uint32][]uint32{}
	}
	for id, ts := range recv {
		for _, t := range ts {
			if !slices.Contains(n.recv[id], t) {
				n.recv[id] = append(n.recv[id], t)
			}
		}
	}
}

// bareFunc is a function without a summary.
type bareFunc struct {
	id       uint32
	readOnly bool
}

// stKey is the memory at a depth from a global.
type stKey struct {
	g     uint32
	depth int
}

// addStore records that f stores the value of the root k in the memory t,
// as r relates them.
func (f *fxFunc) addStore(k uint64, t stKey, r effsum.Rel) bool {
	if r.Empty() {
		return false
	}
	if f.st == nil {
		f.st = map[uint64]map[stKey]effsum.Rel{}
	}
	m := f.st[k]
	if m == nil {
		m = map[stKey]effsum.Rel{}
		f.st[k] = m
	}
	old, ok := m[t]
	if !ok {
		m[t] = r
		return true
	}
	if old.Union(&r) {
		m[t] = old
		return true
	}
	return false
}

const keyMask = 1<<32 - 1

type flowRef struct {
	root int
	rel  *effsum.Rel
}

type effects struct {
	c        *conv
	funcs    map[uint32]*fxFunc
	list     []*fxFunc // funcs by id
	sets     []*fxFunc
	setByKey map[string]*fxFunc
	narrowed int
	sccs     [][]*fxFunc // callees first
	nodes    []rnode
	nodeIdx  map[rnode]uint32
	// Functions that expose what they store, resolving their stores
	// having not converged.
	slowStores int
	// Calls of func values narrowed to the functions they can be.
	narrowedFuncs int
	nsum          int
	last          time.Time
	// readOnly caches whether the code of a function without a summary
	// writes nothing but its stack.
	readOnly map[uint32]bool

	// What each node points to, as the need walk asks.
	outs []*nodeOut
	// Whether the results come from an earlier run's composition, which
	// keeps only what the need walk uses: funcs then holds the functions
	// with a summary, with ge, st and ne, and names the nodes' names.
	reused bool
	names  []string
}

// readEffects reads the capture link's summaries and composes them.
func (c *conv) readEffects(file string) (*effects, error) {
	fd, err := os.Open(file)
	if err != nil {
		return nil, err
	}
	defer fd.Close()
	r := bufio.NewReaderSize(fd, 1<<20)
	const magic = "initcapture effects 1\n"
	head := make([]byte, len(magic))
	if _, err := io.ReadFull(r, head); err != nil || string(head) != magic {
		return nil, fmt.Errorf("%s: not a capture's effects", file)
	}
	var rerr error
	var buf [4]byte
	u32 := func() uint32 {
		if _, err := io.ReadFull(r, buf[:]); err != nil && rerr == nil {
			rerr = err
		}
		return binary.LittleEndian.Uint32(buf[:])
	}
	g := c.graph
	x := &effects{c: c, funcs: map[uint32]*fxFunc{}, readOnly: map[uint32]bool{}, nodeIdx: map[rnode]uint32{}}
	n := u32()
	for range n {
		id := u32()
		size := u32()
		if rerr != nil || size > 1<<28 || int(id) >= len(g.syms) {
			return nil, fmt.Errorf("%s: corrupt", file)
		}
		data := make([]byte, size)
		if _, err := io.ReadFull(r, data); err != nil {
			return nil, fmt.Errorf("%s: %v", file, err)
		}
		nref := u32()
		if rerr != nil || nref > size {
			return nil, fmt.Errorf("%s: corrupt", file)
		}
		refs := make([]uint32, 2*nref)
		for i := range refs {
			refs[i] = u32()
		}
		if rerr != nil {
			return nil, fmt.Errorf("%s: %v", file, rerr)
		}
		s, err := effsum.Decode(data)
		if err != nil {
			return nil, fmt.Errorf("%s: %s: %v", file, g.syms[id].name, err)
		}
		f := &fxFunc{id: id, s: s, syms: make([]uint32, s.NSyms)}
		for i := range f.syms {
			f.syms[i] = gNone
		}
		base := len(data) - s.NSyms
		for i := 0; i < len(refs); i += 2 {
			if j := int(refs[i]) - base; j >= 0 && j < len(f.syms) {
				f.syms[j] = refs[i+1]
			}
		}
		if s.Flags&effsum.FlagOpaque != 0 {
			f.s = nil
		}
		x.funcs[id] = f
		x.list = append(x.list, f)
	}
	slices.SortFunc(x.list, func(a, b *fxFunc) int { return cmp.Compare(a.id, b.id) })
	x.setByKey = map[string]*fxFunc{}
	x.resolve()
	x.resultTypes()
	x.narrow()
	x.findOpen()
	x.narrowFuncs()
	x.compose()
	if w := c.opt.Log; w != nil {
		x.report(w)
	}
	return x, nil
}

// report writes what the composition cannot follow: functions in the
// graph without a summary, opaque ones, and calls of an interface's
// method no function implements.
func (x *effects) report(w io.Writer) {
	g := x.c.graph
	var nosum, opaque, noimpl int
	for i := range g.syms {
		s := &g.syms[i]
		if s.flags&gText == 0 {
			continue
		}
		f := x.funcs[uint32(i)]
		switch {
		case f == nil:
			nosum++
			fmt.Fprintf(w, "effects: no summary: %s\n", s.name)
		case f.s == nil:
			opaque++
			fmt.Fprintf(w, "effects: opaque: %s\n", s.name)
		default:
			for ci, call := range f.s.Calls {
				if n := f.calls[ci]; call.Kind == effsum.CallMethod && n != nil && len(n.members) == 0 && !n.writes && !n.readOnly {
					noimpl++
					fmt.Fprintf(w, "effects: no method %s %s: %s\n", call.Name, call.Sig, s.name)
				}
			}
		}
	}
	fmt.Fprintf(w, "effects: %d summaries, %d functions without, %d opaque, %d method calls without one, %d by their receiver's types, %d func calls by their values, %d expose what they store\n", len(x.funcs), nosum, opaque, noimpl, x.narrowed, x.narrowedFuncs, x.slowStores)
}

func (x *effects) name(f *fxFunc) string {
	if f.id == gNone {
		if len(f.members) > 0 {
			return fmt.Sprintf("set of %d (%s, ...)", len(f.members), x.c.graph.syms[f.members[0].id].name)
		}
		return fmt.Sprintf("set of %d", len(f.members))
	}
	return x.c.graph.syms[f.id].name
}

// resolve finds what each call of each function can call: the function a
// static call names, or the set of those of an interface's method or of a
// func value's type, one node for all the calls with the same set.
func (x *effects) resolve() {
	g := x.c.graph
	methods := map[string][]uint32{}
	recv := map[string]map[uint32][]uint32{}
	byName := map[string][]uint32{}
	for i := range g.syms {
		s := &g.syms[i]
		if s.flags&gUsed == 0 {
			continue
		}
		for _, m := range s.methods {
			if m.ifn == gNone || m.typ == gNone {
				continue
			}
			k := m.name + " " + g.syms[m.typ].name
			methods[k] = append(methods[k], m.ifn)
			if recv[k] == nil {
				recv[k] = map[uint32][]uint32{}
			}
			recv[k][m.ifn] = append(recv[k][m.ifn], uint32(i))
			byName[m.name] = append(byName[m.name], m.ifn)
		}
	}
	bySig := map[string][]uint32{}
	for _, f := range x.list {
		id := f.id
		if f.s != nil {
			bySig[f.s.Sig] = append(bySig[f.s.Sig], id)
		}
	}
	set := x.set
	for _, f := range x.list {
		if f.s == nil {
			continue
		}
		f.prepare()
		f.calls = make([]*fxFunc, len(f.s.Calls))
		for i, call := range f.s.Calls {
			switch call.Kind {
			case effsum.CallStatic:
				id := f.syms[call.Sym]
				switch g := x.funcs[id]; {
				case id == gNone:
					// Not in the program: the call is dead.
				case g != nil && g.s != nil:
					f.calls[i] = g
				default:
					f.calls[i] = set(fmt.Sprint("static ", id), []uint32{id})
				}
			case effsum.CallMethod:
				// A shape stands for the types of its kind.
				if strings.Contains(call.Sig, "go.shape.") {
					f.calls[i] = set("name "+call.Name, byName[call.Name])
				} else {
					k := call.Name + " type:" + call.Sig
					f.calls[i] = set("method "+k, methods[k])
					f.calls[i].addRecv(recv[k])
				}
			case effsum.CallFunc:
				if strings.Contains(call.Sig, "go.shape.") {
					f.calls[i] = set("unknown", []uint32{gNone})
				} else {
					f.calls[i] = set("func "+call.Sig, bySig[call.Sig])
				}
			}
		}
	}
}

// set returns the node of the set of the functions ids, by key.
func (x *effects) set(key string, ids []uint32) *fxFunc {
	if n, ok := x.setByKey[key]; ok {
		return n
	}
	n := &fxFunc{id: gNone}
	seen := map[uint32]bool{}
	for _, id := range ids {
		if seen[id] {
			continue
		}
		seen[id] = true
		switch f := x.funcs[id]; {
		case f != nil && f.s != nil:
			n.members = append(n.members, f)
		case id != gNone && x.codeReadOnly(id):
			n.readOnly = true
			n.bare = append(n.bare, bareFunc{id, true})
		default:
			n.writes = true
			n.bare = append(n.bare, bareFunc{id, false})
		}
	}
	x.setByKey[key] = n
	x.sets = append(x.sets, n)
	return n
}

// typeSet is the dynamic types a value can hold: types, or any if top.
type typeSet struct {
	top   bool
	types []uint32 // sorted
}

func (t typeSet) has(id uint32) bool {
	_, ok := slices.BinarySearch(t.types, id)
	return ok
}

func (t *typeSet) add(o typeSet) bool {
	if t.top {
		return false
	}
	if o.top {
		t.top, t.types = true, nil
		return true
	}
	changed := false
	for _, id := range o.types {
		if i, ok := slices.BinarySearch(t.types, id); !ok {
			t.types = slices.Insert(t.types, i, id)
			changed = true
		}
	}
	return changed
}

// typesAt returns the dynamic types of the value at the sink k of f:
// those conversions in f give it, and those the results of f's calls
// hold; any if it has anything else, or nothing.
func (x *effects) typesAt(f *fxFunc, k sinkKey) typeSet {
	var ts typeSet
	found := false
	for _, fr := range f.sinks[k] {
		if fr.rel.Over != 0 {
			return typeSet{top: true}
		}
		// Only pairs of floor 1 say what the value itself is: a copy of
		// the root's (x 0), or what is loaded from or the address of
		// its memory.
		self, other := false, false
		fr.rel.Each(func(x, fl int, sat bool) {
			if fl == 1 {
				if x == 0 && !sat {
					self = true
				} else {
					other = true
				}
			}
		})
		if other {
			return typeSet{top: true}
		}
		if !self {
			continue
		}
		found = true
		r := &f.s.Roots[fr.root]
		switch r.Kind {
		case effsum.RootType:
			id := f.syms[r.A]
			if id == gNone {
				return typeSet{top: true}
			}
			ts.add(typeSet{types: []uint32{id}})
		case effsum.RootResult:
			g := f.calls[r.A]
			if g == nil {
				continue
			}
			ts.add(g.typesOf(r.B))
		case effsum.RootContext, effsum.RootFunc:
			// A pointer: only a conversion makes an interface of it.
		case effsum.RootParam:
			if r.A >= 16 || f.s.Plain&(1<<r.A) == 0 {
				return typeSet{top: true}
			}
		default:
			return typeSet{top: true}
		}
		if ts.top {
			return ts
		}
	}
	if !found {
		return typeSet{top: true}
	}
	return ts
}

// convAt returns the interfaces f's conversions can put in the memory of
// the value at the sink k, by typeKey; allTypes if any.
func (x *effects) convAt(f *fxFunc, k sinkKey) map[uint64]bool {
	if c, ok := f.conv[k]; ok {
		return c
	}
	var c map[uint64]bool
	for _, fr := range f.sinks[k] {
		r := &f.s.Roots[fr.root]
		if r.Kind != effsum.RootType {
			continue
		}
		if c == nil {
			c = map[uint64]bool{}
		}
		if fr.rel.Over != 0 {
			c[allTypes] = true
		}
		id := f.syms[r.A]
		fr.rel.Each(func(x, _ int, sat bool) {
			switch {
			case sat || x > 0:
			case id == gNone || -x > maxTypeDepth:
				c[allTypes] = true
			default:
				c[typeKey(id, -x)] = true
			}
		})
	}
	if f.conv == nil {
		f.conv = map[sinkKey]map[uint64]bool{}
	}
	f.conv[k] = c
	return c
}

// resultTypes finds, callees first, the dynamic types each function's
// results can hold.
func (x *effects) resultTypes() {
	x.tarjan(func(nodes []*fxFunc) {
		for changed := true; changed; {
			changed = false
			for _, g := range nodes {
				if x.growTypes(g) {
					changed = true
				}
			}
		}
	})
}

// growTypes computes the types g's results can hold from what its
// callees' can now, and reports whether that grew.
func (x *effects) growTypes(g *fxFunc) bool {
	changed := false
	if g.s == nil {
		for _, m := range g.members {
			for len(g.rtypes) < len(m.rtypes) {
				g.rtypes = append(g.rtypes, typeSet{})
				changed = true
			}
			for j, ts := range m.rtypes {
				if g.rtypes[j].add(ts) {
					changed = true
				}
			}
		}
		return changed
	}
	if g.rtypes == nil {
		g.rtypes = make([]typeSet, g.s.NResult)
	}
	for j := range g.rtypes {
		if j < 16 && g.s.Plain&(1<<(16+j)) != 0 {
			// It holds no interface.
			continue
		}
		if g.rtypes[j].add(x.typesAt(g, sinkKey{effsum.SinkResult, j, 0})) {
			changed = true
		}
	}
	return changed
}

// narrow makes each call of an interface's method whose receiver's
// dynamic types are known call only those types' methods.
func (x *effects) narrow() {
	gr := x.c.graph
	for _, f := range x.list {
		if f.s == nil {
			continue
		}
		for ci, call := range f.s.Calls {
			if call.Kind != effsum.CallMethod || strings.Contains(call.Sig, "go.shape.") {
				continue
			}
			ts := x.typesAt(f, sinkKey{effsum.SinkArg, ci, 0})
			if ts.top || slices.ContainsFunc(ts.types, func(t uint32) bool { return gr.syms[t].flags&gUsed == 0 }) {
				// A type the graph has no methods of.
				continue
			}
			var ids []uint32
			recv := map[uint32][]uint32{}
			for _, t := range ts.types {
				for _, m := range gr.syms[t].methods {
					if m.name == call.Name && m.ifn != gNone && m.typ != gNone && gr.syms[m.typ].name == "type:"+call.Sig {
						ids = append(ids, m.ifn)
						recv[m.ifn] = append(recv[m.ifn], t)
					}
				}
			}
			slices.Sort(ids)
			f.calls[ci] = x.set(fmt.Sprint("types ", call.Name, " ", call.Sig, ids), ids)
			f.calls[ci].addRecv(recv)
			x.narrowed++
		}
	}
}

// prepare indexes f's summary for summarize.
func (f *fxFunc) prepare() {
	s := f.s
	f.sinks = map[sinkKey][]flowRef{}
	f.results = map[[2]int]int{}
	f.keys = make([]uint64, len(s.Roots))
	f.rel = make([]relMap, len(s.Roots))
	f.hasResult = make([]bool, len(s.Calls))
	for i := range s.Roots {
		r := &s.Roots[i]
		switch r.Kind {
		case effsum.RootParam:
			f.keys[i] = keyParam | uint64(r.A)
		case effsum.RootContext:
			f.keys[i] = keyCtx
		case effsum.RootGlobal:
			if id := f.syms[r.A]; id != gNone {
				f.keys[i] = keyGlobal | uint64(id)
			}
		case effsum.RootResult:
			f.results[[2]int{r.A, r.B}] = i
			f.hasResult[r.A] = true
			f.rel[i] = relMap{}
		case effsum.RootLocal:
			f.keys[i] = keyLocal | uint64(i)
			f.rel[i] = relMap{}
			if f.local == nil {
				f.local = map[int]int{}
			}
			f.local[r.A] = i
		}
		for j := range r.Flows {
			fl := &r.Flows[j]
			k := sinkKey{fl.Kind, fl.A, fl.B}
			if len(f.sinks[k]) == 0 {
				switch {
				case storeSink(fl.Kind):
					f.storeSinks = append(f.storeSinks, k)
				case fl.Kind == effsum.SinkClosure:
					f.makes = append(f.makes, k)
				}
			}
			f.sinks[k] = append(f.sinks[k], flowRef{i, &fl.Rel})
		}
	}
	f.params = make([]tEff, s.NParam)
	for i := range f.params {
		f.params[i].e = -1
	}
	f.ctx.e = -1
	f.res = make([]relMap, s.NResult)
	f.resG = make([]relMap, s.NResult)
	for i := range f.res {
		f.res[i] = relMap{}
		f.resG[i] = relMap{}
	}
	f.ge = map[uint32]fxEff{}
	f.shared = make([]bool, s.NResult)
}

func storeSink(kind int) bool {
	switch kind {
	case effsum.SinkStore, effsum.SinkStoreParam, effsum.SinkStoreContext, effsum.SinkStoreLocal, effsum.SinkStoreResult:
		return true
	}
	return false
}

// compose computes what each function and its callees write, callees
// first, iterating over recursion until nothing changes.
func (x *effects) compose() {
	link := func(f, n *fxFunc) {
		if k := len(n.callers); k == 0 || n.callers[k-1] != f {
			n.callers = append(n.callers, f)
		}
	}
	for _, f := range x.list {
		for _, n := range f.calls {
			if n != nil {
				link(f, n)
			}
		}
	}
	for _, n := range x.sets {
		n.params = nil
		n.ctx.e = -1
		for _, m := range n.members {
			link(n, m)
		}
	}
	for _, f := range x.list {
		for _, m := range f.made {
			link(f, m.f)
		}
		for _, n := range f.ctxAt {
			if n != nil {
				link(f, n)
			}
		}
		for _, a := range f.funcArgs {
			link(f, a.n)
		}
	}
	var scc int32
	x.tarjan(func(nodes []*fxFunc) {
		scc++
		for _, g := range nodes {
			g.scc = scc
			g.queued = true
		}
		size := len(nodes)
		x.sccs = append(x.sccs, nodes)
		// Sweep the component in the order tarjan gives it, callees
		// mostly first, until nothing in it changes.
		for queued := size; queued > 0; {
			for _, g := range nodes {
				if !g.queued {
					continue
				}
				g.queued = false
				queued--
				x.nsum++
				if w := x.c.opt.Log; w != nil && time.Since(x.last) > 5*time.Second {
					x.last = time.Now()
					var keys, maxRes, ge, maxGe int
					var maxName string
					for _, f := range x.list {
						for _, m := range f.res {
							keys += len(m)
							if len(m) > maxRes {
								maxRes, maxName = len(m), x.c.graph.syms[f.id].name
							}
						}
						ge += len(f.ge)
						maxGe = max(maxGe, len(f.ge))
					}
					fmt.Fprintf(w, "effects progress: scc %d of size %d, %d summarized, res keys %d (max %d: %s), ge %d (max %d), at %s\n", scc, size, x.nsum, keys, maxRes, maxName, ge, maxGe, x.name(g))
				}
				if !x.summarize(g) {
					continue
				}
				for _, h := range g.callers {
					if h.scc == scc && !h.queued {
						h.queued = true
						queued++
					}
				}
			}
		}
		for _, g := range nodes {
			g.sc = nil
		}
	})
	x.demands()
}

// tarjan calls visit with each strongly connected component of the call
// graph, callees first.
func (x *effects) tarjan(visit func(nodes []*fxFunc)) {
	for _, f := range x.list {
		f.index, f.low, f.onStack = 0, 0, false
	}
	for _, n := range x.sets {
		n.index, n.low, n.onStack = 0, 0, false
	}
	var index int32
	var stack []*fxFunc
	var strong func(f *fxFunc)
	edge := func(f, g *fxFunc) {
		if g.index == 0 {
			strong(g)
			f.low = min(f.low, g.low)
		} else if g.onStack {
			f.low = min(f.low, g.index)
		}
	}
	strong = func(f *fxFunc) {
		index++
		f.index, f.low = index, index
		stack = append(stack, f)
		f.onStack = true
		for _, g := range f.calls {
			if g != nil {
				edge(f, g)
			}
		}
		for _, g := range f.members {
			edge(f, g)
		}
		for _, m := range f.made {
			edge(f, m.f)
		}
		for _, n := range f.ctxAt {
			if n != nil {
				edge(f, n)
			}
		}
		for _, a := range f.funcArgs {
			edge(f, a.n)
		}
		if f.low != f.index {
			return
		}
		var nodes []*fxFunc
		for {
			g := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			g.onStack = false
			nodes = append(nodes, g)
			if g == f {
				break
			}
		}
		visit(nodes)
	}
	for _, f := range x.list {
		if f.s != nil && f.index == 0 {
			strong(f)
		}
	}
	for _, n := range x.sets {
		if n.index == 0 {
			strong(n)
		}
	}
}

// callResults computes what f's calls' results are in terms of f's
// roots, from what the functions they call return.
func (x *effects) callResults(f *fxFunc) {
	s := f.s
	c := f.sc
	if c.seen == nil {
		c.seen = make([]uint32, len(s.Calls))
	}
	var ks []sinkKey
	for ci := range s.Calls {
		g := f.calls[ci]
		if !f.hasResult[ci] || g == nil || c.seen[ci] == g.resVer+1 {
			continue
		}
		c.seen[ci] = g.resVer + 1
		ks = ks[:0]
		for j := range s.Calls[ci].NResult {
			if _, ok := f.results[[2]int{ci, j}]; !ok || j >= len(g.res) {
				continue
			}
			for pk := range g.res[j] {
				var k sinkKey
				switch pk &^ keyMask {
				case keyParam:
					k = sinkKey{effsum.SinkArg, ci, int(pk & keyMask)}
				case keyCtx:
					k = sinkKey{effsum.SinkCallee, ci, 0}
				default:
					continue
				}
				if !slices.Contains(ks, k) {
					ks = append(ks, k)
				}
			}
		}
		for _, k := range ks {
			a := f.sinkRel(k.kind, k.a, k.b)
			f.toResults(k, a, slices.Collect(maps.Keys(a))...)
		}
	}
	f.syncSinks()
}

// toResults adds to what f's call's results hold what the callee's
// results are of its arg or context at the sink k, as a, what flows into
// k, holds at keys.
func (f *fxFunc) toResults(k sinkKey, a relMap, keys ...uint64) {
	if k.kind != effsum.SinkArg && k.kind != effsum.SinkCallee {
		return
	}
	g := f.calls[k.a]
	if g == nil || !f.hasResult[k.a] {
		return
	}
	pk := uint64(keyCtx)
	if k.kind == effsum.SinkArg {
		pk = keyParam | uint64(k.b)
	}
	for j := range f.s.Calls[k.a].NResult {
		ri, ok := f.results[[2]int{k.a, j}]
		if !ok || j >= len(g.res) {
			continue
		}
		r2, ok := g.res[j][pk]
		if !ok {
			continue
		}
		for _, k2 := range keys {
			r1 := a[k2]
			f.addRel(ri, k2, r2.Then(&r1))
		}
	}
}

// summarize computes what f and its callees write, from what its callees
// do now, and reports whether that grew.
func (x *effects) summarize(f *fxFunc) bool {
	if f.s == nil {
		return f.union()
	}
	s := f.s
	if f.sc == nil {
		f.sc = &sinkCache{m: map[sinkKey]relMap{}, from: map[int][]sinkFlow{}, pass: map[int][]sinkKey{}, same: map[string]*sinkVal{}}
	}
	sinkRel := f.sinkRel
	changed := false
	// What calls' results and locals hold, and where stores go, until
	// nothing grows.
	var sc storeCtx
	psGrew := false
	for iter := 0; ; iter++ {
		switch {
		case iter == maxStoreRounds/2:
			// What locals and results hold keeps growing, as in a
			// loop that goes deeper each time round.
			f.widenRel()
		case iter == maxStoreRounds && !f.storesExposed:
			// It still grows: it exposes what it stores instead.
			f.storesExposed = true
			x.slowStores++
			if w := x.c.opt.Log; w != nil {
				fmt.Fprintf(w, "effects: stores exposed, rounds: %s\n", x.name(f))
			}
		}
		x.callResults(f)
		sc = storeCtx{exposed: relMap{}, all: f.storesExposed}
		// Resolving f's stores again from what the last resolving that
		// changed nothing read changes nothing again.
		in := x.storeInputs(f)
		if f.stores != nil && f.stores.in == in {
			sc.exposed = maps.Clone(f.stores.exposed)
		} else {
			x.resolveStores(f, &sc)
			f.stores = nil
			if x.storeInputs(f) == in {
				f.stores = &storeCache{in, maps.Clone(sc.exposed)}
			}
		}
		x.localExposure(f, &sc)
		if sc.psGrew && (!f.open || f.ctxMade) {
			// Of an open function, no caller resolves them.
			changed = true
			psGrew = true
		}
		if !sc.grew {
			break
		}
	}
	if psGrew {
		f.psGrowths++
		if f.psGrowths > maxPsGrowths && !f.storesExposed {
			// What it stores in its params' memory keeps growing even
			// widened: it exposes what it stores instead.
			f.storesExposed = true
			x.slowStores++
			if w := x.c.opt.Log; w != nil {
				fmt.Fprintf(w, "effects: stores exposed, growths: %s\n", x.name(f))
			}
		}
	}
	eff := map[uint64]*tEff{}
	get := func(k uint64) *tEff {
		v := eff[k]
		if v == nil {
			v = &tEff{fxEff: fxEff{e: -1}}
			eff[k] = v
		}
		return v
	}
	// through adds what writing and exposing a value's memory as pe says
	// does to the roots it relates to, whatever interfaces in it hold.
	through := func(m relMap, pe tEff) {
		a := tEff{fxEff: pe.all()}
		for k, r := range m {
			get(k).writesThrough(&r, a, nil)
		}
	}
	for i := range s.Roots {
		r := &s.Roots[i]
		pe := tEff{fxEff: fxEff{r.Writes, r.Exposes}}
		if pe.none() {
			continue
		}
		if k := f.keys[i]; k != 0 {
			get(k).add(pe.w, pe.e)
		} else {
			through(f.rel[i], pe)
		}
	}
	exposed := tEff{fxEff: fxEff{e: 1}}
	// throughSink adds what pe writes of the value at the sink k to the
	// roots it comes from. What it writes of a call's result only while
	// an interface holds a type, the callee can have made of what it is
	// given: that it writes only if a function the call can call can
	// return the type, and of what that function's result is.
	throughSink := func(k sinkKey, pe tEff) {
		if len(pe.typed) == 0 || !f.resolves(k) {
			through(sinkRel(k.kind, k.a, k.b), pe)
			return
		}
		conv := x.convAt(f, k)
		for _, fr := range f.sinks[k] {
			if key := f.keys[fr.root]; key != 0 {
				get(key).writesThrough(fr.rel, pe, conv)
				continue
			}
			if len(f.rel[fr.root]) == 0 {
				continue
			}
			on := tEff{fxEff: fxEff{e: -1}}
			on.writesThrough(fr.rel, pe, conv)
			through(f.rel[fr.root], tEff{fxEff: on.fxEff})
			r := &s.Roots[fr.root]
			for tk, e := range on.typed {
				if tk>>32 != 0 {
					through(f.rel[fr.root], tEff{fxEff: e})
					continue
				}
				x.resultWrites(f, r.A, r.B, uint32(tk), e, through)
			}
		}
	}
	for ci, call := range s.Calls {
		g := f.calls[ci]
		if g == nil {
			continue
		}
		for i := 0; i < call.NArg && i < len(g.params); i++ {
			p := g.params[i]
			if len(p.typed) > 0 {
				p = p.holding(x.argTypes(f, ci, i))
			}
			if !p.none() || len(p.typed) > 0 {
				throughSink(sinkKey{effsum.SinkArg, ci, i}, p)
			}
		}
		ctx := g
		if n, ok := f.ctxAt[ci]; ok {
			ctx = n
		}
		if ctx != nil && (!ctx.ctx.none() || len(ctx.ctx.typed) > 0) {
			throughSink(sinkKey{effsum.SinkCallee, ci, 0}, ctx.ctx)
		}
		// Code without a summary: what it is given it can write, and
		// what it returns is not known. A method's, only while the
		// receiver holds its type.
		if g.writes || g.readOnly && f.hasResult[ci] {
			for i := range call.NArg {
				if i > 0 || g.recv == nil {
					through(sinkRel(effsum.SinkArg, ci, i), exposed)
				}
			}
			through(sinkRel(effsum.SinkCallee, ci, 0), exposed)
		}
		if g.recv != nil && f.hasResult[ci] {
			throughSink(sinkKey{effsum.SinkArg, ci, 0}, g.bareExposed(true))
		}
	}
	// What the functions f gives callees that call them write of their
	// contexts.
	for _, a := range f.funcArgs {
		if !a.n.ctx.none() || len(a.n.ctx.typed) > 0 {
			throughSink(sinkKey{effsum.SinkArg, a.call, a.arg}, a.n.ctx)
		}
	}
	// What f stores where the composition does not follow it: also, of
	// an open function, in its params' memory, and of a closure others
	// can make, in its context's.
	for pk, m := range f.ps {
		if pk.h < 0 && !f.ctxMade || pk.h >= 0 && f.open {
			for k, r := range m {
				sc.exposed.add(k, r)
			}
		}
	}
	through(sc.exposed, exposed)
	f.sx = sc.exposed
	// What is written of a local is written of what is in its memory and
	// of the memory its storage is in; its storage itself, which the
	// call made, is no memory its callers had.
	for again := true; again; {
		again = false
		for k, e := range eff {
			if k&^keyMask != keyLocal {
				continue
			}
			a := e.all()
			if a.none() {
				continue
			}
			i := int(k & keyMask)
			for k2, r2 := range f.rel[i] {
				if get(k2).fxEff.writesThrough(&r2, a) {
					again = true
				}
			}
			for _, al := range f.alias[i] {
				e2 := a.e
				if e2 >= 0 {
					e2 += al.off
				}
				if get(al.k).add(shiftDepths(a.w&^1, al.off), e2) {
					again = true
				}
			}
		}
	}
	for k, e := range eff {
		switch k &^ (1<<32 - 1) {
		case keyParam:
			// What f writes of a param while an interface holds a
			// type its callers would have to resolve through every
			// caller's; only a closure's context, which its maker
			// resolves, keeps that.
			i := int(k & (1<<32 - 1))
			a := e.all()
			if i < 31 && f.s.Flat&(1<<i) != 0 {
				// The memory the param points to holds no pointer: no
				// write, and no code it is exposed to, gets past it.
				if a.e >= 0 && a.e <= 1 {
					a.w |= effsum.Depths(1<<2 - 1<<a.e)
				}
				a.e = -1
				a.w &= 1<<2 - 1
			}
			if i < len(f.params) && f.params[i].addAll(tEff{fxEff: a}) {
				changed = true
			}
		case keyCtx:
			e.dropTypes0()
			if f.ctx.addAll(*e) {
				changed = true
			}
		case keyGlobal:
			id := uint32(k)
			old, ok := f.ge[id]
			if !ok {
				old.e = -1
			}
			a := e.all()
			if a.none() {
				continue
			}
			if old.add(a.w, a.e) || !ok {
				f.ge[id] = old
				changed = true
			}
		case keyNode:
			a := e.all()
			if a.none() {
				continue
			}
			if f.ne == nil {
				f.ne = map[uint32]fxEff{}
			}
			id := uint32(k)
			old, ok := f.ne[id]
			if !ok {
				old.e = -1
			}
			if old.add(a.w, a.e) || !ok {
				f.ne[id] = old
			}
		}
	}
	for j := range f.res {
		for k, r := range f.expand(sinkRel(effsum.SinkResult, j, 0)) {
			switch k &^ keyMask {
			case keyGlobal, keyNode:
				f.resG[j].add(k, r)
			default:
				if f.res[j].add(k, r) {
					f.resVer++
					changed = true
				}
			}
		}
	}
	if x.findShared(f) {
		changed = true
	}
	f.passes++
	if f.passes > widenAfter {
		f.widen()
	}
	return changed
}

// writesThrough adds what writing as pe does at the sink of rel does to
// its root.
func (x *fxEff) writesThrough(rel *effsum.Rel, pe fxEff) bool {
	if pe.none() {
		return false
	}
	w, e := rel.Writes(pe.w)
	if pe.e >= 0 {
		e = minDepth(e, rel.Exposes(pe.e))
	}
	return x.add(w, e)
}

// unknown reports whether call ci of f, to n, reaches code without a
// summary that can write what it is given, or whose results f has.
func (f *fxFunc) unknown(ci int, n *fxFunc) bool {
	return n.writes || n.readOnly && f.hasResult[ci]
}

// demands finds what the callers of each function write of what its
// results point to, callers first; and with that, what each function
// writes of the globals its results come from. A caller writes it
// through the result of a call; the function it calls, which has the
// global, counts the write.
func (x *effects) demands() {
	for _, f := range x.list {
		f.demand = make([]tEff, len(f.res))
		for j := range f.demand {
			f.demand[j].e = -1
		}
	}
	for _, n := range x.sets {
		n.demand = make([]tEff, len(n.res))
		for j := range n.demand {
			n.demand[j].e = -1
		}
	}
	for i := len(x.sccs) - 1; i >= 0; i-- {
		work := slices.Clone(x.sccs[i])
		for _, g := range work {
			g.queued = true
		}
		for len(work) > 0 {
			g := work[len(work)-1]
			work = work[:len(work)-1]
			g.queued = false
			for _, h := range x.pushDemand(g) {
				if h.scc == g.scc && !h.queued {
					h.queued = true
					work = append(work, h)
				}
			}
		}
	}
	for _, f := range x.list {
		if f.s == nil {
			continue
		}
		for j, m := range f.resG {
			d := f.demand[j].all()
			if d.none() {
				continue
			}
			for k, r := range m {
				id := uint32(k)
				em := f.ge
				if k&^keyMask == keyNode {
					if f.ne == nil {
						f.ne = map[uint32]fxEff{}
					}
					em = f.ne
				}
				old, ok := em[id]
				if !ok {
					old.e = -1
				}
				if old.writesThrough(&r, d) {
					em[id] = old
				}
			}
		}
	}
}

// pushDemand gives what the callers of g write of its results to the
// functions g calls, and returns those whose demand grew.
func (x *effects) pushDemand(g *fxFunc) []*fxFunc {
	var grew []*fxFunc
	if g.s == nil {
		for _, m := range g.members {
			for j := range min(len(g.demand), len(m.demand)) {
				if m.demand[j].addHolding(g.demand[j], m.typesOf(j)) {
					m.demandFrom(j, g)
					grew = append(grew, m)
				}
			}
		}
		return grew
	}
	s := g.s
	// dr is what g and its callers write of what each call's result
	// points to.
	dr := map[int]*tEff{}
	for _, ri := range g.results {
		r := &s.Roots[ri]
		dr[ri] = &tEff{fxEff: fxEff{r.Writes, r.Exposes}}
	}
	exposed := fxEff{e: 1}
	sinkEff := func(kind, ci, a int) tEff {
		pe := tEff{fxEff: fxEff{e: -1}}
		if storeSink(kind) {
			// What is stored is the call's node, which the need walk
			// follows from where it is stored.
			return pe
		}
		if kind == effsum.SinkClosure {
			// The closure made: what calls it, its other flows say.
			return pe
		}
		if kind == effsum.SinkResult {
			if ci < len(g.demand) {
				pe = g.demand[ci]
			}
			return pe
		}
		h := g.calls[ci]
		if h == nil {
			return pe
		}
		key := uint64(keyCtx)
		switch {
		case kind == effsum.SinkArg:
			key = keyParam | uint64(a)
			if a < len(h.params) {
				pe.addAll(h.params[a])
			}
			if a == 0 && h.recv != nil {
				if g.hasResult[ci] {
					pe.addAll(h.bareExposed(true))
				}
			} else if g.unknown(ci, h) {
				pe.add(exposed.w, exposed.e)
			}
		default:
			pe.addAll(h.ctx)
			if g.unknown(ci, h) {
				pe.add(exposed.w, exposed.e)
			}
		}
		for j, rm := range h.res {
			if r2, ok := rm[key]; ok {
				if rj, ok := g.results[[2]int{ci, j}]; ok {
					pe.fxEff.writesThrough(&r2, dr[rj].all())
				}
			}
		}
		return pe
	}
	for changed := true; changed; {
		changed = false
		for ri, d := range dr {
			r := &s.Roots[ri]
			for i := range r.Flows {
				fl := &r.Flows[i]
				pe := sinkEff(fl.Kind, fl.A, fl.B)
				var conv map[uint64]bool
				if len(pe.typed) > 0 {
					conv = x.convAt(g, sinkKey{fl.Kind, fl.A, fl.B})
				}
				if d.writesThrough(&fl.Rel, pe, conv) {
					changed = true
					if x.c.opt.Log != nil {
						if g.drWhy == nil {
							g.drWhy = map[int]string{}
						}
						if _, ok := g.drWhy[ri]; !ok && !d.all().none() {
							g.drWhy[ri] = x.sinkName(g, fl.Kind, fl.A, fl.B)
						}
					}
				}
			}
		}
	}
	for k, ri := range g.results {
		h := g.calls[k[0]]
		if h == nil || k[1] >= len(h.demand) {
			continue
		}
		if h.demand[k[1]].addHolding(*dr[ri], h.typesOf(k[1])) {
			h.demandFrom(k[1], g)
			grew = append(grew, h)
		}
	}
	return grew
}

// sinkName names a sink of g for the log.
func (x *effects) sinkName(g *fxFunc, kind, a, b int) string {
	switch kind {
	case effsum.SinkResult:
		return fmt.Sprint("result ", a)
	case effsum.SinkStore:
		if id := g.syms[a]; id != gNone {
			return fmt.Sprint("store in ", x.c.graph.syms[id].name)
		}
		return "store in a global"
	case effsum.SinkStoreParam:
		return fmt.Sprintf("store in param%d at %d", a, b)
	case effsum.SinkStoreContext:
		return fmt.Sprintf("store in ctx at %d", b)
	case effsum.SinkStoreLocal:
		return fmt.Sprintf("store in local%d at %d", a, b)
	case effsum.SinkStoreResult:
		return fmt.Sprintf("store in call%d.r%d at %d", a, b/32, b%32)
	case effsum.SinkClosure:
		if id := g.syms[a]; id != gNone {
			return fmt.Sprint("closure ", x.c.graph.syms[id].name)
		}
		return "closure"
	}
	what := "callee"
	if kind == effsum.SinkArg {
		what = fmt.Sprint("arg ", b)
	}
	if h := g.calls[a]; h != nil {
		return fmt.Sprintf("%s of call %d to %s", what, a, x.name(h))
	}
	return fmt.Sprintf("%s of call %d", what, a)
}

func (f *fxFunc) demandFrom(j int, g *fxFunc) {
	if f.demandBy == nil {
		f.demandBy = make([]*fxFunc, len(f.demand))
	}
	if f.demandBy[j] == nil {
		f.demandBy[j] = g
	}
}

// typesOf returns the types f's result j can hold.
func (f *fxFunc) typesOf(j int) typeSet {
	if f.writes || f.readOnly || j >= len(f.rtypes) {
		return typeSet{top: true}
	}
	return f.rtypes[j]
}

// sinkRel returns what the value at a sink of f is in terms of f's
// roots.
func (f *fxFunc) sinkRel(kind, a, b int) relMap {
	k := sinkKey{kind, a, b}
	c := f.sc
	if c == nil {
		return f.flowsInto(k, nil)
	}
	f.syncSinks()
	if m, ok := c.m[k]; ok {
		return m
	}
	m := f.flowsInto(k, c)
	c.m[k] = m
	return m
}

// flowsInto returns what flows into f's sink k, in terms of f's roots,
// and records in c the roots it comes through. What a local passes on
// as it is, it returns the local's own relations for; sinks fed by the
// same flows share what flows into them, as the uses of a variable do,
// whose sources the summary gives each of them.
func (f *fxFunc) flowsInto(k sinkKey, c *sinkCache) relMap {
	frs := f.sinks[k]
	if len(frs) == 1 && *frs[0].rel == passRel {
		if i := frs[0].root; f.keys[i] == 0 && f.rel[i] != nil {
			if c != nil {
				c.pass[i] = append(c.pass[i], k)
			}
			return f.rel[i]
		}
	}
	fs := make([]sameFlow, 0, len(frs))
	for _, fr := range frs {
		if f.keys[fr.root] != 0 || f.rel[fr.root] != nil {
			fs = append(fs, sameFlow{fr.root, *fr.rel})
		}
	}
	slices.SortFunc(fs, compareFlows)
	fs = slices.Compact(fs)
	var key string
	if c != nil {
		key = flowsKey(fs)
		if v := c.same[key]; v != nil {
			v.sinks = append(v.sinks, k)
			return v.m
		}
	}
	out := relMap{}
	var v *sinkVal
	if c != nil {
		v = &sinkVal{m: out, sinks: []sinkKey{k}}
		c.same[key] = v
	}
	for i := range fs {
		fr := &fs[i]
		if rk := f.keys[fr.root]; rk != 0 {
			out.add(rk, fr.rel)
			continue
		}
		for k2, r0 := range f.rel[fr.root] {
			out.add(k2, fr.rel.Then(&r0))
		}
		if c != nil {
			c.from[fr.root] = append(c.from[fr.root], sinkFlow{v, &fr.rel})
		}
	}
	return out
}

func compareFlows(a, b sameFlow) int {
	if c := cmp.Compare(a.root, b.root); c != 0 {
		return c
	}
	for i := range a.rel.Mask {
		if c := cmp.Compare(a.rel.Mask[i], b.rel.Mask[i]); c != 0 {
			return c
		}
	}
	if c := cmp.Compare(a.rel.Over, b.rel.Over); c != 0 {
		return c
	}
	return cmp.Compare(a.rel.OverX, b.rel.OverX)
}

// flowsKey returns a key for the flows fs, sorted and without repeats.
func flowsKey(fs []sameFlow) string {
	b := make([]byte, 0, len(fs)*24)
	for _, fr := range fs {
		b = binary.AppendUvarint(b, uint64(fr.root))
		for _, m := range fr.rel.Mask {
			b = binary.AppendUvarint(b, uint64(m))
		}
		b = binary.AppendVarint(b, int64(fr.rel.Over))
		b = binary.AppendVarint(b, int64(fr.rel.OverX))
	}
	return string(b)
}

// syncSinks brings f's sinks up to date with what its roots gained, and
// what its calls' results hold with what their args gained.
func (f *fxFunc) syncSinks() {
	c := f.sc
	for i := 0; i < len(c.log); i++ {
		rk := c.log[i]
		for _, k := range c.pass[rk.root] {
			f.toResults(k, f.rel[rk.root], rk.key)
		}
		r0 := f.rel[rk.root][rk.key]
		for _, sf := range c.from[rk.root] {
			if sf.v.m.add(rk.key, sf.rel.Then(&r0)) {
				for _, k := range sf.v.sinks {
					f.toResults(k, sf.v.m, rk.key)
				}
			}
		}
	}
	c.log = c.log[:0]
}

// addRel adds r to what f's root i holds of its root k, and reports
// whether that grew.
func (f *fxFunc) addRel(i int, k uint64, r effsum.Rel) bool {
	if !f.rel[i].add(k, r) {
		return false
	}
	f.gen++
	if f.sc != nil {
		f.sc.log = append(f.sc.log, rootKey{i, k})
	}
	return true
}

// widenRel widens what f's roots hold.
func (f *fxFunc) widenRel() {
	for i, m := range f.rel {
		for k, r := range m {
			w := r
			w.Widen()
			if w == r {
				continue
			}
			m[k] = w
			f.gen++
			if f.sc != nil {
				f.sc.log = append(f.sc.log, rootKey{i, k})
			}
		}
	}
}

// explain returns, for the log, why f writes the memory of its root k:
// the path of calls down to the code that writes it.
func (x *effects) explain(f *fxFunc, k uint64) string {
	if x.reused {
		return ""
	}
	var b strings.Builder
	seen := map[*fxFunc]bool{}
	for range 24 {
		if f == nil || f.s == nil || seen[f] {
			break
		}
		seen[f] = true
		s := f.s
		next, nk := (*fxFunc)(nil), uint64(0)
		why := ""
		for i := range s.Roots {
			r := &s.Roots[i]
			if r.Writes == 0 && r.Exposes < 0 {
				continue
			}
			if f.keys[i] == k {
				why = fmt.Sprintf("writes %#x exposes %d", uint32(r.Writes), r.Exposes)
				break
			}
			if _, ok := f.rel[i][k]; ok && f.keys[i] == 0 {
				why = fmt.Sprintf("writes through call%d's result", r.A)
			}
		}
		if _, ok := f.expand(f.sx)[k]; ok && why == "" {
			why = "stores it where other code can have it"
		}
		for j, m := range f.resG {
			if _, ok := m[k]; ok && why == "" && j < len(f.demand) && !f.demand[j].all().none() {
				d := f.demand[j].all()
				why = fmt.Sprintf("returns it, and callers write %#x exposing %d of result %d, %d typed:", uint32(d.w), d.e, j, len(f.demand[j].typed))
				h, hj := f, j
				for range 12 {
					if hj >= len(h.demandBy) || h.demandBy[hj] == nil {
						break
					}
					by := h.demandBy[hj]
					why += " <= " + x.name(by)
					if by.s == nil {
						h = by
						continue
					}
					for k, ri := range by.results {
						if by.calls[k[0]] == h && k[1] == hj {
							why += " [at " + by.drWhy[ri] + "]"
							break
						}
					}
					next := -1
					for jj := range by.demand {
						if !by.demand[jj].all().none() {
							next = jj
							break
						}
					}
					if next < 0 {
						break
					}
					h, hj = by, next
				}
			}
		}
		if why == "" {
			for ci, call := range s.Calls {
				g := f.calls[ci]
				if g == nil {
					continue
				}
				for i := 0; i < call.NArg && i < len(g.params); i++ {
					if _, ok := f.sinkRel(effsum.SinkArg, ci, i)[k]; ok && !g.params[i].all().none() {
						next, nk = g, keyParam|uint64(i)
						break
					}
				}
				if next == nil && !g.ctx.all().none() {
					if _, ok := f.sinkRel(effsum.SinkCallee, ci, 0)[k]; ok {
						next, nk = g, keyCtx
					}
				}
				if next == nil && (g.writes || g.readOnly && f.hasResult[ci]) {
					for i := range call.NArg {
						if _, ok := f.sinkRel(effsum.SinkArg, ci, i)[k]; ok {
							why = fmt.Sprintf("passes it to %s, which has code without a summary", x.name(g))
						}
					}
				}
				if next != nil || why != "" {
					break
				}
			}
		}
		if why != "" {
			b.WriteString(" (" + why + ")")
			break
		}
		if next == nil {
			b.WriteString(" (?)")
			break
		}
		// A set: the first member that writes it.
		for next.s == nil && len(next.members) > 0 {
			var m *fxFunc
			for _, c := range next.members {
				if nk == keyCtx && !c.ctx.all().none() || nk&^keyMask == keyParam && int(nk&keyMask) < len(c.params) && !c.params[nk&keyMask].all().none() {
					m = c
					break
				}
			}
			if m == nil {
				break
			}
			b.WriteString(" <= " + x.name(next))
			next = m
		}
		what := "ctx"
		if nk != keyCtx {
			what = fmt.Sprint("param", nk&keyMask)
		}
		b.WriteString(" <= " + x.name(next) + " " + what)
		f, k = next, nk
	}
	return b.String()
}

// union makes the set n's effects those of all its functions, and
// reports whether that grew.
func (n *fxFunc) union() bool {
	changed := false
	if n.recv != nil && len(n.params) == 0 {
		n.params = []tEff{{fxEff: fxEff{e: -1}}}
		n.params[0].addAll(n.bareExposed(false))
		changed = true
	}
	for _, m := range n.members {
		for len(n.params) < len(m.params) {
			n.params = append(n.params, tEff{fxEff: fxEff{e: -1}})
			changed = true
		}
		for i, p := range m.params {
			if i == 0 && n.recv != nil {
				// A method writes its receiver only while the
				// interface holds the method's type.
				for _, t := range n.recv[m.id] {
					if n.params[0].addTyped(typeKey(t, 0), p.fxEff) {
						changed = true
					}
				}
				continue
			}
			if n.params[i].addAll(tEff{fxEff: p.all()}) {
				changed = true
			}
		}
		if n.ctx.addAll(tEff{fxEff: m.ctx.all()}) {
			changed = true
		}
		for len(n.res) < len(m.res) {
			n.res = append(n.res, relMap{})
			n.resVer++
			changed = true
		}
		for j, rm := range m.res {
			for k, r := range rm {
				if n.res[j].add(k, r) {
					n.resVer++
					changed = true
				}
			}
		}
		for len(n.shared) < len(m.shared) {
			n.shared = append(n.shared, false)
			n.psGen++
		}
		for j, sh := range m.shared {
			if sh && !n.shared[j] {
				n.shared[j] = true
				n.psGen++
				changed = true
			}
		}
		for pk, vm := range m.ps {
			if m.open || pk.h < 0 {
				// It exposes them itself, or its maker resolves them.
				continue
			}
			if n.ps == nil {
				n.ps = map[psKey]relMap{}
			}
			nm := n.ps[pk]
			if nm == nil {
				nm = relMap{}
				n.ps[pk] = nm
				n.psGen++
			}
			for k, r := range vm {
				if nm.add(k, r) {
					n.psGen++
					changed = true
				}
			}
		}
	}
	return changed
}

// bareExposed returns what the methods without a summary in the set n
// write of their receiver: those that write, or with ro, those that
// only read it but return what is not known.
func (n *fxFunc) bareExposed(ro bool) tEff {
	e := tEff{fxEff: fxEff{e: -1}}
	for _, b := range n.bare {
		if b.readOnly == ro {
			for _, t := range n.recv[b.id] {
				e.addTyped(typeKey(t, 0), fxEff{e: 1})
			}
		}
	}
	return e
}

// resolves reports whether what is written of the value at the sink k
// while an interface holds a type can go to f's context or a call's
// result: to what keeps or resolves types.
func (f *fxFunc) resolves(k sinkKey) bool {
	if r, ok := f.resolve[k]; ok {
		return r
	}
	r := false
	for _, fr := range f.sinks[k] {
		if f.keys[fr.root] == keyCtx || len(f.rel[fr.root]) > 0 {
			r = true
			break
		}
	}
	if f.resolve == nil {
		f.resolve = map[sinkKey]bool{}
	}
	f.resolve[k] = r
	return r
}

// resultWrites gives through what writing as e does of the result j of
// f's call ci does, while the result holds the type t: of what the
// functions the call can call that can return t return.
func (x *effects) resultWrites(f *fxFunc, ci, j int, t uint32, e fxEff, through func(relMap, tEff)) {
	g := f.calls[ci]
	if g == nil {
		return
	}
	ms := g.members
	if g.s != nil {
		ms = []*fxFunc{g}
	}
	// Methods often relate their results to their args alike.
	type resRel struct {
		k uint64
		r effsum.Rel
	}
	done := map[resRel]bool{}
	rm := relMap{}
	for _, m := range ms {
		if ts := m.typesOf(j); !ts.top && !ts.has(t) || j >= len(m.res) {
			continue
		}
		for k, r2 := range m.res[j] {
			if done[resRel{k, r2}] {
				continue
			}
			done[resRel{k, r2}] = true
			var from relMap
			switch k &^ keyMask {
			case keyParam:
				from = f.sinkRel(effsum.SinkArg, ci, int(k&keyMask))
			case keyCtx:
				from = f.sinkRel(effsum.SinkCallee, ci, 0)
			default:
				continue
			}
			clear(rm)
			for k2, r1 := range from {
				rm.add(k2, r2.Then(&r1))
			}
			through(rm, tEff{fxEff: e})
		}
	}
}

// argTypes returns the dynamic types of the arg i of f's call ci, as far
// as known.
func (x *effects) argTypes(f *fxFunc, ci, i int) typeSet {
	k := [2]int{ci, i}
	if ts, ok := f.argTypes[k]; ok {
		return ts
	}
	if f.argTypes == nil {
		f.argTypes = map[[2]int]typeSet{}
	}
	ts := x.typesAt(f, sinkKey{effsum.SinkArg, ci, i})
	f.argTypes[k] = ts
	return ts
}

func minDepth(a, b int) int {
	if a < 0 || b >= 0 && b < a {
		return b
	}
	return a
}

func (x *effects) codeReadOnly(id uint32) bool {
	ro, ok := x.readOnly[id]
	if !ok {
		ro = x.c.codeReadOnly(x.c.graph.syms[id].name)
		x.readOnly[id] = ro
	}
	return ro
}

// codeReadOnly reports whether the machine code of the function name
// stores to nothing but its stack and calls nothing.
func (c *conv) codeReadOnly(name string) bool {
	if runtime.GOARCH != "amd64" {
		return false
	}
	fns := c.textByName(name)
	if len(fns) == 0 {
		return false
	}
	for _, f := range fns {
		code := make([]byte, f.size)
		if !c.in.text(f.addr, code) {
			return false
		}
		for pc := 0; pc < len(code); {
			inst, err := x86asm.Decode(code[pc:], 64)
			if err != nil {
				return false
			}
			pc += inst.Len
			op := inst.Op
			switch {
			case op == x86asm.CALL || op == x86asm.LCALL || op == x86asm.LJMP || op == x86asm.SYSCALL:
				return false
			case op == x86asm.MOVSB || op == x86asm.MOVSW || op == x86asm.MOVSD || op == x86asm.MOVSQ ||
				op == x86asm.STOSB || op == x86asm.STOSW || op == x86asm.STOSD || op == x86asm.STOSQ:
				return false
			}
			for i, a := range inst.Args {
				if a == nil {
					break
				}
				switch a := a.(type) {
				case x86asm.Rel:
					// A jump out of the function is a call.
					if t := pc + int(a); t < 0 || t >= len(code) {
						return false
					}
				case x86asm.Mem:
					if a.Base != x86asm.RSP && memWrites(op, i) {
						return false
					}
				}
			}
		}
	}
	return true
}

// ge returns what the function s of the graph and its callees write of
// the globals it refers to, or false if it has no summary.
func (x *effects) ge(s uint32) (map[uint32]fxEff, bool) {
	f := x.funcs[s]
	if f == nil || f.s == nil && !x.reused {
		return nil, false
	}
	return f.ge, true
}

// stores calls fn for each store the function s of the graph makes of
// a global's memory or a node into another global's, or false if it has
// no summary.
func (x *effects) stores(s uint32, fn func(t stKey, h uint64, r effsum.Rel)) bool {
	f := x.funcs[s]
	if f == nil || f.s == nil && !x.reused {
		return false
	}
	for k, m := range f.st {
		for t, r := range m {
			fn(t, k, r)
		}
	}
	return true
}

// nodeEffects returns what the function s of the graph and its callees
// write of nodes.
func (x *effects) nodeEffects(s uint32) map[uint32]fxEff {
	if f := x.funcs[s]; f != nil {
		return f.ne
	}
	return nil
}

// nodeAddrBase marks the need walk's addresses of nodes: nodeAddrBase|i
// is the node i.
const nodeAddrBase = 1 << 62

// needNode gives what the node i points to the need n: the globals and
// nodes the result of its function is of.
func (c *conv) needNode(i uint32, n effsum.Depths) {
	o := c.fx.nodeOut(i)
	for _, m := range o.sets {
		c.addNeed(nodeAddrBase|uint64(m), n, true)
	}
	for _, e := range o.edges {
		w, ex := e.rel.Writes(n)
		if ex >= 0 {
			w.AddFrom(ex)
		}
		if w == 0 {
			continue
		}
		switch e.k &^ keyMask {
		case keyGlobal:
			if a, ok := c.needAddr(uint32(e.k)); ok {
				c.addNeed(a, w, true)
			}
		case keyNode:
			c.addNeed(nodeAddrBase|e.k&keyMask, w, true)
		}
	}
}

// A nodeOut is what a node points to: for a set's, the nodes of its
// functions' results, which are what it is; for a function's, the globals
// and nodes its result is of.
type nodeOut struct {
	sets  []uint32
	edges []nodeEdge
}

type nodeEdge struct {
	k   uint64
	rel effsum.Rel
}

// nodeOut returns what the node i points to.
func (x *effects) nodeOut(i uint32) *nodeOut {
	for int(i) >= len(x.outs) {
		x.outs = append(x.outs, nil)
	}
	if o := x.outs[i]; o != nil {
		return o
	}
	rn := x.nodes[i]
	h := rn.f
	o := &nodeOut{}
	if h.s == nil {
		for _, m := range h.members {
			o.sets = append(o.sets, uint32(x.node(m, rn.j)&keyMask))
		}
	} else {
		if rn.j < len(h.resG) {
			for k, r := range h.resG[rn.j] {
				o.edges = append(o.edges, nodeEdge{k, r})
			}
		}
		for _, fr := range h.sinks[sinkKey{effsum.SinkResult, rn.j, 0}] {
			r := &h.s.Roots[fr.root]
			if r.Kind != effsum.RootResult {
				continue
			}
			if g := h.calls[r.A]; g != nil {
				o.edges = append(o.edges, nodeEdge{x.node(g, r.B), *fr.rel})
			}
		}
	}
	x.outs[i] = o
	return o
}

// nodeName returns, for the log, the name of the node i.
func (x *effects) nodeName(i uint32) string {
	if x.reused {
		return x.names[i]
	}
	rn := x.nodes[i]
	return fmt.Sprintf("result %d of %s", rn.j, x.name(rn.f))
}

// needWalk finds the memory the code reached writes: from each global it
// writes, what is at the depths it writes. need holds, for each object
// or global by its start, the depths below it that are written: bit 0 it,
// bit 1 what it points to. A map's own memory, its tables and groups, is
// at the depth of its header.
type needWalk struct {
	need     map[uint64]effsum.Depths
	from     map[uint64]int32
	internal map[uint64]uint64 // a map's own memory, walked with its header
	maps     map[uint64]*rtype // map headers, with the map's type
	work     []uint64
	// links holds, for each global, the globals stored in its memory.
	links map[uint64][]needLink

	// Why each is written, for the log: what holds it, or the code that
	// writes it; and those of what is being walked.
	by     map[uint64]uint64
	byText map[uint64]uint32
	holder uint64
	text   uint32
}

func newNeedWalk() *needWalk {
	return &needWalk{need: map[uint64]effsum.Depths{}, from: map[uint64]int32{}, internal: map[uint64]uint64{}, maps: map[uint64]*rtype{},
		by: map[uint64]uint64{}, byText: map[uint64]uint32{}, text: gNone, links: map[uint64][]needLink{}}
}

// below returns the depths below what is one level down from a holder
// with need n.
func below(n effsum.Depths) effsum.Depths {
	m := n >> 1
	if n&(1<<31) != 0 {
		m |= 1 << 31
	}
	return m
}

const allDepths = ^effsum.Depths(0)

// A needLink is a global stored in the memory at depth from another, as
// rel relates the value stored to the global.
type needLink struct {
	depth int
	h     uint64
	rel   effsum.Rel
}

// needLinkTo records that the code reached stores the global or node h
// in the memory t of a global, as r relates them.
func (c *conv) needLinkTo(t stKey, h uint64, r effsum.Rel) {
	g, ok := c.needAddr(t.g)
	if !ok {
		return
	}
	ha := nodeAddrBase | h&keyMask
	if h&^keyMask == keyGlobal {
		if ha, ok = c.needAddr(uint32(h)); !ok {
			return
		}
	}
	nw := c.reach.nw
	l := needLink{t.depth, ha, r}
	nw.links[g] = append(nw.links[g], l)
	if n := nw.need[g]; n != 0 {
		c.needThrough(g, l, n)
	}
}

// needThrough adds to the global a link from the global g holds the need
// from g's need n.
func (c *conv) needThrough(g uint64, l needLink, n effsum.Depths) {
	at := n >> l.depth
	if l.depth > 0 && n&(1<<31) != 0 {
		at |= ^effsum.Depths(0) << (31 - l.depth)
	}
	w, e := l.rel.Writes(at)
	if e >= 0 {
		w.AddFrom(e)
	}
	if w == 0 {
		return
	}
	nw := c.reach.nw
	holder := nw.holder
	nw.holder = g
	c.addNeed(l.h, w, true)
	nw.holder = holder
}

// needAddr returns the start of the global s of the graph, if the code
// reached writing it matters.
func (c *conv) needAddr(s uint32) (uint64, bool) {
	i, ok := c.in.byName[c.graph.syms[s].name]
	if !ok {
		return 0, false
	}
	a := c.in.syms[i].addr
	if sec := c.in.section(a); sec == nil || !sec.write || c.transparentGlobal(&c.in.syms[i]) {
		return 0, false
	}
	return a, true
}

// addNeed adds n to the need of what starts at a.
func (c *conv) addNeed(a uint64, n effsum.Depths, walk bool) {
	nw := c.reach.nw
	old := nw.need[a]
	if old|n == old {
		return
	}
	nw.need[a] = old | n
	for _, l := range nw.links[a] {
		c.needThrough(a, l, old|n)
	}
	if old&1 == 0 && n&1 != 0 {
		nw.from[a] = c.reach.cur
	}
	// For the log: what gave it its first need, or the need to be closed.
	if (old == 0 || old&1 == 0 && n&1 != 0) && c.opt.Log != nil {
		if nw.holder != 0 {
			nw.by[a] = nw.holder
		} else {
			nw.byText[a] = nw.text
		}
	}
	if walk {
		nw.work = append(nw.work, a)
	}
}

// needGlobal adds the effects e of the code reached on the global s of
// the graph.
func (c *conv) needGlobal(s uint32, e fxEff) {
	if a, ok := c.needAddr(s); ok {
		c.addNeed(a, e.depths(), true)
	}
}

// needAgain walks what starts at a again, for what writes put there.
func (c *conv) needAgain(a uint64) {
	nw := c.reach.nw
	if h := nw.internal[a]; h != 0 {
		a = h
	}
	if nw.need[a] != 0 {
		nw.work = append(nw.work, a)
	}
}

// needRefs adds the depths from d of the globals the graph symbol s
// refers to.
func (c *conv) needRefs(s uint32, d int) {
	g := c.graph
	for _, r := range g.syms[s].refs {
		if g.syms[r].flags&(gText|gType) == 0 {
			c.needGlobal(r, fxEff{e: d})
		}
	}
}

// needPtr adds n to the need of what p points to.
func (c *conv) needPtr(p uint64, n effsum.Depths) {
	if p == 0 || n == 0 {
		return
	}
	if c.in.isHeap(p) {
		o, _ := c.in.object(p)
		if o == nil || o.fn < 0 || c.runtimeObj(o) {
			return
		}
		c.addNeed(o.addr, n, true)
		return
	}
	s, _ := c.in.symAt(p)
	sec := c.in.section(p)
	if s == nil || sec == nil || !sec.write || c.transparentGlobal(s) {
		return
	}
	c.addNeed(s.addr, n, true)
}

// needDrain walks what has more need, until nothing does.
func (c *conv) needDrain() {
	nw := c.reach.nw
	for len(nw.work) > 0 {
		a := nw.work[len(nw.work)-1]
		nw.work = nw.work[:len(nw.work)-1]
		n := nw.need[a]
		nw.holder = a
		if a&nodeAddrBase != 0 {
			c.needNode(uint32(a), n)
			continue
		}
		if nw.internal[a] != 0 {
			continue
		}
		if t, ok := nw.maps[a]; ok {
			c.needMap(a, t, n)
			continue
		}
		if c.in.isHeap(a) {
			o, end := c.in.object(a)
			if o == nil || o.typ == 0 {
				continue
			}
			t, err := c.typeAt(o.typ)
			if err != nil || t.size == 0 {
				continue
			}
			if t.name == "internal/runtime/maps.Map" || t.name == "runtime.hchan" {
				// A map or channel reached as other than one: what
				// its own memory is the tool does not follow.
				c.addNeed(a, allDepths, false)
				n = allDepths
			}
			c.layout(t)
			for off := uint64(0); off+t.size <= end-o.addr; off += t.size {
				c.needVal(o.addr+off, t, n)
				if t.closure {
					break
				}
			}
			continue
		}
		if s, _ := c.in.symAt(a); s != nil {
			if t := c.globalType(s); t != nil {
				c.needVal(s.addr, t, n)
			} else if down := below(n); down != 0 {
				// Without its type, every word that points somewhere.
				for off := uint64(0); off+8 <= s.size; off += 8 {
					p, _ := c.word(s.addr + off)
					c.needPtr(p, down)
				}
			}
		}
	}
	nw.holder = 0
}

// needVal adds to what the value of type t at a points to the need of a
// holder with need n.
func (c *conv) needVal(a uint64, t *rtype, n effsum.Depths) {
	if resetType(t) {
		return
	}
	c.layout(t)
	if len(t.ptrs) == 0 && !t.closure {
		return
	}
	down := below(n)
	if down == 0 {
		return
	}
	switch t.kind {
	case abi.String:
	case abi.Slice, abi.Pointer, abi.UnsafePointer, abi.Func:
		p, _ := c.word(a)
		c.needPtr(p, down)
	case abi.Chan:
		// The tool does not follow a channel's buffer.
		p, _ := c.word(a)
		c.needPtr(p, allDepths)
	case abi.Map:
		p, _ := c.word(a)
		if p == 0 {
			return
		}
		o, _ := c.in.object(p)
		if o == nil || o.addr != p || o.fn < 0 {
			c.needPtr(p, allDepths)
			return
		}
		c.reach.nw.maps[p] = t
		c.addNeed(p, down, true)
	case abi.Interface:
		tw, _ := c.word(a)
		dw, _ := c.word(a + 8)
		if tw == 0 || dw == 0 {
			return
		}
		var dyn *rtype
		if t.iface {
			typ, ok := uint64(0), false
			if s, off := c.in.symAt(tw); s != nil && off == 0 {
				typ, ok = c.word(tw + 8)
			} else if it, found := c.in.itabs[tw]; found {
				typ, ok = it[1], true
			}
			if !ok {
				c.needPtr(dw, allDepths)
				return
			}
			dyn, _ = c.typeAt(typ)
		} else {
			dyn, _ = c.typeAt(tw)
		}
		if dyn == nil {
			c.needPtr(dw, allDepths)
			return
		}
		if dyn.size == 0 {
			// The runtime's or the linker's zero-size value, at an
			// address another symbol can start at.
			return
		}
		if dyn.tflag&abi.TFlagDirectIface != 0 {
			c.needVal(a+8, dyn, n)
		} else {
			c.needPtr(dw, down)
		}
	case abi.Array:
		c.layout(t.elem)
		if len(t.elem.ptrs) == 0 && !t.elem.closure {
			return
		}
		for i := range t.len {
			c.needVal(a+i*t.elem.size, t.elem, n)
		}
	case abi.Struct:
		pool := t.name == "sync.Pool"
		for _, fd := range t.fields {
			if pool && fd.name != "New" {
				continue
			}
			c.needVal(a+fd.off, fd.typ, n)
		}
	}
}

// needMap gives the map whose header is at p, of type t, the need n: its
// own memory n, and what its keys and elements point to below that.
func (c *conv) needMap(p uint64, t *rtype, n effsum.Depths) {
	parts, ents, ok := c.mapParts(p, t)
	if !ok {
		// Memory the tool cannot read as a map: all of it.
		delete(c.reach.nw.maps, p)
		c.addNeed(p, allDepths, true)
		return
	}
	nw := c.reach.nw
	for _, q := range parts {
		if q == p {
			continue
		}
		nw.internal[q] = p
		c.addNeed(q, n, false)
	}
	for _, e := range ents {
		c.needVal(e[0], t.key, n)
		c.needVal(e[1], t.elem, n)
	}
}

// mapParts returns the objects of the map whose header is at p, of type
// t, its header first, and the addresses of its keys and elements.
func (c *conv) mapParts(p uint64, t *rtype) (parts []uint64, ents [][2]uint64, ok bool) {
	hdr := c.bytes(p, mapHeaderSize)
	if hdr == nil {
		return nil, nil, false
	}
	le := binary.LittleEndian
	dirPtr := le.Uint64(hdr[16:])
	dirLen := le.Uint64(hdr[24:])
	m := &t.m
	if m.groupSize == 0 {
		return nil, nil, false
	}
	parts = append(parts, p)
	obj := func(a uint64) bool {
		o, _ := c.in.object(a)
		if o == nil {
			return false
		}
		parts = append(parts, o.addr)
		return true
	}
	group := func(g uint64) bool {
		ctrl, ok := c.word(g)
		if !ok {
			return false
		}
		for i := range uint64(slotsPerGroup) {
			if byte(ctrl>>(8*i))&0x80 != 0 {
				continue
			}
			k := g + m.keysOff + i*m.keyStride
			e := g + m.elemsOff + i*m.elemStride
			if m.flags&abi.MapIndirectKey != 0 {
				k, _ = c.word(k)
				if !obj(k) {
					return false
				}
			}
			if m.flags&abi.MapIndirectElem != 0 {
				e, _ = c.word(e)
				if !obj(e) {
					return false
				}
			}
			ents = append(ents, [2]uint64{k, e})
		}
		return true
	}
	switch {
	case dirPtr == 0:
	case dirLen == 0:
		if !c.covers(dirPtr, m.groupSize) || !obj(dirPtr) || !group(dirPtr) {
			return nil, nil, false
		}
	case dirLen&(dirLen-1) != 0 || !c.covers(dirPtr, 8*dirLen):
		return nil, nil, false
	default:
		if !obj(dirPtr) {
			return nil, nil, false
		}
		seen := map[uint64]bool{}
		for i := range dirLen {
			tp, _ := c.word(dirPtr + 8*i)
			if tp == 0 || seen[tp] {
				continue
			}
			seen[tp] = true
			data, _ := c.word(tp + 16)
			mask, _ := c.word(tp + 24)
			if !c.covers(tp, 32) || mask >= maxTableGroups || mask&(mask+1) != 0 || !c.covers(data, (mask+1)*m.groupSize) {
				return nil, nil, false
			}
			if !obj(tp) || !obj(data) {
				return nil, nil, false
			}
			for g := range mask + 1 {
				if !group(data + g*m.groupSize) {
					return nil, nil, false
				}
			}
		}
	}
	return parts, ents, true
}

// whyWritten returns why the code reached writes what starts at a.
func (c *conv) whyWritten(a uint64) string {
	nw := c.reach.nw
	var b strings.Builder
	for range 64 {
		if h, ok := nw.by[a]; ok {
			b.WriteString(" <- ")
			b.WriteString(c.memName(h))
			a = h
			continue
		}
		if t, ok := nw.byText[a]; ok && t != gNone {
			b.WriteString(" by ")
			b.WriteString(c.graph.syms[t].name)
			if s, _ := c.in.symAt(a); s != nil && c.fx != nil {
				for _, id := range c.graph.byName[s.name] {
					b.WriteString(c.fx.explain(c.fx.funcs[t], keyGlobal|uint64(id)))
				}
			}
		}
		break
	}
	return b.String()
}

func (c *conv) memName(a uint64) string {
	if a&nodeAddrBase != 0 {
		return c.fx.nodeName(uint32(a))
	}
	if c.in.isHeap(a) {
		if o, _ := c.in.object(a); o != nil && o.typ != 0 {
			if t, err := c.typeAt(o.typ); err == nil {
				return fmt.Sprintf("%#x (%s)", a, t.name)
			}
		}
		return fmt.Sprintf("%#x", a)
	}
	if s, _ := c.in.symAt(a); s != nil {
		return s.name
	}
	return fmt.Sprintf("%#x", a)
}
