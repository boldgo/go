// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

// The flow solver reads the flow summaries the compiler wrote for the
// reachable functions (cmd/internal/flowsum) and computes the labels each
// node can hold: dynamic types, funcs, container objects, dictionaries,
// constant strings, method values, and two unknowns, any value and any
// string.
//
// Each function has one copy of its nodes. Functions meet at calls,
// struct fields (one node per field of a struct type), globals, and the
// parts of container objects. Values that stand for what they point to
// are unified. Reflection is one node, R: what flows into it is visible to
// reflection, and what reflection can give back is the label lR, which
// stands for everything in R. Unsafe pointer conversions join R.

import (
	"encoding/binary"
	"fmt"
	"internal/abi"
	"math/bits"
	"os"
	"runtime"
	"runtime/debug"
	"runtime/pprof"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"

	"cmd/internal/flowsum"
	"cmd/link/internal/loader"
)

// Label kinds.
const (
	lType    uint8 = iota // sym: type descriptor
	lFunc                 // sym: text symbol
	lObj                  // a slice, map or chan: sym its type, node its site
	lDict                 // sym: dictionary
	lStr                  // name: the string
	lMethod               // a method value: sym the method, node the receiver
	lIMethod              // an interface method value: name the method, node the receiver
	lBox                  // an interface holding a pointer: node is what it points to
	lTop                  // any value
	lTopStr               // any string
	lR                    // everything in R
	lTmpl                 // a template of the set made at call site node
)

type flabel struct {
	kind uint8
	sym  loader.Sym
	node int32
	name int32
}

// Constraint kinds. A constraint is attached to a node and applied to
// each label the node gets.
const (
	cLoad       = iota // a := part b of the container
	cStore             // part b of the container := a
	cAlias             // a is part b of the container
	cCopyFrom          // copy(container, a)
	cCopyTo            // copy(a, container)
	cCallIface         // call site a with the node as receiver
	cCallFunc          // call site a with the node as the func
	cDictSlot          // a := slot b of the dictionary
	cRCallIface        // reflection calls the method named a on the node's types
	cAssert            // the node asserted to type b flows into a
)

type fcons struct {
	kind uint8
	a, b int32
	t    int32 // name of the part's type for the element constraints, or -1
}

type fcall struct {
	args, results []int32
	name          int32 // method name for interface calls
	static        bool
	refl          bool // in reflection's own code
}

type flowFunc struct {
	sym   loader.Sym
	sum   *flowsum.Summary
	base  int32
	syms  []loader.Sym
	byref []bool
	used  []bool  // params and results the ops use
	subst []int32 // the node standing for each node
}

type flowSolver struct {
	ctxt *Link
	ldr  *loader.Loader
	all  bool // unsafe conversions everywhere join R, not just in reflect

	parent []int32
	pts    [][]int32
	adj    [][]int32 // copy edges as nodes, constraints as ^index
	done   []int32
	queued []bool
	bits   [][]uint64 // per node with many labels: the labels as a bitset
	cnt    []int32    // per node: its number of labels
	work   []int32

	labels  []flabel
	labelOf map[flabel]int32
	parts   []int32 // per label: its first part node, or -1

	cons  []fcons
	onR   []bool
	calls []fcall
	bound map[[3]int32]struct{}

	funcs   map[loader.Sym]*flowFunc
	pending []*flowFunc
	names   map[string]int32
	nameStr []string

	keyParent  []int32
	fields     map[[2]int32]int32
	keyFields  map[int32][]int32
	unsafeKeys map[int32]bool
	reflKeys   map[int32]loader.Sym // struct keys of types in R: the type
	wKeys      map[int32]loader.Sym // struct keys of types reflection writes: the type
	wT         map[loader.Sym]bool
	globals    map[loader.Sym]int32

	methods   map[loader.Sym][]fmethod
	imeths    map[loader.Sym][]fmethod
	data      map[int32]int32 // interface node: its data words
	partNames map[[2]int32]int32
	impl      map[loader.Sym]*implBits
	implByNm  map[int32][]loader.Sym
	ifaceTs   []loader.Sym     // the reachable types converted to interfaces
	topNames  map[topName]bool // calls of a method of any value
	dictRel   map[loader.Sym]map[int32]loader.Sym
	reflT     map[loader.Sym]bool
	reflF     map[loader.Sym]bool
	unsafeT   map[loader.Sym]bool
	topCalls  map[int32]bool
	derived   map[[2]int32]int32

	R, panics       int32
	W               int32 // what reflection can write
	Rs              int32 // what code stores through pointers reflection gives
	top, topStr, rl int32
	empty           int32 // a node that never holds a label
	kinds           map[loader.Sym]uint8
	ltrack          map[loader.Sym]bool
	siteObjs        bool // a label per site for the containers of interfaces and funcs
	locT            map[loader.Sym]bool

	tmplCalls  []tmplCall
	later      []flowLater
	indirect   string                    // a template text entry used as a func value
	tmplRefl   string                    // a template text entry or Execute reflection can call
	tmplFuncs  string                    // a Funcs reflection can call
	reflAll    map[loader.Sym]bool       // types reflection calls all exported methods of
	funcType   map[loader.Sym]loader.Sym // a func's type, where it is converted to an interface
	tmplAPIs   map[loader.Sym]string
	mismatches []string
	nosums     []string
	unknownOps map[string]int // OpUnknown ops by package
	concats    []fconcat
	strSeeds   [][2]int32     // node and string label of each string source
	reflNames  map[int32]bool // names reflection calls methods by
	waiting    map[flowLater]bool
	stats      struct{ mismatch, nosum, unions, cycles int }
	nedges     int // edges added
	collapseAt int // nedges at which to collapse cycles next

	start, deadline, report time.Time
	stop                    bool // past the deadline
	npts, steps             int
}

// A flowLater is a call, or with c -1 a reflection call, of a function
// that is not reachable yet.
type flowLater struct {
	c, recv int32
	fn      loader.Sym
}

type fmethod struct {
	name     int32
	mtyp     loader.Sym
	ifn, tfn loader.Sym
}

// A tmplCall is a call into text/template or html/template from outside
// them: a static call at site, or a dynamic one with site -1 and caller 0.
// A method's receiver is its first arg.
type tmplCall struct {
	callee, caller loader.Sym
	site           int32
	args           []int32
}

// solverGC lowers the GC target, unless it is lower already, while the
// solver lives. Its heap is mostly bitsets, which have no pointers and
// cost little to mark, and at the default target its garbage doubles the
// link's peak memory. The result restores the target.
func solverGC() (restore func()) {
	old := debug.SetGCPercent(25)
	if old < 25 {
		debug.SetGCPercent(old)
	}
	return func() { debug.SetGCPercent(old) }
}

func newFlowSolver(ctxt *Link, all bool) *flowSolver {
	s := &flowSolver{
		ctxt: ctxt, ldr: ctxt.loader, all: all,
		labelOf: map[flabel]int32{},
		bound:   map[[3]int32]struct{}{}, funcs: map[loader.Sym]*flowFunc{},
		names: map[string]int32{}, fields: map[[2]int32]int32{},
		keyFields: map[int32][]int32{}, unsafeKeys: map[int32]bool{}, reflKeys: map[int32]loader.Sym{},
		wKeys: map[int32]loader.Sym{}, wT: map[loader.Sym]bool{},
		globals: map[loader.Sym]int32{}, methods: map[loader.Sym][]fmethod{},
		imeths: map[loader.Sym][]fmethod{}, impl: map[loader.Sym]*implBits{}, data: map[int32]int32{},
		partNames: map[[2]int32]int32{},
		dictRel:   map[loader.Sym]map[int32]loader.Sym{}, reflT: map[loader.Sym]bool{},
		reflF: map[loader.Sym]bool{}, unsafeT: map[loader.Sym]bool{},
		topCalls: map[int32]bool{}, topNames: map[topName]bool{}, derived: map[[2]int32]int32{},
		waiting: map[flowLater]bool{}, unknownOps: map[string]int{},
		tmplAPIs: map[loader.Sym]string{},
	}
	s.R = s.newNode()
	s.W = s.newNode()
	s.Rs = s.newNode()
	s.edge(s.Rs, s.R)
	s.panics = s.newNode()
	s.empty = s.newNode()
	s.kinds = map[loader.Sym]uint8{}
	s.ltrack = map[loader.Sym]bool{}
	s.locT = map[loader.Sym]bool{}
	s.top = s.label(flabel{kind: lTop})
	s.topStr = s.label(flabel{kind: lTopStr})
	s.rl = s.label(flabel{kind: lR})
	s.reflInit()
	return s
}

// Nodes and labels.

func (s *flowSolver) newNode() int32 {
	n := int32(len(s.parent))
	s.parent = append(s.parent, n)
	s.pts = append(s.pts, nil)
	s.adj = append(s.adj, nil)
	s.done = append(s.done, 0)
	s.queued = append(s.queued, false)
	s.bits = append(s.bits, nil)
	s.cnt = append(s.cnt, 0)
	return n
}

func (s *flowSolver) find(n int32) int32 {
	r := n
	for s.parent[r] != r {
		r = s.parent[r]
	}
	for s.parent[n] != r {
		s.parent[n], n = r, s.parent[n]
	}
	return r
}

func (s *flowSolver) has(r, l int32) bool {
	if b := s.bits[r]; b != nil {
		w := int(l >> 6)
		return w < len(b) && b[w]&(1<<(l&63)) != 0
	}
	for _, x := range s.pts[r] {
		if x == l {
			return true
		}
	}
	return false
}

func (s *flowSolver) push(r int32) {
	if !s.queued[r] {
		s.queued[r] = true
		s.work = append(s.work, r)
	}
}

func (s *flowSolver) addLabel(n, l int32) {
	r := s.find(n)
	if l == s.rl && r == s.R || s.has(r, l) {
		return
	}
	s.pts[r] = append(s.pts[r], l)
	s.cnt[r]++
	if s.npts++; s.npts&0xffff == 0 {
		s.tick()
	}
	if s.bits[r] != nil {
		s.setBit(r, l)
	} else if len(s.pts[r]) > 32 {
		// A node with many labels keeps them as a bitset, and in pts
		// only the ones not processed yet.
		for _, x := range s.pts[r] {
			s.setBit(r, x)
		}
		s.pts[r] = append([]int32(nil), s.pts[r][s.done[r]:]...)
		s.done[r] = 0
	}
	s.push(r)
}

// labelsOf returns the labels of the root r.
func (s *flowSolver) labelsOf(r int32) []int32 {
	b := s.bits[r]
	if b == nil {
		return s.pts[r]
	}
	out := make([]int32, 0, s.cnt[r])
	for w, x := range b {
		for x != 0 {
			out = append(out, int32(w*64+bits.TrailingZeros64(x)))
			x &= x - 1
		}
	}
	return out
}

// processed returns the labels of the root r its edges and constraints
// have met: for a node with a bitset, all its labels.
func (s *flowSolver) processed(r int32) []int32 {
	if s.bits[r] != nil {
		return s.labelsOf(r)
	}
	return s.pts[r][:s.done[r]]
}

func (s *flowSolver) setBit(r, l int32) {
	w := int(l >> 6)
	b := s.bits[r]
	if w >= len(b) {
		b = append(b, make([]uint64, w+1-len(b)+len(s.labels)/64/4)...)
		s.bits[r] = b
	}
	b[w] |= 1 << (l & 63)
}

func (s *flowSolver) label(l flabel) int32 {
	if i, ok := s.labelOf[l]; ok {
		return i
	}
	i := int32(len(s.labels))
	s.labels = append(s.labels, l)
	s.parts = append(s.parts, -1)
	s.labelOf[l] = i
	return i
}

func (s *flowSolver) part(o int32, p int) int32 {
	if s.parts[o] < 0 {
		s.parts[o] = s.newNode()
		s.newNode()
		s.newNode()
	}
	return s.parts[o] + int32(p)
}

// edge makes everything in a flow into b.
func (s *flowSolver) edge(a, b int32) {
	ra, rb := s.find(a), s.find(b)
	if ra == rb {
		return
	}
	s.adj[ra] = append(s.adj[ra], rb)
	s.nedges++
	if b := s.bits[ra]; b != nil {
		for w, x := range b {
			for x != 0 {
				s.addLabel(rb, int32(w*64+bits.TrailingZeros64(x)))
				x &= x - 1
			}
		}
		return
	}
	for i := 0; i < len(s.pts[ra]); i++ {
		s.addLabel(rb, s.pts[ra][i])
	}
}

// union makes a and b one node.
func (s *flowSolver) union(a, b int32) {
	ra, rb := s.find(a), s.find(b)
	if ra == rb {
		return
	}
	if ra == s.R {
		s.joinR(rb)
		return
	}
	if rb == s.R {
		s.joinR(ra)
		return
	}
	if s.cnt[ra]+int32(len(s.adj[ra])) < s.cnt[rb]+int32(len(s.adj[rb])) {
		ra, rb = rb, ra
	}
	s.stats.unions++
	s.parent[rb] = ra
	small := s.labelsOf(rb)
	s.pts[rb] = nil
	s.cnt[rb] = 0
	s.bits[rb] = nil
	moved := s.adj[rb]
	s.adj[rb] = nil
	s.adj[ra] = append(s.adj[ra], moved...)
	// The labels ra has processed have not met rb's edges and constraints.
	for _, l := range s.processed(ra) {
		for _, a := range moved {
			if a >= 0 {
				s.addLabel(a, l)
			} else {
				s.apply(ra, ^a, l)
			}
		}
	}
	for _, l := range small {
		s.addLabel(ra, l)
	}
}

func (s *flowSolver) addCons(n int32, c fcons) {
	ci := int32(len(s.cons))
	s.cons = append(s.cons, c)
	s.onR = append(s.onR, false)
	r := s.find(n)
	s.adj[r] = append(s.adj[r], ^ci)
	for _, l := range s.processed(r) {
		s.apply(r, ci, l)
	}
}

func (s *flowSolver) intern(v string) int32 {
	if i, ok := s.names[v]; ok {
		return i
	}
	i := int32(len(s.nameStr))
	s.nameStr = append(s.nameStr, v)
	s.names[v] = i
	return i
}

// Fields and globals.

func (s *flowSolver) keyRoot(k int32) int32 {
	for int(k) >= len(s.keyParent) {
		s.keyParent = append(s.keyParent, int32(len(s.keyParent)))
	}
	for s.keyParent[k] != k {
		k = s.keyParent[k]
	}
	return k
}

func (s *flowSolver) field(key, i int32) int32 {
	k := s.keyRoot(key)
	if n, ok := s.fields[[2]int32{k, i}]; ok {
		return n
	}
	n := s.newNode()
	s.fields[[2]int32{k, i}] = n
	s.keyFields[k] = append(s.keyFields[k], i)
	switch {
	case s.unsafeKeys[k] || s.reflKey(k):
		s.joinR(n)
	case s.wField(k, i):
		s.joinR(n)
		s.edge(n, s.W)
	case s.reflField(k, i):
		s.edge(n, s.R)
	}
	return n
}

// wField reports whether reflection can set field i of the struct type
// of key k: reflection writes k's type and the field is exported.
func (s *flowSolver) wField(k, i int32) bool {
	t, ok := s.wKeys[k]
	return ok && exported(decodetypeStructFieldName(s.ldr, s.ctxt.Arch, t, int(i)))
}

// reflField reports whether reflection can read field i of the struct
// type of key k: k's type is in R and the field is exported.
func (s *flowSolver) reflField(k, i int32) bool {
	t, ok := s.reflKeys[k]
	return ok && exported(decodetypeStructFieldName(s.ldr, s.ctxt.Arch, t, int(i)))
}

// structConv makes the fields of keys a and b one.
func (s *flowSolver) structConv(a, b int32) {
	ra, rb := s.keyRoot(a), s.keyRoot(b)
	if ra == rb {
		return
	}
	s.keyParent[rb] = ra
	for _, i := range s.keyFields[rb] {
		n := s.fields[[2]int32{rb, i}]
		delete(s.fields, [2]int32{rb, i})
		if m, ok := s.fields[[2]int32{ra, i}]; ok {
			s.union(m, n)
		} else {
			s.fields[[2]int32{ra, i}] = n
			s.keyFields[ra] = append(s.keyFields[ra], i)
		}
	}
	delete(s.keyFields, rb)
	if s.unsafeKeys[rb] && !s.unsafeKeys[ra] {
		s.unsafeKey(ra)
	} else if s.unsafeKeys[ra] {
		for _, i := range s.keyFields[ra] {
			s.joinR(s.fields[[2]int32{ra, i}])
		}
	}
	t, ok := s.reflKeys[ra]
	if !ok {
		t, ok = s.reflKeys[rb]
	}
	if ok {
		s.reflKeys[ra] = t
		for _, i := range s.keyFields[ra] {
			if s.reflField(ra, i) {
				s.edge(s.fields[[2]int32{ra, i}], s.R)
			}
		}
	}
	t, ok = s.wKeys[ra]
	if !ok {
		t, ok = s.wKeys[rb]
	}
	if ok {
		s.wKeys[ra] = t
		for _, i := range s.keyFields[ra] {
			if s.wField(ra, i) {
				n := s.fields[[2]int32{ra, i}]
				s.joinR(n)
				s.edge(n, s.W)
			}
		}
	}
}

func (s *flowSolver) global(g loader.Sym) int32 {
	if n, ok := s.globals[g]; ok {
		return n
	}
	n := s.newNode()
	s.globals[g] = n
	s.staticString(g, n)
	return n
}

// staticString labels the global string g with the string its data
// holds, for strings the compiler writes as data (go:embed).
func (s *flowSolver) staticString(g loader.Sym, n int32) {
	ldr := s.ldr
	t := ldr.SymGoType(g)
	if t == 0 {
		return
	}
	p := ldr.Data(t)
	if len(p) == 0 || decodetypeKind(s.ctxt.Arch, p) != abi.String {
		return
	}
	relocs := ldr.Relocs(g)
	for i := 0; i < relocs.Count(); i++ {
		if r := relocs.At(i); r.Off() == 0 && r.Sym() != 0 {
			s.strSeeds = append(s.strSeeds, [2]int32{n, s.str(ldr.DataString(r.Sym()))})
		}
	}
}

// R.

// joinR makes n part of R both ways.
func (s *flowSolver) joinR(n int32) {
	s.edge(n, s.R)
	s.addLabel(n, s.rl)
}

func (s *flowSolver) unsafeKey(k int32) {
	k = s.keyRoot(k)
	if s.unsafeKeys[k] {
		return
	}
	s.unsafeKeys[k] = true
	for _, i := range s.keyFields[k] {
		s.joinR(s.fields[[2]int32{k, i}])
	}
	if t := s.ldr.Lookup("type:"+s.nameStr[k], 0); t != 0 {
		s.unsafeType(t)
	}
}

// unsafeType joins R with the fields of the structs that memory of type
// t holds.
func (s *flowSolver) unsafeType(t loader.Sym) {
	if s.unsafeT[t] {
		return
	}
	s.unsafeT[t] = true
	ldr, arch := s.ldr, s.ctxt.Arch
	p := ldr.Data(t)
	if len(p) == 0 {
		return
	}
	switch decodetypeKind(arch, p) {
	case abi.Array:
		s.unsafeType(decodetypePtrElem(ldr, arch, t))
	case abi.Struct:
		s.unsafeKey(s.typeKey(t))
		for i, n := 0, decodetypeStructFieldCount(ldr, arch, t); i < n; i++ {
			s.unsafeType(decodetypeStructFieldType(s.ctxt, arch, t, i))
		}
	}
}

// typeKey is the field key of the struct type t, as the compiler names it.
func (s *flowSolver) typeKey(t loader.Sym) int32 {
	name := strings.TrimPrefix(s.ldr.SymName(t), "type:")
	p := s.ldr.Data(t)
	if len(p) > 0 && abi.TFlag(p[abi.TFlagOff(s.ctxt.Arch.PtrSize)])&abi.TFlagNamed != 0 {
		if i := strings.IndexByte(name, '['); i >= 0 {
			name = "generic:" + name[:i]
		}
	}
	return s.intern(name)
}

// reflLabel models what reflection can do with label l in R.
func (s *flowSolver) reflLabel(l int32) {
	lab := s.labels[l]
	switch lab.kind {
	case lFunc:
		s.bindR(lab.sym, -1)
	case lMethod:
		s.bindR(lab.sym, lab.node)
	case lIMethod:
		s.addCons(lab.node, fcons{kind: cRCallIface, a: lab.name})
	case lObj:
		// Reflection reads what the containers it holds hold, and code
		// stores into them through the pointers it gives. It writes only
		// those it makes and what reaches W.
		for p := 0; p < 3; p++ {
			n := s.part(l, p)
			if lab.node == -1 {
				s.joinR(n)
				continue
			}
			s.edge(n, s.R)
			s.edge(s.Rs, n)
		}
	case lBox:
		s.edge(lab.node, s.R)
		s.edge(s.Rs, lab.node)
	case lType:
		s.reflType(lab.sym)
		if s.reflNames != nil {
			s.reflMethods(lab.sym, nil)
		}
	}
}

// writeLabel handles label l reaching W: what reflection can write
// through it is R's both ways, and what that holds can be written too.
// R reaching W makes all R holds writable.
func (s *flowSolver) writeLabel(l int32) {
	lab := s.labels[l]
	switch lab.kind {
	case lR:
		s.edge(s.R, s.W)
	case lObj:
		for p := 0; p < 3; p++ {
			n := s.part(l, p)
			s.joinR(n)
			s.edge(n, s.W)
		}
	case lBox:
		s.joinR(lab.node)
		s.edge(lab.node, s.W)
	case lType:
		s.writeType(lab.sym)
	}
}

// writeType makes the exported fields of the structs a value of type t
// holds or points to writable: reflection can set them.
func (s *flowSolver) writeType(t loader.Sym) {
	if t == 0 || s.wT[t] {
		return
	}
	s.wT[t] = true
	switch s.kind(t) {
	case abi.Pointer, abi.Slice, abi.Array, abi.Chan:
		s.writeType(s.elemOf(t))
	case abi.Map:
		s.writeType(s.keyOf(t))
		s.writeType(s.elemOf(t))
	case abi.Struct:
		ldr, arch := s.ldr, s.ctxt.Arch
		k := s.keyRoot(s.typeKey(t))
		if _, ok := s.wKeys[k]; !ok {
			s.wKeys[k] = t
		}
		for i, nf := 0, decodetypeStructFieldCount(ldr, arch, t); i < nf; i++ {
			s.writeType(decodetypeStructFieldType(s.ctxt, arch, t, i))
			if !exported(decodetypeStructFieldName(ldr, arch, t, i)) {
				continue
			}
			if f, ok := s.fields[[2]int32{k, int32(i)}]; ok {
				s.joinR(f)
				s.edge(f, s.W)
			}
		}
	}
}

// bindR lets reflection call fn: its params get R and its results flow
// into it. recv, if not -1, is the receiver of a method value.
func (s *flowSolver) bindR(fn loader.Sym, recv int32) {
	if !s.ldr.AttrReachable(fn) {
		s.wait(flowLater{c: -1, fn: fn, recv: recv})
		return
	}
	f := s.fn(fn)
	if f == nil {
		return
	}
	if recv >= 0 && f.sum.NParam > 0 && f.used[0] {
		s.edge(recv, f.base)
	}
	if s.reflF[fn] {
		return
	}
	s.reflF[fn] = true
	if s.reflFn(fn) && s.reflOpOf(fn) == reflWrite {
		// Reflection writes through what reflection holds.
		s.addLabel(s.W, s.rl)
	}
	switch api := s.tmplAPIOf(fn); {
	case s.tmplRefl == "" && tmplRuns(api):
		s.tmplRefl = s.ldr.SymName(fn)
	case s.tmplFuncs == "" && api == "(*Template).Funcs":
		s.tmplFuncs = s.ldr.SymName(fn)
	}
	nin := int32(f.sum.NParam - f.sum.NResult)
	for i := int32(0); i < nin; i++ {
		if f.used[i] {
			s.addLabel(f.base+i, s.rl)
		}
	}
	for i := nin; i < int32(f.sum.NParam); i++ {
		if f.used[i] {
			s.edge(f.base+i, s.R)
		}
	}
}

// reflType models the values of type t, and of the types reflection
// reaches from it, that reflection can make, read and write.
func (s *flowSolver) reflType(t loader.Sym) {
	if t == 0 || s.reflT[t] {
		return
	}
	s.reflT[t] = true
	ldr, arch := s.ldr, s.ctxt.Arch
	p := ldr.Data(t)
	if len(p) == 0 {
		return
	}
	switch decodetypeKind(arch, p) {
	case abi.Pointer, abi.Array:
		s.reflType(decodetypePtrElem(ldr, arch, t))
	case abi.Slice, abi.Chan:
		s.reflType(decodetypePtrElem(ldr, arch, t))
		s.addLabel(s.R, s.label(flabel{kind: lObj, sym: t, node: -1}))
	case abi.Map:
		s.reflType(decodetypeMapKey(ldr, arch, t))
		s.reflType(decodetypeMapValue(ldr, arch, t))
		s.addLabel(s.R, s.label(flabel{kind: lObj, sym: t, node: -1}))
	case abi.Func:
		relocs := ldr.Relocs(t)
		for i := 0; i < decodetypeFuncInCount(arch, p); i++ {
			s.reflType(decodetypeFuncInType(ldr, arch, t, &relocs, i))
		}
		for i := 0; i < decodetypeFuncOutCount(arch, p); i++ {
			s.reflType(decodetypeFuncOutType(ldr, arch, t, &relocs, i))
		}
	case abi.Struct:
		k := s.keyRoot(s.typeKey(t))
		if _, ok := s.reflKeys[k]; !ok {
			s.reflKeys[k] = t
		}
		for i, n := 0, decodetypeStructFieldCount(ldr, arch, t); i < n; i++ {
			s.reflType(decodetypeStructFieldType(s.ctxt, arch, t, i))
			if !exported(decodetypeStructFieldName(ldr, arch, t, i)) {
				continue
			}
			if f, ok := s.fields[[2]int32{k, int32(i)}]; ok {
				s.edge(f, s.R)
			}
		}
	}
	s.addLabel(s.R, s.label(flabel{kind: lType, sym: t}))
	for _, m := range s.methodsOf(t) {
		if exported(s.nameStr[m.name]) {
			s.reflType(m.mtyp)
		}
	}
	if abi.TFlag(p[abi.TFlagOff(arch.PtrSize)])&abi.TFlagNamed != 0 {
		relocs := ldr.Relocs(t)
		if r := decodeReloc(ldr, t, &relocs, int32(4*arch.PtrSize+12)); r.Reloc != nil {
			s.reflType(r.Sym())
		}
	}
}

// nameData decodes the data of an abi.Name.
func nameData(data []byte) string {
	if len(data) < 2 {
		return ""
	}
	n, k := binary.Uvarint(data[1:])
	if k <= 0 || 1+k+int(n) > len(data) {
		return ""
	}
	return string(data[1+k : 1+k+int(n)])
}

func exported(name string) bool {
	r, _ := utf8.DecodeRuneInString(name)
	return unicode.IsUpper(r)
}

// Types and dictionaries.

// methodsOf returns the methods of the type t.
func (s *flowSolver) methodsOf(t loader.Sym) []fmethod {
	if m, ok := s.methods[t]; ok {
		return m
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	var ms []fmethod
	p := ldr.Data(t)
	if len(p) > 0 && ldr.IsGoType(t) && decodetypeHasUncommon(arch, p) {
		relocs := ldr.Relocs(t)
		at := make(map[int32]loader.Sym, relocs.Count())
		for i := 0; i < relocs.Count(); i++ {
			r := relocs.At(i)
			at[r.Off()] = r.Sym()
		}
		off := abi.RTypeSize(decodetypeKind(arch, p), arch.PtrSize)
		mcount := int(decodeInuxi(arch, p[off+4:], 2))
		moff := int(decodeInuxi(arch, p[off+4+2+2:], 4))
		off += moff
		for i := 0; i < mcount; i++ {
			o := int32(off + 16*i)
			name := ""
			if r := at[o]; r != 0 {
				name = nameData(ldr.Data(r))
			}
			ms = append(ms, fmethod{name: s.intern(name), mtyp: at[o+4], ifn: at[o+8], tfn: at[o+12]})
		}
	}
	s.methods[t] = ms
	return ms
}

// imethods returns the methods of interface type t.
func (s *flowSolver) imethods(t loader.Sym) []fmethod {
	if m, ok := s.imeths[t]; ok {
		return m
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	var ms []fmethod
	p := ldr.Data(t)
	if n := int(decodetypeIfaceMethodCount(arch, p)); n > 0 {
		relocs := ldr.Relocs(t)
		marr := decodeReloc(ldr, t, &relocs, int32(commonsize(arch)+arch.PtrSize))
		for k := 0; k < n; k++ {
			off := int(marr.Add()) + k*8
			ms = append(ms, fmethod{name: s.intern(decodetypeName(ldr, t, &relocs, off)), mtyp: decodeRelocSym(ldr, t, &relocs, int32(off+4))})
		}
	}
	s.imeths[t] = ms
	return ms
}

// implements reports whether the type of label l has the methods of
// interface type iface.
func (s *flowSolver) implements(l int32, iface loader.Sym) bool {
	b := s.impl[iface]
	if b == nil {
		b = new(implBits)
		s.impl[iface] = b
	}
	w, bit := int(l/64), uint64(1)<<(l%64)
	if w < len(b.known) && b.known[w]&bit != 0 {
		return b.yes[w]&bit != 0
	}
	for w >= len(b.known) {
		b.known = append(b.known, 0)
		b.yes = append(b.yes, 0)
	}
	ok := s.hasMethods(s.labels[l].sym, iface)
	b.known[w] |= bit
	if ok {
		b.yes[w] |= bit
	}
	return ok
}

// hasMethods reports whether type t has the methods of interface type
// iface.
func (s *flowSolver) hasMethods(t, iface loader.Sym) bool {
	ms := s.methodsOf(t)
	for _, im := range s.imethods(iface) {
		if !slices.ContainsFunc(ms, func(m fmethod) bool {
			return m.name == im.name && (m.mtyp == 0 || im.mtyp == 0 || m.mtyp == im.mtyp)
		}) {
			return false
		}
	}
	return true
}

// implBits caches which type labels implement an interface.
type implBits struct{ known, yes []uint64 }

// dataOf returns a node for the data words of the interface n, the
// receivers of its methods: its labels but its dynamic types.
func (s *flowSolver) dataOf(n int32) int32 {
	r := s.find(n)
	if d, ok := s.data[r]; ok {
		return d
	}
	d := s.newNode()
	s.data[r] = d
	if r == s.find(s.R) {
		s.addLabel(d, s.rl)
	} else {
		s.addCons(r, fcons{kind: cAssert, a: d})
	}
	return d
}

// asserts reports whether label l passes the assertion to type t: a
// concrete type holds no dynamic types, an interface those with its
// methods. Type 0 is the data words of an interface.
func (s *flowSolver) asserts(t loader.Sym, l int32) bool {
	lab := s.labels[l]
	if lab.kind != lType && lab.kind != lBox {
		return true
	}
	if t == 0 {
		return lab.kind == lBox
	}
	p := s.ldr.Data(t)
	if len(p) == 0 {
		return true
	}
	switch decodetypeKind(s.ctxt.Arch, p) {
	case abi.Interface:
		return lab.kind == lBox || s.implements(l, t)
	case abi.Pointer:
		return lab.kind == lBox
	}
	return false
}

// implementers returns the interface entry points of the methods named
// name of every reachable type that is converted to an interface.
func (s *flowSolver) implementers(name int32) []loader.Sym {
	s.scanIface()
	return s.implByNm[name]
}

// ifaceTypes returns the reachable types that are converted to
// interfaces: the types an interface can hold.
func (s *flowSolver) ifaceTypes() []loader.Sym {
	s.scanIface()
	return s.ifaceTs
}

func (s *flowSolver) scanIface() {
	if s.implByNm != nil {
		return
	}
	s.implByNm = map[int32][]loader.Sym{}
	s.ifaceTs = s.ifaceTs[:0]
	ldr := s.ldr
	for t := loader.Sym(1); t < loader.Sym(ldr.NSym()); t++ {
		if !ldr.AttrReachable(t) || !ldr.AttrUsedInIface(t) || !ldr.IsGoType(t) {
			continue
		}
		s.ifaceTs = append(s.ifaceTs, t)
		for _, m := range s.methodsOf(t) {
			if m.ifn != 0 && ldr.AttrReachable(m.ifn) {
				s.implByNm[m.name] = append(s.implByNm[m.name], m.ifn)
			}
		}
	}
}

// topName is a call of the method name of any value, with nargs args and
// nres results, or of any arity if nargs is -1.
type topName struct {
	name        int32
	nargs, nres int
}

// bindTop binds the call c to the methods it can call.
func (s *flowSolver) bindTop(c topName) {
	s.topNames[c] = true
	for _, fn := range s.implementers(c.name) {
		// A method of another signature is not a target.
		if f := s.fn(fn); c.nargs >= 0 && f != nil && (f.sum.NParam-f.sum.NResult != 1+c.nargs || f.sum.NResult != c.nres) {
			continue
		}
		s.bindR(fn, -1)
	}
}

// dictSlot returns the label of what slot i of dictionary d holds.
func (s *flowSolver) dictSlot(d loader.Sym, i int32) int32 {
	ldr := s.ldr
	m := s.dictRel[d]
	if m == nil {
		m = map[int32]loader.Sym{}
		relocs := ldr.Relocs(d)
		for j := 0; j < relocs.Count(); j++ {
			// The R_USEIFACE marks are at offset 0 too.
			if r := relocs.At(j); int(r.Siz()) == s.ctxt.Arch.PtrSize {
				m[r.Off()] = r.Sym()
			}
		}
		s.dictRel[d] = m
	}
	t := m[i*int32(s.ctxt.Arch.PtrSize)]
	switch {
	case t == 0:
		return -1
	case ldr.IsItab(t):
		return s.label(flabel{kind: lType, sym: decodeItabType(ldr, s.ctxt.Arch, t)})
	case ldr.IsDict(t):
		return s.label(flabel{kind: lDict, sym: t})
	case ldr.IsGoType(t):
		return s.label(flabel{kind: lType, sym: t})
	case ldr.SymType(t).IsText():
		return s.label(flabel{kind: lFunc, sym: t})
	}
	return -1
}

// Functions.

// fn returns the function fn, loading its summary on first use, or nil
// if fn is not reachable or has no summary.
func (s *flowSolver) fn(fn loader.Sym) *flowFunc {
	if f, ok := s.funcs[fn]; ok {
		return f
	}
	ldr := s.ldr
	if fn == 0 || !ldr.SymType(fn).IsText() || !ldr.AttrReachable(fn) && !isInitFunc(ldr.SymName(fn)) {
		return nil
	}
	f := s.load(fn)
	s.funcs[fn] = f
	return f
}

func (s *flowSolver) load(fn loader.Sym) *flowFunc {
	ldr := s.ldr
	fs := ldr.FlowSym(fn)
	if fs == 0 {
		return nil
	}
	data := ldr.Data(fs)
	sum, err := flowsum.Decode(data)
	if err != nil {
		Errorf("flow %s: %v", ldr.SymName(fn), err)
		return nil
	}
	f := &flowFunc{sym: fn, sum: sum, syms: make([]loader.Sym, sum.NSyms), byref: make([]bool, sum.NParam)}
	off := int32(len(data) - sum.NSyms)
	relocs := ldr.Relocs(fs)
	for i := 0; i < relocs.Count(); i++ {
		r := relocs.At(i)
		if j := r.Off() - off; j >= 0 && int(j) < len(f.syms) {
			f.syms[j] = r.Sym()
		}
	}
	for _, b := range sum.Byref {
		f.byref[b] = true
	}
	f.used = make([]bool, sum.NParam)
	mark := func(n int64) {
		if n >= 0 && n < int64(sum.NParam) {
			f.used[n] = true
		}
	}
	for _, op := range sum.Ops {
		i := 0
		for _, k := range flowsum.Formats[op.Code] {
			switch k {
			case 'n':
				mark(op.Args[i])
			case 'o':
				mark(op.Args[i] - 1)
			case 'L':
				n := int(op.Args[i])
				for j := 1; j <= n; j++ {
					mark(op.Args[i+j] - 1)
				}
				i += n
			}
			i++
		}
	}
	f.subst = coalesce(sum)
	f.base = int32(len(s.parent))
	for range sum.NNodes {
		s.newNode()
	}
	s.pending = append(s.pending, f)
	return f
}

// coalesce returns the node standing for each node of sum: a temp whose
// only definition is a copy holds just what it copies, so it is the
// copied node.
func coalesce(sum *flowsum.Summary) []int32 {
	defs := make([]int32, sum.NNodes)
	from := make([]int32, sum.NNodes)
	for i := range from {
		from[i] = -1
	}
	def := func(n int64) {
		if n >= 0 && n < int64(sum.NNodes) {
			defs[n]++
		}
	}
	for _, op := range sum.Ops {
		a := op.Args
		switch op.Code {
		case flowsum.OpCopy:
			def(a[0])
			if a[0] < int64(sum.NNodes) && a[1] < int64(sum.NNodes) {
				from[a[0]] = int32(a[1])
			}
		case flowsum.OpAlias, flowsum.OpArraySlice:
			def(a[0])
			def(a[1])
		case flowsum.OpCall, flowsum.OpCallIface, flowsum.OpCallFunc:
			_, results := op.Lists()
			for _, r := range results {
				def(int64(r))
			}
		case flowsum.OpUnsafe:
			def(a[0] - 1)
		case flowsum.OpStoreField, flowsum.OpStoreGlobal, flowsum.OpStoreElem, flowsum.OpCopyElems,
			flowsum.OpPanic, flowsum.OpEscape, flowsum.OpStructConv, flowsum.OpCapture:
		default:
			def(a[0])
		}
	}
	subst := make([]int32, sum.NNodes)
	for i := range subst {
		subst[i] = int32(i)
		if i >= sum.NParam+sum.NClosure && defs[i] == 1 && from[i] >= 0 {
			subst[i] = from[i]
		}
	}
	for i := range subst {
		j := int32(i)
		for k := 0; subst[j] != j; k++ {
			if k > sum.NNodes {
				j = int32(i) // a cycle of copies
				break
			}
			j = subst[j]
		}
		subst[i] = j
	}
	return subst
}

func symPkg(name string) string {
	end := len(name)
	if i := strings.IndexAny(name, "[("); i >= 0 {
		end = i
	}
	slash := strings.LastIndexByte(name[:end], '/')
	dot := strings.IndexByte(name[slash+1:end], '.')
	if dot < 0 {
		return ""
	}
	return name[:slash+1+dot]
}

// noteIndirect records fn, a func or method value made in caller, if it
// adds text to a template: its calls are not static calls the solver
// sees.
func (s *flowSolver) noteIndirect(fn, caller loader.Sym) {
	if fn == 0 || s.indirect != "" {
		return
	}
	name := s.ldr.SymName(fn)
	if !isTmplPkg(symPkg(name)) || isTmplPkg(symPkg(s.ldr.SymName(caller))) {
		return
	}
	switch name[strings.LastIndexByte(name, '.')+1:] {
	case "Parse", "Delims", "ParseFiles", "ParseGlob", "ParseFS", "AddParseTree":
		s.indirect = name + " as a value in " + s.ldr.SymName(caller)
	}
}

// textPreserving functions return their argument with the same template
// actions in it.
var textPreserving = map[string]bool{
	"strings.TrimSpace":                  true,
	"github.com/MakeNowJust/heredoc.Doc": true,
}

func isTmplPkg(p string) bool { return p == "text/template" || p == "html/template" }

func (s *flowSolver) tmplAPIOf(fn loader.Sym) string {
	api, ok := s.tmplAPIs[fn]
	if !ok {
		api = tmplAPI(s.ldr.SymName(fn))
		s.tmplAPIs[fn] = api
	}
	return api
}

// tmplAPI returns the name of a function in its template package, as
// "New" or "(*Template).Parse", or "" for one in another package.
func tmplAPI(name string) string {
	p := symPkg(name)
	if !isTmplPkg(p) {
		return ""
	}
	return name[len(p)+1:]
}

// tmplRuns reports whether the template API function api adds text to
// its receiver's set or runs it.
func tmplRuns(api string) bool {
	switch api {
	case "(*Template).Parse", "(*Template).Delims", "(*Template).ParseFiles", "(*Template).ParseGlob",
		"(*Template).ParseFS", "(*Template).AddParseTree", "(*Template).Execute", "(*Template).ExecuteTemplate":
		return true
	}
	return false
}

// tmplResult models the template that the call c of callee returns. The
// funcs that make a set give a new set label, and the funcs and methods
// that return a template of the set of their first arg pass its labels
// on, instead of what the template packages return, which mixes the sets.
func (s *flowSolver) tmplResult(c int32, callee loader.Sym) {
	call := &s.calls[c]
	if len(call.results) == 0 || call.results[0] < 0 {
		return
	}
	r := call.results[0]
	switch tmplAPI(s.ldr.SymName(callee)) {
	case "New", "ParseFiles", "ParseGlob", "ParseFS":
		s.addLabel(r, s.label(flabel{kind: lTmpl, node: c}))
	case "Must", "(*Template).New", "(*Template).Lookup", "(*Template).Option", "(*Template).Funcs",
		"(*Template).Delims", "(*Template).Parse", "(*Template).Clone", "(*Template).AddParseTree",
		"(*Template).ParseFiles", "(*Template).ParseGlob", "(*Template).ParseFS":
		if len(call.args) == 0 || call.args[0] < 0 {
			s.addLabel(r, s.top)
		} else {
			s.edge(call.args[0], r)
		}
	default:
		return
	}
	call.results = append([]int32{-1}, call.results[1:]...)
}

// ops adds the constraints of f's ops.
func (s *flowSolver) ops(f *flowFunc) {
	ldr := s.ldr
	sum := f.sum
	node := func(a int64) int32 { return f.base + f.subst[a] }
	sym := func(a int64) loader.Sym {
		if a < 0 || int(a) >= len(f.syms) {
			return 0
		}
		return f.syms[a]
	}
	typ := func(a int64) int32 {
		if a <= 0 || int(a) > len(sum.Strs) {
			return -1
		}
		return s.intern(sum.Strs[a-1])
	}
	list := func(l []int32) []int32 {
		out := make([]int32, len(l))
		for i, n := range l {
			out[i] = -1
			if n >= 0 {
				out[i] = f.base + f.subst[n]
			}
		}
		return out
	}
	pkg := symPkg(ldr.SymName(f.sym))
	inReflect := pkg == "reflect" || pkg == "internal/reflectlite"
	unsafeR := s.all || inReflect
	tmplObj := isTmplPkg(pkg) || pkg == "text/template/parse"
	// The funcs each node gets in this function, to learn a func's type
	// where it is converted to an interface.
	var funcsAt map[int64][]loader.Sym
	for k, op := range sum.Ops {
		a := op.Args
		switch op.Code {
		case flowsum.OpCopy:
			if f.subst[a[0]] == int32(a[0]) {
				s.edge(node(a[1]), node(a[0]))
			}
			if fns := funcsAt[a[1]]; fns != nil {
				funcsAt[a[0]] = append(funcsAt[a[0]], fns...)
			}
		case flowsum.OpAlias:
			s.union(node(a[0]), node(a[1]))
		case flowsum.OpType:
			if t := sym(a[1]); t != 0 {
				s.addLabel(node(a[0]), s.label(flabel{kind: lType, sym: t}))
				for _, fn := range funcsAt[a[0]] {
					if s.funcType == nil {
						s.funcType = map[loader.Sym]loader.Sym{}
					}
					s.funcType[fn] = t
				}
			}
		case flowsum.OpFunc:
			s.noteIndirect(sym(a[1]), f.sym)
			if t := sym(a[1]); t != 0 {
				s.addLabel(node(a[0]), s.label(flabel{kind: lFunc, sym: t}))
				if funcsAt == nil {
					funcsAt = map[int64][]loader.Sym{}
				}
				funcsAt[a[0]] = append(funcsAt[a[0]], t)
			}
		case flowsum.OpObj:
			s.addLabel(node(a[0]), s.obj(sym(a[1]), node(a[0]), tmplObj))
		case flowsum.OpLoadField:
			s.edge(s.field(s.intern(sum.Strs[a[1]]), int32(a[2])), node(a[0]))
		case flowsum.OpStoreField:
			s.edge(node(a[2]), s.field(s.intern(sum.Strs[a[0]]), int32(a[1])))
		case flowsum.OpAliasField:
			s.union(node(a[0]), s.field(s.intern(sum.Strs[a[1]]), int32(a[2])))
		case flowsum.OpLoadGlobal:
			if g := sym(a[1]); g != 0 {
				s.edge(s.global(g), node(a[0]))
			}
		case flowsum.OpStoreGlobal:
			if g := sym(a[0]); g != 0 {
				s.edge(node(a[1]), s.global(g))
			}
		case flowsum.OpLoadElem:
			s.addCons(node(a[1]), fcons{kind: cLoad, a: node(a[0]), b: int32(a[2]), t: typ(a[3])})
		case flowsum.OpStoreElem:
			s.addCons(node(a[0]), fcons{kind: cStore, a: node(a[2]), b: int32(a[1]), t: typ(a[3])})
		case flowsum.OpAliasElem:
			s.addCons(node(a[1]), fcons{kind: cAlias, a: node(a[0]), b: int32(a[2]), t: typ(a[3])})
		case flowsum.OpArraySlice:
			o := s.label(flabel{kind: lObj, node: node(a[0])})
			s.union(s.part(o, flowsum.PartElem), node(a[1]))
			s.addLabel(node(a[0]), o)
		case flowsum.OpCall:
			args, results := op.Lists()
			callee := sym(a[0])
			c := s.site(list(args), list(results), -1, inReflect)
			s.calls[c].static = true
			if p := symPkg(ldr.SymName(callee)); isTmplPkg(p) && !isTmplPkg(pkg) {
				s.tmplCalls = append(s.tmplCalls, tmplCall{callee: callee, caller: f.sym, site: c, args: s.calls[c].args})
				s.tmplResult(c, callee)
			}
			if textPreserving[ldr.SymName(callee)] && len(args) == 1 && len(results) == 1 {
				if args[0] >= 0 && results[0] >= 0 {
					s.edge(node(int64(args[0])), node(int64(results[0])))
				}
				continue
			}
			if callee != 0 {
				s.call(c, callee, -1)
			}
		case flowsum.OpCallIface:
			args, results := op.Lists()
			c := s.site(list(args), list(results), s.methodName(sum.Strs[a[1]]), inReflect)
			s.addCons(node(a[0]), fcons{kind: cCallIface, a: c})
		case flowsum.OpCallFunc:
			args, results := op.Lists()
			c := s.site(list(args), list(results), -1, inReflect)
			s.addCons(node(a[0]), fcons{kind: cCallFunc, a: c})
		case flowsum.OpCapture:
			g := s.fn(sym(a[0]))
			if g == nil || int(a[1]) >= g.sum.NClosure {
				continue
			}
			p := g.base + int32(g.sum.NParam) + int32(a[1])
			if a[3] != 0 {
				s.union(node(a[2]), p)
			} else {
				s.edge(node(a[2]), p)
			}
		case flowsum.OpMethodValue:
			s.noteIndirect(sym(a[2]), f.sym)
			if m := sym(a[2]); m != 0 {
				s.addLabel(node(a[0]), s.label(flabel{kind: lMethod, sym: m, node: node(a[1])}))
				if funcsAt == nil {
					funcsAt = map[int64][]loader.Sym{}
				}
				funcsAt[a[0]] = append(funcsAt[a[0]], m)
			}
		case flowsum.OpIfaceMethodValue:
			s.addLabel(node(a[0]), s.label(flabel{kind: lIMethod, name: s.methodName(sum.Strs[a[2]]), node: node(a[1])}))
		case flowsum.OpDict:
			if d := sym(a[1]); d != 0 {
				s.addLabel(node(a[0]), s.label(flabel{kind: lDict, sym: d}))
			}
		case flowsum.OpDictSlot:
			s.addCons(node(a[1]), fcons{kind: cDictSlot, a: node(a[0]), b: int32(a[2])})
		case flowsum.OpAppend, flowsum.OpAppendSlice:
			dst := node(a[0])
			s.addLabel(dst, s.obj(sym(a[1]), dst, tmplObj))
			s.edge(node(a[2]), dst)
			if op.Code == flowsum.OpAppendSlice {
				s.copyElems(dst, node(a[3]))
				continue
			}
			et := s.partName(sym(a[1]), flowsum.PartElem)
			for _, v := range a[4:] {
				if v != 0 {
					s.addCons(dst, fcons{kind: cStore, a: node(v - 1), b: flowsum.PartElem, t: et})
				}
			}
		case flowsum.OpCopyElems:
			s.copyElems(node(a[0]), node(a[1]))
		case flowsum.OpPanic:
			s.edge(node(a[0]), s.panics)
		case flowsum.OpRecover:
			s.edge(s.panics, node(a[0]))
		case flowsum.OpUnknown:
			// What reflect makes by means the compiler cannot follow is a
			// value reflection holds, as with its unsafe pointers.
			if inReflect {
				s.joinR(node(a[0]))
				continue
			}
			s.unknownOps[pkg]++
			s.addLabel(node(a[0]), s.topAt(f.sym, int32(k)))
		case flowsum.OpStrUnknown:
			s.strSeeds = append(s.strSeeds, [2]int32{node(a[0]), s.topStr})
		case flowsum.OpEscape:
			s.edge(node(a[0]), s.R)
		case flowsum.OpString:
			if t := sym(a[1]); t != 0 {
				s.strSeeds = append(s.strSeeds, [2]int32{node(a[0]), s.str(ldr.DataString(t))})
			}
		case flowsum.OpUnsafe:
			if a[0] != 0 {
				// Strings made from raw memory, as by unsafe.String in
				// strings.Builder or from argv, can be any string.
				s.strSeeds = append(s.strSeeds, [2]int32{node(a[0] - 1), s.topStr})
			}
			if !unsafeR && a[2] == 0 {
				continue
			}
			if a[0] != 0 {
				s.joinR(node(a[0] - 1))
			}
			if a[1] != 0 {
				s.unsafeKey(s.intern(sum.Strs[a[1]-1]))
			}
		case flowsum.OpStructConv:
			s.structConv(s.intern(sum.Strs[a[0]]), s.intern(sum.Strs[a[1]]))
		case flowsum.OpBox:
			s.addLabel(node(a[0]), s.label(flabel{kind: lBox, node: node(a[1])}))
		case flowsum.OpAssert:
			if t := sym(a[2]); t != 0 {
				s.addCons(node(a[1]), fcons{kind: cAssert, a: node(a[0]), b: int32(t)})
			} else {
				s.edge(node(a[1]), node(a[0]))
			}
		case flowsum.OpConcat:
			parts, _ := op.Lists()
			s.concats = append(s.concats, fconcat{dst: node(a[0]), parts: list(parts)})
		}
	}
}

// methodName interns the bare name of a method as the summaries write
// it: unexported names carry their package.
func (s *flowSolver) methodName(name string) int32 {
	if i := strings.LastIndexByte(name, '.'); i >= 0 {
		name = name[i+1:]
	}
	return s.intern(name)
}

func (s *flowSolver) str(v string) int32 {
	return s.label(flabel{kind: lStr, name: s.intern(v)})
}

type fconcat struct {
	dst   int32
	parts []int32
}

// obj returns the label of the containers of type t made at site. The
// containers of a type are one label, apart from the one reflection makes
// and the one the template packages make (tmpl), which hold FuncMaps and
// reach no reflection: a label per site makes the sets too big to solve,
// and a callee merges the containers of its callers anyway. With
// siteObjs, the containers that hold interfaces or funcs have a label per
// site: they are where templates find values, and one label of []any
// makes every variadic call's args those of all.
func (s *flowSolver) obj(t loader.Sym, site int32, tmpl bool) int32 {
	switch {
	case t == 0:
		return s.label(flabel{kind: lObj, node: site})
	case tmpl:
		return s.label(flabel{kind: lObj, sym: t, node: -3})
	case s.siteObjs && s.tmplLoc(t):
		return s.label(flabel{kind: lObj, sym: t, node: site})
	}
	return s.label(flabel{kind: lObj, sym: t, node: -2})
}

// partFits reports whether the container o has part p and it can be of
// the type named t.
func (s *flowSolver) partFits(o, p, t int32) bool {
	n := s.partName(s.labels[o].sym, p)
	return n != noPart && (t < 0 || n < 0 || n == t)
}

const noPart = -2

// partName returns the name of the type of part p of the container type
// t, from t's name: -1 if unknown, noPart if t has no such part.
func (s *flowSolver) partName(t loader.Sym, p int32) int32 {
	if t == 0 {
		return -1
	}
	key := [2]int32{int32(t), p}
	if n, ok := s.partNames[key]; ok {
		return n
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	name, _ := strings.CutPrefix(ldr.SymName(t), "type:")
	part := ""
	n := int32(-1)
	partSym := func(e loader.Sym) {
		if e != 0 {
			part, _ = strings.CutPrefix(ldr.SymName(e), "type:")
		}
	}
	data := ldr.Data(t)
	if len(data) == 0 || !ldr.IsGoType(t) {
		data = nil
	}
	switch {
	case data != nil:
		switch k := decodetypeKind(arch, data); {
		case k == abi.Map && p == flowsum.PartKey:
			partSym(decodetypeMapKey(ldr, arch, t))
		case k == abi.Map && p == flowsum.PartVal:
			partSym(decodetypeMapValue(ldr, arch, t))
		case k == abi.Map, p != flowsum.PartElem:
			n = noPart
		case k == abi.Slice || k == abi.Array || k == abi.Chan:
			partSym(decodetypePtrElem(ldr, arch, t))
		}
	case strings.HasPrefix(name, "map[") && p == flowsum.PartElem:
		n = noPart
	case strings.HasPrefix(name, "map[") && !strings.ContainsRune(name, '"'):
		depth := 0
		for i := 3; i < len(name); i++ {
			switch name[i] {
			case '[':
				depth++
			case ']':
				depth--
			}
			if depth == 0 {
				switch p {
				case flowsum.PartKey:
					part = name[4:i]
				case flowsum.PartVal:
					part = name[i+1:]
				}
				break
			}
		}
	case p != flowsum.PartElem:
		if strings.HasPrefix(name, "[") || strings.Contains(name, "chan") {
			n = noPart
		}
	case strings.HasPrefix(name, "[]"):
		part = name[2:]
	case strings.HasPrefix(name, "chan<- "):
		part = name[len("chan<- "):]
	case strings.HasPrefix(name, "<-chan "):
		part = name[len("<-chan "):]
	case strings.HasPrefix(name, "chan "):
		part = name[len("chan "):]
	case strings.HasPrefix(name, "["):
		if i := strings.IndexByte(name, ']'); i > 1 && strings.Trim(name[1:i], "0123456789") == "" {
			part = name[i+1:]
		}
	}
	if part != "" {
		n = s.intern(part)
	}
	s.partNames[key] = n
	return n
}

func (s *flowSolver) site(args, results []int32, name int32, refl bool) int32 {
	c := int32(len(s.calls))
	s.calls = append(s.calls, fcall{args: args, results: results, name: name, refl: refl})
	return c
}

func (s *flowSolver) copyElems(dst, src int32) {
	s.addCons(dst, fcons{kind: cCopyFrom, a: src})
	s.addCons(src, fcons{kind: cCopyTo, a: dst})
}

// call binds call site c to fn now if fn is reachable, else when it
// becomes reachable.
func (s *flowSolver) call(c int32, fn loader.Sym, recv int32) {
	if !s.calls[c].refl && s.reflFn(fn) {
		s.reflCall(c, fn, recv)
		return
	}
	if !s.ldr.AttrReachable(fn) {
		s.wait(flowLater{c: c, fn: fn, recv: recv})
		return
	}
	s.bind(c, fn, recv, 0)
}

func (s *flowSolver) wait(w flowLater) {
	if !s.waiting[w] {
		s.waiting[w] = true
		s.later = append(s.later, w)
	}
}

// update loads the summaries of the functions that became reachable
// since the last update, binds the calls that were waiting for them, and
// solves.
func (s *flowSolver) update() {
	ldr := s.ldr
	for fn := loader.Sym(1); fn < loader.Sym(ldr.NSym()); fn++ {
		if _, ok := s.funcs[fn]; !ok && ldr.AttrReachable(fn) && ldr.SymType(fn).IsText() {
			s.fn(fn)
		}
	}
	// What is reachable grew: a call of a method of any value can call
	// the methods of the types that are new.
	if s.implByNm != nil {
		s.implByNm = nil
		for c := range s.topNames {
			s.bindTop(c)
		}
	}
	later := s.later
	s.later = nil
	for _, w := range later {
		if !ldr.AttrReachable(w.fn) {
			s.later = append(s.later, w)
			continue
		}
		delete(s.waiting, w)
		switch {
		case w.c < 0:
			s.bindR(w.fn, w.recv)
		default:
			s.bind(w.c, w.fn, w.recv, 0)
		}
	}
	s.solve()
}

// bind binds call site c to the function fn. recv, if not -1, is passed
// as the receiver and the args follow it; off is the param the args start
// at otherwise.
func (s *flowSolver) bind(c int32, fn loader.Sym, recv int32, off int) {
	key := [3]int32{c, int32(fn), recv}
	if _, ok := s.bound[key]; ok {
		return
	}
	s.bound[key] = struct{}{}
	call := &s.calls[c]
	if api := s.tmplAPIOf(fn); !call.static && (tmplRuns(api) || api == "(*Template).Funcs") {
		args := call.args
		if recv >= 0 {
			args = append([]int32{recv}, args...)
		}
		s.tmplCalls = append(s.tmplCalls, tmplCall{callee: fn, site: -1, args: args})
	}
	f := s.fn(fn)
	if f == nil {
		s.stats.nosum++
		if len(s.nosums) < 15 {
			s.nosums = append(s.nosums, s.ldr.SymName(fn))
		}
		s.unknownCall(c, s.topAt(fn, -1))
		return
	}
	if recv >= 0 {
		off = 1
	}
	nin := f.sum.NParam - f.sum.NResult
	if off+len(call.args) != nin || len(call.results) != f.sum.NResult {
		// A dynamic call reaches the funcs its func value can hold, or the
		// methods of its receiver's types by name; one with another
		// signature is not a target.
		if !call.static {
			return
		}
		s.stats.mismatch++
		if len(s.mismatches) < 15 {
			s.mismatches = append(s.mismatches, fmt.Sprintf("%s(%d+%d args, %d results; has %d params, %d results)", s.ldr.SymName(fn), off, len(call.args), len(call.results), nin, f.sum.NResult))
		}
		s.unknownCall(c, s.topAt(fn, -1))
		return
	}
	if recv >= 0 && f.used[0] {
		s.edge(recv, f.base)
	}
	for i, a := range call.args {
		if a < 0 || !f.used[off+i] {
			continue
		}
		p := f.base + int32(off+i)
		if f.byref[off+i] {
			s.union(a, p)
		} else {
			s.edge(a, p)
		}
	}
	for j, r := range call.results {
		if r < 0 || !f.used[nin+j] {
			continue
		}
		p := f.base + int32(nin+j)
		if f.byref[nin+j] {
			s.union(r, p)
		} else {
			s.edge(p, r)
		}
	}
}

// unknownCall models a call of an unknown function at c: its args reach
// R, its results are anything, the label top.
func (s *flowSolver) unknownCall(c, top int32) {
	if s.topCalls[c] {
		return
	}
	s.topCalls[c] = true
	call := s.calls[c]
	for _, a := range call.args {
		if a >= 0 {
			s.edge(a, s.R)
			s.edge(a, s.W)
		}
	}
	for _, r := range call.results {
		if r >= 0 {
			s.addLabel(r, top)
		}
	}
	if call.name >= 0 {
		refl := s.tmplRefl
		s.bindTop(topName{call.name, len(call.args), len(call.results)})
		if refl == "" && s.tmplRefl != "" {
			at := "a call"
			if nodes := append(slices.Clone(call.args), call.results...); len(nodes) > 0 {
				at = s.namer()(nodes[0])
			}
			s.tmplRefl += fmt.Sprintf(" (a call of the method %s of any value, at %s)", s.nameStr[call.name], at)
		}
	}
}

// apply applies constraint ci of node n to its label l.
func (s *flowSolver) apply(n, ci, l int32) {
	if s.steps++; s.steps&0xffff == 0 {
		s.tick()
	}
	if s.stop {
		return
	}
	c := s.cons[ci]
	if l == s.rl {
		// The parts of the containers in R and what passes an assertion
		// from R are in R: what they hold is R's.
		switch c.kind {
		case cLoad, cAssert:
			s.addLabel(c.a, s.rl)
			return
		case cStore:
			s.edge(c.a, s.Rs)
			return
		case cAlias:
			s.joinR(c.a)
			s.edge(c.a, s.Rs)
			return
		}
		if !s.onR[ci] {
			s.onR[ci] = true
			r := s.find(s.R)
			s.adj[r] = append(s.adj[r], ^ci)
			for _, l := range s.processed(r) {
				s.apply(r, ci, l)
			}
		}
		return
	}
	lab := s.labels[l]
	switch c.kind {
	case cLoad:
		switch lab.kind {
		case lObj:
			if s.partFits(l, c.b, c.t) {
				s.edge(s.part(l, int(c.b)), c.a)
			}
		case lTop:
			s.addLabel(c.a, l)
		}
	case cStore:
		switch lab.kind {
		case lObj:
			if s.partFits(l, c.b, c.t) {
				s.edge(c.a, s.part(l, int(c.b)))
			}
		case lTop:
			s.edge(c.a, s.R)
		}
	case cAlias:
		switch lab.kind {
		case lObj:
			if s.partFits(l, c.b, c.t) {
				s.union(c.a, s.part(l, int(c.b)))
			}
		case lTop:
			s.addLabel(c.a, l)
			s.edge(c.a, s.R)
		}
	case cCopyFrom, cCopyTo:
		switch lab.kind {
		case lObj:
			// The other side's R objects are paired by its own
			// constraint, registered on R.
			other := s.labelsOf(s.find(c.a))
			for i := 0; i < len(other); i++ {
				o := other[i]
				switch s.labels[o].kind {
				case lObj:
					if t := s.partName(lab.sym, flowsum.PartElem); t == noPart || !s.partFits(o, flowsum.PartElem, t) {
						continue
					}
					if c.kind == cCopyFrom {
						s.edge(s.part(o, flowsum.PartElem), s.part(l, flowsum.PartElem))
					} else {
						s.edge(s.part(l, flowsum.PartElem), s.part(o, flowsum.PartElem))
					}
				case lTop:
					if c.kind == cCopyFrom {
						s.addLabel(s.part(l, flowsum.PartElem), o)
					} else {
						s.edge(s.part(l, flowsum.PartElem), s.R)
					}
				}
			}
		case lTop:
			for _, o := range s.labelsOf(s.find(c.a)) {
				if s.labels[o].kind != lObj {
					continue
				}
				if c.kind == cCopyFrom {
					s.edge(s.part(o, flowsum.PartElem), s.R)
				} else {
					s.addLabel(s.part(o, flowsum.PartElem), l)
				}
			}
		}
	case cCallIface:
		call := s.calls[c.a]
		switch lab.kind {
		case lType:
			for _, m := range s.methodsOf(lab.sym) {
				if m.name == call.name && m.ifn != 0 {
					s.call(c.a, m.ifn, s.dataOf(n))
				}
			}
		case lTop:
			s.unknownCall(c.a, l)
		}
	case cCallFunc:
		switch lab.kind {
		case lFunc:
			s.call(c.a, lab.sym, -1)
		case lMethod:
			s.call(c.a, lab.sym, lab.node)
		case lIMethod:
			key := [2]int32{c.a, l}
			if _, ok := s.derived[key]; !ok {
				call := s.calls[c.a]
				d := s.site(call.args, call.results, lab.name, call.refl)
				s.derived[key] = d
				s.addCons(lab.node, fcons{kind: cCallIface, a: d})
			}
		case lTop:
			s.unknownCall(c.a, l)
		}
	case cDictSlot:
		switch lab.kind {
		case lDict:
			if d := s.dictSlot(lab.sym, c.b); d >= 0 {
				s.addLabel(c.a, d)
			} else {
				s.addLabel(c.a, s.topAt(lab.sym, -1))
			}
		case lTop:
			s.addLabel(c.a, l)
		}
	case cAssert:
		if s.asserts(loader.Sym(c.b), l) {
			s.addLabel(c.a, l)
		}
	case cRCallIface:
		switch lab.kind {
		case lType:
			for _, m := range s.methodsOf(lab.sym) {
				if m.name == c.a && m.ifn != 0 {
					s.bindR(m.ifn, s.dataOf(n))
				}
			}
		case lTop:
			s.bindTop(topName{c.a, -1, 0})
		}
	}
}

// collapse makes each cycle of edges one node, as its nodes hold the same
// labels, and drops duplicate edges.
func (s *flowSolver) collapse() {
	n := int32(len(s.parent))
	index := make([]int32, n)
	low := make([]int32, n)
	on := make([]bool, n)
	var stack, sccs []int32
	type frame struct {
		v int32
		i int
	}
	var frames []frame
	next := int32(1)
	visit := func(v int32) {
		index[v], low[v] = next, next
		next++
		stack = append(stack, v)
		on[v] = true
		frames = append(frames, frame{v: v})
	}
	for root := int32(0); root < n; root++ {
		if s.parent[root] != root || index[root] != 0 {
			continue
		}
		visit(root)
		for len(frames) > 0 {
			fr := &frames[len(frames)-1]
			v := fr.v
			if fr.i < len(s.adj[v]) {
				a := s.adj[v][fr.i]
				fr.i++
				if a < 0 {
					continue
				}
				w := s.find(a)
				switch {
				case index[w] == 0:
					visit(w)
				case on[w] && index[w] < low[v]:
					low[v] = index[w]
				}
				continue
			}
			frames = frames[:len(frames)-1]
			if len(frames) > 0 {
				if p := frames[len(frames)-1].v; low[v] < low[p] {
					low[p] = low[v]
				}
			}
			if low[v] != index[v] {
				continue
			}
			i := len(stack) - 1
			for stack[i] != v {
				i--
			}
			if len(stack)-i > 1 {
				sccs = append(sccs, stack[i:]...)
				sccs = append(sccs, -1)
			}
			for _, w := range stack[i:] {
				on[w] = false
			}
			stack = stack[:i]
		}
	}
	first := int32(-1)
	for _, w := range sccs {
		switch {
		case w < 0:
			first = -1
		case first < 0:
			first = w
		default:
			s.stats.cycles++
			s.union(first, w)
		}
	}
	stamp := index
	for i := range stamp {
		stamp[i] = -1
	}
	for v := int32(0); v < n; v++ {
		if s.parent[v] != v {
			continue
		}
		out := s.adj[v][:0]
		for _, a := range s.adj[v] {
			if a >= 0 {
				// Merging can add nodes past n.
				if a = s.find(a); a == v || a < n && stamp[a] == v {
					continue
				}
				if a < n {
					stamp[a] = v
				}
			}
			out = append(out, a)
		}
		s.adj[v] = out
	}
}

// topAt returns the label for an unknown value from op k of fn, or from
// calling fn if k is -1. With -flowwhy each is its own label.
func (s *flowSolver) topAt(fn loader.Sym, k int32) int32 {
	if !*flagFlowWhy {
		return s.top
	}
	return s.label(flabel{kind: lTop, sym: fn, node: k})
}

// tick reports progress every 30 seconds and stops the solve at the
// deadline.
func (s *flowSolver) tick() {
	if s.start.IsZero() {
		return
	}
	now := time.Now()
	if now.After(s.report) {
		var ms runtime.MemStats
		runtime.ReadMemStats(&ms)
		fmt.Printf("flowsolve: after %v: %d nodes, %d labels, %d pts, %d constraints, %d bindings, %d to do, heap %d MB\n",
			now.Sub(s.start).Round(time.Second), len(s.parent), len(s.labels), s.npts, len(s.cons), len(s.bound), len(s.work), ms.HeapAlloc>>20)
		s.report = now.Add(30 * time.Second)
	}
	if !s.deadline.IsZero() && now.After(s.deadline) && !s.stop {
		fmt.Printf("flowsolve: stopped after %v with %d nodes to process\n", now.Sub(s.start).Round(time.Second), len(s.work))
		s.stop = true
	}
}

func (s *flowSolver) solve() {
	if s.start.IsZero() {
		s.start = time.Now()
		s.report = s.start.Add(30 * time.Second)
		if lim := *flagFlowSolveLimit; lim > 0 {
			s.deadline = s.start.Add(lim)
		}
	}
	for len(s.work) > 0 || len(s.pending) > 0 {
		if s.stop {
			s.work = nil
			s.pending = nil
			return
		}
		if s.nedges >= s.collapseAt {
			s.collapse()
			s.collapseAt = 2*s.nedges + 1<<14
		}
		if len(s.pending) > 0 {
			f := s.pending[len(s.pending)-1]
			s.pending = s.pending[:len(s.pending)-1]
			s.ops(f)
			if !*flagFlowWhy && *flagFlowTrace == "" {
				f.sum.Ops, f.sum.Strs, f.syms, f.subst = nil, nil, nil, nil
			}
			continue
		}
		n := s.work[len(s.work)-1]
		s.work = s.work[:len(s.work)-1]
		s.queued[n] = false
		if s.find(n) != n {
			continue
		}
		for s.find(n) == n && !s.stop {
			var l int32
			if s.bits[n] != nil {
				p := s.pts[n]
				if len(p) == 0 {
					s.pts[n] = nil
					break
				}
				l = p[len(p)-1]
				s.pts[n] = p[:len(p)-1]
			} else {
				if s.done[n] >= int32(len(s.pts[n])) {
					break
				}
				l = s.pts[n][s.done[n]]
				s.done[n]++
			}
			switch n {
			case s.R:
				s.reflLabel(l)
			case s.find(s.W):
				s.writeLabel(l)
			}
			for j := 0; j < len(s.adj[n]); j++ {
				if a := s.adj[n][j]; a >= 0 {
					s.addLabel(a, l)
				} else {
					s.apply(n, ^a, l)
				}
			}
		}
	}
}

// flowSolve solves the summaries of the reachable functions and reports
// what reaches the template API.
func (ctxt *Link) flowSolve(mode int) {
	defer solverGC()()
	start := time.Now()
	ldr := ctxt.loader
	s := newFlowSolver(ctxt, mode >= 2)
	nfn := 0
	var missing []string
	nmissing := 0
	for fn := loader.Sym(1); fn < loader.Sym(ldr.NSym()); fn++ {
		if !ldr.SymType(fn).IsText() {
			continue
		}
		if !ldr.AttrReachable(fn) && !isInitFunc(ldr.SymName(fn)) {
			continue
		}
		if s.fn(fn) != nil {
			nfn++
		} else if ldr.AttrReachable(fn) && !ldr.IsFromAssembly(fn) && ldr.SymSize(fn) > 0 && ldr.SymVersion(fn) == abiInternalVer && !strings.HasPrefix(ldr.SymName(fn), "type:") {
			nmissing++
			if len(missing) < 20 {
				missing = append(missing, ldr.SymName(fn))
			}
		}
	}
	fmt.Printf("flowsolve: %d reachable Go functions without a summary: %s\n", nmissing, strings.Join(missing, " "))
	s.solve()
	if *memprofile != "" {
		// The solver's memory is gone by the time the link's profile is written.
		if f, err := os.Create(*memprofile + ".flow"); err == nil {
			pprof.WriteHeapProfile(f)
			f.Close()
		}
	}
	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	edges, cons := 0, len(s.cons)
	for _, a := range s.adj {
		edges += len(a)
	}
	edges -= cons
	sumPts := 0
	var byKind [lTmpl + 1]int
	var labelsByKind [lTmpl + 1]int
	for v := range s.pts {
		if s.parent[v] != int32(v) {
			continue
		}
		sumPts += int(s.cnt[v])
		for _, l := range s.labelsOf(int32(v)) {
			byKind[s.labels[l].kind]++
		}
	}
	for _, l := range s.labels {
		labelsByKind[l.kind]++
	}
	fmt.Printf("flowsolve: %d funcs, %d nodes, %d labels, %d edges, %d constraints, %d calls, %d bindings, %d pts, %d unions, %d in cycles, %d no summary, %d mismatched, %d unknown calls, R %d labels, W %d labels (all of R: %v), %v, heap %d MB\n",
		nfn, len(s.parent), len(s.labels), edges, cons, len(s.calls), len(s.bound), sumPts, s.stats.unions, s.stats.cycles, s.stats.nosum, s.stats.mismatch, len(s.topCalls), s.cnt[s.find(s.R)], s.cnt[s.find(s.W)], s.has(s.find(s.W), s.rl), time.Since(start).Round(time.Millisecond), ms.HeapAlloc>>20)
	fmt.Printf("flowsolve: pts by kind (labels): type %d (%d), func %d (%d), obj %d (%d), dict %d (%d), str %d (%d), method %d (%d), imethod %d (%d), box %d (%d), top %d (%d), R %d\n",
		byKind[lType], labelsByKind[lType], byKind[lFunc], labelsByKind[lFunc], byKind[lObj], labelsByKind[lObj], byKind[lDict], labelsByKind[lDict], byKind[lStr], labelsByKind[lStr],
		byKind[lMethod], labelsByKind[lMethod], byKind[lIMethod], labelsByKind[lIMethod], byKind[lBox], labelsByKind[lBox], byKind[lTop], labelsByKind[lTop], byKind[lR])
	s.reportBig()
	if *flagFlowTrace != "" {
		s.trace(*flagFlowTrace)
	}
	rTop := false
	var why []string
	for _, l := range s.labelsOf(s.find(s.R)) {
		lab := s.labels[l]
		if lab.kind != lTop {
			continue
		}
		rTop = true
		if lab.sym == 0 || len(why) >= 40 {
			continue
		}
		w := s.ldr.SymName(lab.sym)
		if f := s.funcs[lab.sym]; f != nil && lab.node >= 0 {
			w += ": " + f.sum.Format(f.sum.Ops[lab.node], func(int64) string { return "sym" })
		} else {
			w = "call " + w
		}
		why = append(why, w)
	}
	fmt.Printf("flowsolve: R has any value %v\n", rTop)
	for _, w := range why {
		fmt.Printf("flowsolve: R unknown from %s\n", w)
	}
	for _, m := range s.mismatches {
		fmt.Printf("flowsolve: mismatched call of %s\n", m)
	}
	fmt.Printf("flowsolve: calls without a summary: %s\n", strings.Join(s.nosums, " "))
	type pkgCount struct {
		pkg string
		n   int
	}
	var pcs []pkgCount
	for p, n := range s.unknownOps {
		pcs = append(pcs, pkgCount{p, n})
	}
	sort.Slice(pcs, func(i, j int) bool { return pcs[i].n > pcs[j].n })
	var top []string
	for i := 0; i < len(pcs) && i < 12; i++ {
		top = append(top, fmt.Sprintf("%s:%d", pcs[i].pkg, pcs[i].n))
	}
	fmt.Printf("flowsolve: unknown values by package: %s\n", strings.Join(top, " "))
	s.reportTemplates()
}

// namer returns a function naming nodes by what they stand for.
func (s *flowSolver) namer() func(int32) string {
	type owner struct {
		base int32
		f    *flowFunc
	}
	var owners []owner
	for _, f := range s.funcs {
		if f != nil {
			owners = append(owners, owner{f.base, f})
		}
	}
	sort.Slice(owners, func(i, j int) bool { return owners[i].base < owners[j].base })
	special := map[int32]string{s.R: "R", s.panics: "panics"}
	for k, n := range s.fields {
		special[n] = fmt.Sprintf("field %s.%d", s.nameStr[k[0]], k[1])
	}
	for g, n := range s.globals {
		special[n] = "global " + s.ldr.SymName(g)
	}
	for l, p := range s.parts {
		if p >= 0 {
			lab := s.labels[l]
			for k := int32(0); k < 3; k++ {
				special[p+k] = fmt.Sprintf("part %d of obj %s@%d", k, s.ldr.SymName(lab.sym), lab.node)
			}
		}
	}
	dataOf := map[int32]int32{}
	for r, d := range s.data {
		dataOf[d] = r
	}
	var name func(int32) string
	name = func(v int32) string {
		if w, ok := special[v]; ok {
			return w
		}
		if r, ok := dataOf[v]; ok {
			return "data of " + name(r)
		}
		i := sort.Search(len(owners), func(i int) bool { return owners[i].base > v }) - 1
		if i >= 0 && v-owners[i].base < int32(owners[i].f.sum.NNodes) {
			return fmt.Sprintf("%s n%d", s.ldr.SymName(owners[i].f.sym), v-owners[i].base)
		}
		return fmt.Sprintf("node %d", v)
	}
	return name
}

// reportBig prints the nodes with the most labels and whose they are.
func (s *flowSolver) reportBig() {
	name := s.namer()
	var roots []int32
	for v := range s.pts {
		if s.parent[v] == int32(v) && s.cnt[v] > 0 {
			roots = append(roots, int32(v))
		}
	}
	sort.Slice(roots, func(i, j int) bool { return s.cnt[roots[i]] > s.cnt[roots[j]] })
	hist := map[int]int{}
	for _, r := range roots {
		b := 1
		for b < int(s.cnt[r]) {
			b *= 4
		}
		hist[b]++
	}
	var hs []string
	for b := 1; b <= 1<<20; b *= 4 {
		if hist[b] > 0 {
			hs = append(hs, fmt.Sprintf("<=%d:%d", b, hist[b]))
		}
	}
	fmt.Printf("flowsolve: roots by labels: %s\n", strings.Join(hs, " "))
	for _, r := range roots[:min(len(roots), 15)] {
		var k [lTmpl + 1]int
		for _, l := range s.labelsOf(r) {
			k[s.labels[l].kind]++
		}
		fmt.Printf("flowsolve: big %d labels (type %d func %d obj %d method %d box %d) adj %d: %s\n", s.cnt[r], k[lType], k[lFunc], k[lObj], k[lMethod], k[lBox], len(s.adj[r]), name(r))
	}
}

// describe returns a description of label l.
func (s *flowSolver) describe(l int32) string {
	lab := s.labels[l]
	name := s.ldr.SymName(lab.sym)
	switch lab.kind {
	case lType:
		return "type " + name
	case lFunc:
		return "func " + name
	case lObj:
		return fmt.Sprintf("obj %s@%d", name, lab.node)
	case lDict:
		return "dict " + name
	case lStr:
		return fmt.Sprintf("str %q", s.nameStr[lab.name])
	case lMethod:
		return "method " + name
	case lIMethod:
		return "imethod " + s.nameStr[lab.name]
	case lBox:
		return fmt.Sprintf("box %d", lab.node)
	case lTop:
		if lab.sym != 0 {
			return fmt.Sprintf("top from %s op %d", name, lab.node)
		}
		return "top"
	case lTopStr:
		return "topstr"
	case lTmpl:
		return fmt.Sprintf("template set %d", lab.node)
	}
	return "R"
}

// trace prints how a label of the node spec, "func:node@label", got
// there: the chains of edges from where it entered, through nodes that
// all hold it. The label is the first whose description contains the
// text after @, or the first type. With "func:node/part@label", it traces
// that part of the first container the node holds; "R@label" traces R.
func (s *flowSolver) trace(spec string) {
	want := ""
	if i := strings.IndexByte(spec, '@'); i >= 0 {
		spec, want = spec[:i], spec[i+1:]
	}
	part := -1
	if i := strings.LastIndexByte(spec, '/'); i > strings.LastIndexByte(spec, ':') {
		part, _ = strconv.Atoi(spec[i+1:])
		spec = spec[:i]
	}
	r := s.find(s.R)
	if spec != "R" {
		i := strings.LastIndexByte(spec, ':')
		k, err := strconv.Atoi(spec[i+1:])
		var f *flowFunc
		if i > 0 && err == nil {
			f = s.funcs[s.ldr.Lookup(spec[:i], abiInternalVer)]
		}
		if f == nil || k < 0 || k >= f.sum.NNodes {
			fmt.Printf("flowtrace: no node %s\n", spec)
			return
		}
		r = s.find(f.base + f.subst[k])
	}
	if part >= 0 {
		for _, o := range s.labelsOf(r) {
			if s.labels[o].kind == lObj {
				r = s.find(s.part(o, part))
				break
			}
		}
	}
	l := int32(-1)
	for _, x := range s.labelsOf(r) {
		if want == "" && s.labels[x].kind == lType || want != "" && strings.Contains(s.describe(x), want) {
			l = x
			break
		}
	}
	if l < 0 {
		fmt.Printf("flowtrace: %s holds no such label\n", spec)
		return
	}
	name := s.namer()
	fmt.Printf("flowtrace: %s holds %s, %d labels\n", spec, s.describe(l), s.cnt[r])
	for _, x := range s.labelsOf(r) {
		if s.labels[x].kind == lTop {
			fmt.Printf("flowtrace: holds %s\n", s.describe(x))
		}
	}
	start, rev := s.reverse(true)
	next := map[int32]int32{r: -1}
	queue := []int32{r}
	nsrc := 0
	for len(queue) > 0 && nsrc < 5 {
		v := queue[0]
		queue = queue[1:]
		pred := false
		for _, u := range rev[start[v]:start[v+1]] {
			if !s.has(u, l) {
				continue
			}
			pred = true
			if _, ok := next[u]; !ok {
				next[u] = v
				queue = append(queue, u)
			}
		}
		if pred {
			continue
		}
		nsrc++
		fmt.Printf("flowtrace: from %s\n", name(v))
		for v = next[v]; v >= 0; v = next[v] {
			fmt.Printf("flowtrace:   -> %s (%d labels)\n", name(v), s.cnt[v])
		}
	}
}

func isInitFunc(name string) bool {
	i := strings.LastIndex(name, ".init")
	if i < 0 {
		return false
	}
	rest := name[i+len(".init"):]
	if rest == "" {
		return true
	}
	if rest[0] != '.' || len(rest) == 1 {
		return false
	}
	for _, c := range rest[1:] {
		if c < '0' || c > '9' {
			return false
		}
	}
	return true
}

// anyValue reports whether the root r can hold any value.
func (s *flowSolver) anyValue(r int32) bool {
	if s.has(r, s.rl) || s.has(r, s.top) {
		return true
	}
	if *flagFlowWhy {
		for _, l := range s.labelsOf(r) {
			if s.labels[l].kind == lTop {
				return true
			}
		}
	}
	return false
}

// reverse returns the edges of the roots reversed: the sources of root v
// are rev[start[v]:start[v+1]]. With strs, the edges strings take too:
// from the parts of a concatenation to its result, and through type
// assertions.
func (s *flowSolver) reverse(strs bool) (start, rev []int32) {
	n := int32(len(s.parent))
	start = make([]int32, n+1)
	for v := int32(0); v < n; v++ {
		if s.parent[v] == v {
			for _, a := range s.adj[v] {
				if t := s.strTarget(a, strs); t >= 0 {
					start[t+1]++
				}
			}
		}
	}
	if strs {
		for _, c := range s.concats {
			start[s.find(c.dst)+1] += int32(len(c.parts))
		}
	}
	for v := int32(0); v < n; v++ {
		start[v+1] += start[v]
	}
	rev = make([]int32, start[n])
	fill := append([]int32(nil), start[:n]...)
	for v := int32(0); v < n; v++ {
		if s.parent[v] == v {
			for _, a := range s.adj[v] {
				if t := s.strTarget(a, strs); t >= 0 {
					rev[fill[t]] = v
					fill[t]++
				}
			}
		}
	}
	if strs {
		for _, c := range s.concats {
			d := s.find(c.dst)
			for _, p := range c.parts {
				if p >= 0 {
					p = s.find(p)
				} else {
					p = d
				}
				rev[fill[d]] = p
				fill[d]++
			}
		}
	}
	return start, rev
}

// strTarget returns the root adjacency entry a flows into, or -1: an
// edge's target, or with strs an assertion's result.
func (s *flowSolver) strTarget(a int32, strs bool) int32 {
	switch {
	case a >= 0:
		return s.find(a)
	case strs && s.cons[^a].kind == cAssert:
		return s.find(s.cons[^a].a)
	}
	return -1
}

// A strFlow holds the strings of the nodes that reach a set of nodes.
// Strings matter only as template texts, so they flow apart from the
// other labels, once those are solved, over the edges that reach the
// texts.
type strFlow struct {
	s    *flowSolver
	in   []bool
	unk  []bool // can hold any string
	pts  map[int32][]int32
	seen map[[2]int32]bool
	work []int32
}

func (s *flowSolver) solveStrings(q []int32) *strFlow {
	n := int32(len(s.parent))
	start, rev := s.reverse(true)
	f := &strFlow{s: s, in: make([]bool, n), pts: map[int32][]int32{}, seen: map[[2]int32]bool{}}
	var stack []int32
	for _, x := range q {
		if r := s.find(x); !f.in[r] {
			f.in[r] = true
			stack = append(stack, r)
		}
	}
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, u := range rev[start[v]:start[v+1]] {
			if !f.in[u] {
				f.in[u] = true
				stack = append(stack, u)
			}
		}
	}
	partOf := map[int32][]int32{}
	for i, c := range s.concats {
		if !f.in[s.find(c.dst)] {
			continue
		}
		for _, p := range c.parts {
			if p >= 0 {
				partOf[s.find(p)] = append(partOf[s.find(p)], int32(i))
			}
		}
	}
	// First the nodes that can hold any string: most strings in a big
	// program can, and need no strings of their own.
	f.unk = make([]bool, n)
	mark := func(r int32) {
		if f.in[r] && !f.unk[r] {
			f.unk[r] = true
			stack = append(stack, r)
		}
	}
	for v := int32(0); v < n; v++ {
		if f.in[v] && s.parent[v] == v && s.anyValue(v) {
			mark(v)
		}
	}
	for _, sd := range s.strSeeds {
		if sd[1] == s.topStr {
			mark(s.find(sd[0]))
		}
	}
	for _, c := range s.concats {
		for _, p := range c.parts {
			if p < 0 {
				mark(s.find(c.dst))
			}
		}
	}
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, a := range s.adj[v] {
			if t := s.strTarget(a, true); t >= 0 {
				mark(t)
			}
		}
		for _, c := range partOf[v] {
			mark(s.find(s.concats[c].dst))
		}
	}
	for _, sd := range s.strSeeds {
		f.add(s.find(sd[0]), sd[1])
	}
	for i, c := range s.concats {
		if f.in[s.find(c.dst)] {
			f.concat(int32(i))
		}
	}
	done := map[int32]int{}
	for len(f.work) > 0 {
		v := f.work[len(f.work)-1]
		f.work = f.work[:len(f.work)-1]
		grew := false
		for done[v] < len(f.pts[v]) {
			l := f.pts[v][done[v]]
			done[v]++
			grew = true
			for _, a := range s.adj[v] {
				if t := s.strTarget(a, true); t >= 0 {
					f.add(t, l)
				}
			}
		}
		if grew {
			for _, c := range partOf[v] {
				f.concat(c)
			}
		}
	}
	return f
}

func (f *strFlow) add(r, l int32) {
	if !f.in[r] || f.unk[r] || f.seen[[2]int32{r, l}] {
		return
	}
	f.seen[[2]int32{r, l}] = true
	f.pts[r] = append(f.pts[r], l)
	f.work = append(f.work, r)
}

// concat recomputes the strings of concatenation c.
func (f *strFlow) concat(c int32) {
	const maxStrings, maxBytes = 256, 1 << 20
	s := f.s
	cc := s.concats[c]
	d := s.find(cc.dst)
	if f.unk[d] {
		return
	}
	out := []string{""}
	for _, p := range cc.parts {
		if p < 0 || s.anyValue(s.find(p)) {
			f.add(d, s.topStr)
			return
		}
		var next []string
		for _, l := range f.pts[s.find(p)] {
			lab := s.labels[l]
			if lab.kind != lStr {
				f.add(d, s.topStr)
				return
			}
			for _, o := range out {
				next = append(next, o+s.nameStr[lab.name])
			}
			if len(next) > maxStrings {
				f.add(d, s.topStr)
				return
			}
		}
		out = next
	}
	n := 0
	for _, o := range out {
		n += len(o)
	}
	if n > maxBytes {
		f.add(d, s.topStr)
		return
	}
	for _, o := range out {
		f.add(d, s.str(o))
	}
}

// strs returns the strings n can hold, and whether it can hold any
// string or value.
func (f *strFlow) strs(n int32) (out []string, unknown bool) {
	s := f.s
	r := s.find(n)
	for _, l := range f.pts[r] {
		if lab := s.labels[l]; lab.kind == lStr {
			out = append(out, s.nameStr[lab.name])
		} else {
			unknown = true
		}
	}
	return out, unknown || f.unk[r]
}

// A tmplReach is what the templates a program runs can reach by
// reflection.
type tmplReach struct {
	texts           []string
	names, withArgs map[string]bool // what the texts look up, and call with arguments
	types           []loader.Sym    // the types a template with unknown texts can see
	dynamic         string          // why that is not known, or ""
}

// templates returns the texts the program adds to the templates it runs
// from outside the template packages, the names those texts can look up,
// and, for the sets whose texts are not all known, the types of the values
// they can see.
//
// Templates are labeled by the set they belong to, and only the texts of
// the sets that something executes count. Templates of an unknown set
// count as run, and running one runs every set.
func (s *flowSolver) templates() (tr tmplReach) {
	ldr := s.ldr
	var q []int32
	for _, tc := range s.tmplCalls {
		switch tmplAPI(ldr.SymName(tc.callee)) {
		case "(*Template).Parse", "(*Template).Delims":
			for i, a := range tc.args {
				if i > 0 && a >= 0 {
					q = append(q, a)
				}
			}
		}
	}
	f := s.solveStrings(q)
	type tmplSet struct {
		texts   []string
		dynamic string
	}
	sets := map[int32]*tmplSet{}
	set := func(l int32) *tmplSet {
		if sets[l] == nil {
			sets[l] = new(tmplSet)
		}
		return sets[l]
	}
	run := map[int32]bool{-1: true}
	runAll := false
	// setsOf returns the set labels of the templates at node a, with -1
	// if some are of an unknown set.
	setsOf := func(a int32) []int32 {
		if a < 0 {
			return []int32{-1}
		}
		var ls []int32
		unknown := false
		for _, l := range s.labelsOf(s.find(a)) {
			switch s.labels[l].kind {
			case lTmpl:
				ls = append(ls, l)
			case lTop, lR:
				unknown = true
			}
		}
		if unknown || len(ls) == 0 {
			ls = append(ls, -1)
		}
		return ls
	}
	var delims [][2][]string
	// The data each Execute gets and the FuncMaps each Funcs adds, with the
	// sets of their receivers.
	type setArg struct {
		recv []int32
		a    int32
	}
	var execs, funcs []setArg
	argOf := func(tc tmplCall, i int) int32 {
		if i < 0 || i >= len(tc.args) {
			return -1
		}
		return tc.args[i]
	}
	for _, tc := range s.tmplCalls {
		name := ldr.SymName(tc.callee)
		where := "a dynamic call of " + name
		if tc.caller != 0 {
			if !ldr.AttrReachable(tc.caller) && !isInitFunc(ldr.SymName(tc.caller)) {
				continue
			}
			where = name + " in " + ldr.SymName(tc.caller)
		}
		api := tmplAPI(name)
		var recv []int32
		if strings.HasPrefix(api, "(*Template).") {
			if len(tc.args) == 0 {
				continue
			}
			recv = setsOf(tc.args[0])
		}
		switch api {
		case "(*Template).Parse":
			if len(tc.args) < 2 || tc.args[1] < 0 {
				for _, l := range recv {
					set(l).dynamic = "untracked text of " + where
				}
				continue
			}
			ss, unk := f.strs(tc.args[1])
			for _, l := range recv {
				st := set(l)
				st.texts = append(st.texts, ss...)
				if unk {
					st.dynamic = "text of " + where
				}
			}
		case "(*Template).Delims":
			if len(tc.args) < 3 || tc.args[1] < 0 || tc.args[2] < 0 {
				continue
			}
			l, u1 := f.strs(tc.args[1])
			r, u2 := f.strs(tc.args[2])
			if u1 || u2 {
				for _, x := range recv {
					set(x).dynamic = "delims of " + where
				}
			}
			delims = append(delims, [2][]string{l, r})
		case "(*Template).ParseFiles", "(*Template).ParseGlob", "(*Template).ParseFS", "(*Template).AddParseTree":
			for _, l := range recv {
				set(l).dynamic = where
			}
		case "ParseFiles", "ParseGlob", "ParseFS":
			if l, ok := s.labelOf[flabel{kind: lTmpl, node: tc.site}]; ok && tc.site >= 0 {
				set(l).dynamic = where
			}
		case "(*Template).Execute", "(*Template).ExecuteTemplate":
			for _, l := range recv {
				run[l] = true
				runAll = runAll || l == -1
			}
			execs = append(execs, setArg{recv, argOf(tc, len(tc.args)-1)})
		case "(*Template).Funcs":
			funcs = append(funcs, setArg{recv, argOf(tc, 1)})
		}
	}
	ls := make([]int32, 0, len(sets))
	for l := range sets {
		ls = append(ls, l)
	}
	slices.Sort(ls)
	// of returns the args of the calls on templates that can be of set l.
	of := func(args []setArg, l int32) []int32 {
		var ns []int32
		for _, a := range args {
			if slices.Contains(a.recv, l) || slices.Contains(a.recv, -1) {
				ns = append(ns, a.a)
			}
		}
		return ns
	}
	types := map[loader.Sym]bool{}
	for _, l := range ls {
		st := sets[l]
		if !runAll && !run[l] {
			continue
		}
		tr.texts = append(tr.texts, st.texts...)
		if st.dynamic == "" || tr.dynamic != "" {
			continue
		}
		// A set with texts that are not known can look up any name, but
		// only in the values its executions are given.
		why := "a template of an unknown set"
		if l != -1 {
			var ts []loader.Sym
			ts, why = s.tmplClosure(of(execs, l), of(funcs, l))
			for _, t := range ts {
				types[t] = true
			}
		}
		if why != "" {
			tr.dynamic = st.dynamic + " (" + why + ")"
		}
	}
	if tr.dynamic == "" {
		for t := range types {
			tr.types = append(tr.types, t)
		}
		slices.Sort(tr.types)
	}
	if s.tmplRefl != "" {
		tr.dynamic = "reflection can call " + s.tmplRefl
	}
	if s.indirect != "" {
		tr.dynamic = s.indirect
	}
	texts := tr.texts
	slices.Sort(texts)
	texts = slices.Compact(texts)
	tr.texts = texts
	names, withArgs := map[string]bool{}, map[string]bool{}
	pairs := [][2]string{{"", ""}}
	for _, d := range delims {
		for _, l := range d[0] {
			for _, r := range d[1] {
				pairs = append(pairs, [2]string{l, r})
			}
		}
	}
	for _, t := range texts {
		for _, d := range pairs {
			templateNames(t, d[0], d[1], names, withArgs)
		}
	}
	tr.names, tr.withArgs = names, withArgs
	return tr
}

// tmplClosure returns the types of the values a template can see when
// it is executed with the data at nodes data and has the FuncMaps at nodes
// funcMaps, whatever its texts: the dynamic types of the data, and the
// types the evaluator reaches from them through fields, elements, map
// keys, and the results of methods and funcs. A value of a concrete type
// is of that type. One of an interface type is of the types the flow
// knows at its location: the walk follows values with their nodes, for
// the types whose contents depend on where they are (see tmplLoc).
// It returns why it cannot tell instead, if it cannot.
func (s *flowSolver) tmplClosure(data, funcMaps []int32) (types []loader.Sym, why string) {
	if s.tmplFuncs != "" {
		return nil, "reflection can call " + s.tmplFuncs
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	// A value of type t at node n, which holds the labels of the value or,
	// for a pointer that stands for what it points to, of that; -1 if not
	// known, and s.empty if the value is always the zero value.
	type tloc struct {
		t loader.Sym
		n int32
	}
	seen := map[tloc]bool{}
	done := map[loader.Sym]bool{}
	via := map[tloc]tloc{} // the value each was reached from
	var q []tloc
	var cur tloc // the value being walked
	root := map[tloc]string{}
	var src string // what the values added outside the walk come from
	add := func(t loader.Sym, n int32) {
		if t == 0 {
			return
		}
		switch {
		case !s.tmplLoc(t):
			n = -1
		case n >= 0 && n != s.empty:
			n = s.find(n)
		}
		v := tloc{t, n}
		if !seen[v] {
			seen[v] = true
			via[v] = cur
			if cur.t == 0 {
				root[v] = src
			}
			q = append(q, v)
		}
	}
	// path names v and the values it was reached through.
	path := func(v tloc) string {
		var ns []string
		for ; v.t != 0 && len(ns) < 6; v = via[v] {
			ns = append(ns, strings.TrimPrefix(ldr.SymName(v.t), "type:"))
			if via[v].t == 0 {
				ns = append(ns, root[v])
			}
		}
		return strings.Join(ns, " from ")
	}
	// at returns the labels at n, or false if n is not known or can hold
	// any value.
	at := func(n int32) ([]int32, bool) {
		if n < 0 {
			return nil, false
		}
		if n == s.empty {
			return nil, true
		}
		if s.isR(n) {
			return nil, false
		}
		ls := s.labelsOf(s.find(n))
		for _, l := range ls {
			if k := s.labels[l].kind; k == lTop || k == lR {
				return nil, false
			}
		}
		return ls, true
	}
	// dyn adds the dynamic values of the interface at node n.
	dyn := func(n int32) bool {
		ls, ok := at(n)
		if !ok {
			return false
		}
		var boxes []int32
		for _, l := range ls {
			if lab := s.labels[l]; lab.kind == lBox {
				boxes = append(boxes, lab.node)
			}
		}
		for _, l := range ls {
			lab := s.labels[l]
			if lab.kind != lType {
				continue
			}
			if !s.byref(lab.sym) || len(boxes) == 0 {
				add(lab.sym, n)
				continue
			}
			for _, b := range boxes {
				add(lab.sym, b)
			}
		}
		return true
	}
	// parts adds the values of type e in part p of the containers at n.
	parts := func(n int32, p int, e loader.Sym) {
		ls, ok := at(n)
		if !ok {
			add(e, -1)
			return
		}
		add(e, s.empty)
		for _, l := range ls {
			if s.labels[l].kind == lObj && s.parts[l] >= 0 {
				add(e, s.parts[l]+int32(p))
			}
		}
	}
	// fnType adds what a call of a func of type t gives: its results, and
	// what an iterator yields. With fns, the results are those of the funcs
	// fns; without, they are not known.
	fnType := func(t loader.Sym, fns []loader.Sym) string {
		p := ldr.Data(t)
		relocs := ldr.Relocs(t)
		nout := decodetypeFuncOutCount(arch, p)
		for i := 0; i < nout; i++ {
			o := decodetypeFuncOutType(ldr, arch, t, &relocs, i)
			if fns == nil || !s.tmplLoc(o) {
				add(o, -1)
				continue
			}
			for _, fn := range fns {
				if !ldr.AttrReachable(fn) {
					// Not kept yet: once it is, the flow knows its results
					// and the closure is computed again.
					continue
				}
				f := s.fn(fn)
				if f == nil {
					return "no summary for " + ldr.SymName(fn)
				}
				if int(f.sum.NResult) != nout {
					continue // not of type t
				}
				k := int32(f.sum.NParam-f.sum.NResult) + int32(i)
				if cur.t == 0 {
					src = "a result of " + ldr.SymName(fn)
				}
				if f.used[k] {
					add(o, f.base+k)
				} else {
					add(o, s.empty)
				}
			}
		}
		for i := 0; i < decodetypeFuncInCount(arch, p); i++ {
			y := decodetypeFuncInType(ldr, arch, t, &relocs, i)
			if s.kind(y) == abi.Func {
				yrel := ldr.Relocs(y)
				for j := 0; j < decodetypeFuncInCount(arch, ldr.Data(y)); j++ {
					add(decodetypeFuncInType(ldr, arch, y, &yrel, j), -1)
				}
			}
		}
		return ""
	}
	// funcsAt returns the funcs at n, or nil if they are not known.
	funcsAt := func(n int32) []loader.Sym {
		ls, ok := at(n)
		if !ok {
			return nil
		}
		fns := []loader.Sym{}
		for _, l := range ls {
			switch lab := s.labels[l]; lab.kind {
			case lFunc, lMethod:
				fns = append(fns, lab.sym)
			case lIMethod:
				return nil
			}
		}
		return fns
	}
	for _, d := range data {
		src = "data"
		if !dyn(d) {
			return nil, "data that can be any value"
		}
	}
	for _, m := range funcMaps {
		if m < 0 {
			return nil, "an untracked FuncMap"
		}
		for _, l := range s.labelsOf(s.find(m)) {
			if s.labels[l].kind != lObj {
				return nil, "a FuncMap that can be any value"
			}
			// The values are funcs in interfaces; Funcs panics on any other.
			// The value parts of all maps of the type are one, and inside
			// the template packages they are one with the builtins', which
			// the evaluator calls itself and no other code can name.
			for _, f := range s.labelsOf(s.find(s.part(l, flowsum.PartVal))) {
				switch lab := s.labels[f]; lab.kind {
				case lFunc, lMethod:
					name := ldr.SymName(lab.sym)
					if pkg := symPkg(name); isTmplPkg(pkg) && !exported(name[len(pkg)+1:]) {
						continue
					}
					t, ok := s.funcType[lab.sym]
					if !ok {
						return nil, "a FuncMap func whose type is not known: " + name
					}
					src = "a FuncMap func " + name
					if why := fnType(t, []loader.Sym{lab.sym}); why != "" {
						return nil, why
					}
				case lIMethod, lTop, lR:
					return nil, "a FuncMap func that is not known: " + s.describe(f)
				}
			}
		}
	}
	for len(q) > 0 {
		v := q[len(q)-1]
		q = q[:len(q)-1]
		cur = v
		t, n := v.t, v.n
		p := ldr.Data(t)
		name := strings.TrimPrefix(ldr.SymName(t), "type:")
		if len(p) == 0 {
			return nil, "a type without data: " + name
		}
		if pkg := symPkg(strings.TrimLeft(name, "*")); isTmplPkg(pkg) || pkg == "reflect" {
			return nil, "a value of type " + path(v)
		}
		switch decodetypeKind(arch, p) {
		case abi.Interface:
			if dyn(n) {
				break
			}
			// Where the flow does not know the values, they are of the
			// types that can be in an interface and have t's methods.
			if len(s.imethods(t)) == 0 {
				return nil, "a value of interface type that is not known: " + path(v)
			}
			for _, u := range s.ifaceTypes() {
				if s.kind(u) != abi.Interface && s.hasMethods(u, t) {
					add(u, -1)
				}
			}
		case abi.Pointer:
			if s.byref(t) {
				add(s.elemOf(t), n)
			} else {
				add(s.elemOf(t), -1)
			}
		case abi.Array:
			add(s.elemOf(t), n)
		case abi.Slice, abi.Chan:
			parts(n, flowsum.PartElem, s.elemOf(t))
		case abi.Map:
			parts(n, flowsum.PartKey, s.keyOf(t))
			parts(n, flowsum.PartVal, s.elemOf(t))
		case abi.Func:
			if why := fnType(t, funcsAt(n)); why != "" {
				return nil, why
			}
		}
		// The evaluator calls the methods of a pointer to an addressable
		// value.
		if abi.TFlag(p[abi.TFlagOff(arch.PtrSize)])&abi.TFlagNamed != 0 {
			relocs := ldr.Relocs(t)
			if r := decodeReloc(ldr, t, &relocs, int32(4*arch.PtrSize+12)); r.Reloc != nil {
				add(r.Sym(), n)
			}
		}
		add(ldr.Lookup("type:*"+name, 0), n)
		if done[t] {
			continue
		}
		done[t] = true
		types = append(types, t)
		if decodetypeKind(arch, p) == abi.Struct {
			k := s.keyRoot(s.typeKey(t))
			for i, nf := 0, decodetypeStructFieldCount(ldr, arch, t); i < nf; i++ {
				if !exported(decodetypeStructFieldName(ldr, arch, t, i)) && !decodetypeStructFieldEmbedded(ldr, arch, t, i) {
					continue
				}
				ft := decodetypeStructFieldType(s.ctxt, arch, t, i)
				f, ok := s.fields[[2]int32{k, int32(i)}]
				switch {
				case ok:
				case s.unsafeKeys[k] || s.reflKey(k) || s.wField(k, int32(i)):
					f = -1
				default:
					f = s.empty // never set
				}
				add(ft, f)
			}
		}
		for _, m := range s.methodsOf(t) {
			if !exported(s.nameStr[m.name]) {
				continue
			}
			if m.mtyp == 0 {
				return nil, "a method of " + name + " without a type"
			}
			var fns []loader.Sym
			for _, fn := range []loader.Sym{m.tfn, m.ifn} {
				if fn != 0 {
					fns = append(fns, fn)
				}
			}
			if why := fnType(m.mtyp, fns); why != "" {
				return nil, why
			}
		}
	}
	return types, ""
}

func (s *flowSolver) kind(t loader.Sym) abi.Kind {
	if t == 0 {
		return abi.Invalid
	}
	if k, ok := s.kinds[t]; ok {
		return abi.Kind(k)
	}
	k := abi.Invalid
	if p := s.ldr.Data(t); len(p) > 0 && s.ldr.IsGoType(t) {
		k = decodetypeKind(s.ctxt.Arch, p)
	}
	s.kinds[t] = uint8(k)
	return k
}

func (s *flowSolver) elemOf(t loader.Sym) loader.Sym {
	switch s.kind(t) {
	case abi.Pointer, abi.Slice, abi.Array, abi.Chan:
		return decodetypePtrElem(s.ldr, s.ctxt.Arch, t)
	case abi.Map:
		return decodetypeMapValue(s.ldr, s.ctxt.Arch, t)
	}
	return 0
}

func (s *flowSolver) keyOf(t loader.Sym) loader.Sym {
	if s.kind(t) == abi.Map {
		return decodetypeMapKey(s.ldr, s.ctxt.Arch, t)
	}
	return 0
}

// tracked reports whether values of type t carry labels, as the compiler
// decides it; unknown types do.
func (s *flowSolver) tracked(t loader.Sym) bool {
	if t == 0 {
		return true
	}
	if r, ok := s.ltrack[t]; ok {
		return r
	}
	s.ltrack[t] = false
	r := false
	switch s.kind(t) {
	case abi.Interface, abi.Func, abi.String, abi.Invalid:
		r = true
	case abi.Pointer:
		e := s.elemOf(t)
		r = s.kind(e) != abi.Struct && s.tracked(e)
	case abi.Slice, abi.Array, abi.Chan:
		r = s.tracked(s.elemOf(t))
	case abi.Map:
		r = s.tracked(s.keyOf(t)) || s.tracked(s.elemOf(t))
	}
	s.ltrack[t] = r
	return r
}

// byref reports whether a value of type t stands for what it points to.
func (s *flowSolver) byref(t loader.Sym) bool {
	switch s.kind(t) {
	case abi.Pointer:
		return s.tracked(t)
	case abi.Array:
		return s.byref(s.elemOf(t))
	}
	return false
}

func (s *flowSolver) isR(n int32) bool { return n != s.empty && s.find(n) == s.find(s.R) }

// tmplLoc reports whether what the template evaluator can reach from a
// value of type t depends on where the value is: whether it holds
// interfaces or funcs other than through structs, whose fields are the
// same nodes wherever the structs are.
func (s *flowSolver) tmplLoc(t loader.Sym) bool {
	if r, ok := s.locT[t]; ok {
		return r
	}
	s.locT[t] = false
	r := false
	switch s.kind(t) {
	case abi.Interface, abi.Func:
		r = true
	case abi.Pointer:
		r = s.byref(t) && s.tmplLoc(s.elemOf(t))
	case abi.Slice, abi.Array, abi.Chan:
		r = s.tmplLoc(s.elemOf(t))
	case abi.Map:
		r = s.tmplLoc(s.keyOf(t)) || s.tmplLoc(s.elemOf(t))
	}
	s.locT[t] = r
	return r
}

// callsReflectMethods returns the name of Method, MethodByName or Methods
// of reflect.Type or reflect.Value, or of a type that has them by
// embedding, that reflection, calling the methods named in names, can
// call: the methods those give back can be any method. Method and
// MethodByName take an argument, so only the names in withArgs can call
// them.
func (s *flowSolver) callsReflectMethods(names, withArgs map[string]bool) string {
	can := func(n string) bool {
		if n == "Methods" {
			return names[n]
		}
		return withArgs[n]
	}
	var cands []string
	for _, n := range []string{"Method", "MethodByName", "Methods"} {
		if can(n) {
			cands = append(cands, n)
		}
	}
	if len(cands) == 0 {
		return ""
	}
	for _, l := range s.labelsOf(s.find(s.R)) {
		lab := s.labels[l]
		switch lab.kind {
		case lTop:
			return cands[0]
		case lType:
			for _, m := range s.methodsOf(lab.sym) {
				switch n := s.nameStr[m.name]; n {
				case "Method", "MethodByName", "Methods":
					if !can(n) {
						continue
					}
					if t := s.ldr.SymName(m.mtyp); m.mtyp == 0 || strings.Contains(t, "reflect.Method") || strings.Contains(t, "reflect.Value") {
						return n
					}
				}
			}
		}
	}
	return ""
}

// reflectNames lets reflection call the methods named names of the types
// in R, as the template evaluator does for the names its texts look up.
func (s *flowSolver) reflectNames(names []string) {
	if s.reflNames == nil {
		s.reflNames = map[int32]bool{}
	}
	var add []int32
	for _, n := range names {
		if id := s.intern(n); !s.reflNames[id] {
			s.reflNames[id] = true
			add = append(add, id)
		}
	}
	for _, l := range s.labelsOf(s.find(s.R)) {
		if lab := s.labels[l]; lab.kind == lType {
			s.reflMethods(lab.sym, add)
		}
	}
}

// reflectTypes lets reflection call every exported method of the types
// ts, as the template evaluator does for a set whose texts are not known.
func (s *flowSolver) reflectTypes(ts []loader.Sym) {
	if s.reflAll == nil {
		s.reflAll = map[loader.Sym]bool{}
	}
	for _, t := range ts {
		if s.reflAll[t] {
			continue
		}
		s.reflAll[t] = true
		s.reflType(t)
		for _, m := range s.methodsOf(t) {
			if !exported(s.nameStr[m.name]) {
				continue
			}
			for _, fn := range []loader.Sym{m.ifn, m.tfn} {
				if fn != 0 {
					s.bindR(fn, -1)
				}
			}
		}
	}
}

// reflMethods lets reflection call the methods of t named in names, or in
// s.reflNames if names is nil.
func (s *flowSolver) reflMethods(t loader.Sym, names []int32) {
	for _, m := range s.methodsOf(t) {
		ok := s.reflNames[m.name]
		if names != nil {
			ok = false
			for _, n := range names {
				ok = ok || n == m.name
			}
		}
		if !ok {
			continue
		}
		for _, fn := range []loader.Sym{m.ifn, m.tfn} {
			if fn != 0 {
				s.bindR(fn, -1)
			}
		}
	}
}

func (s *flowSolver) reportTemplates() {
	tr := s.templates()
	texts, names, dynamic := tr.texts, tr.names, tr.dynamic
	fmt.Printf("flowsolve: %d template calls, %d texts, %d names, %d types\n", len(s.tmplCalls), len(texts), len(names), len(tr.types))
	if dynamic != "" {
		fmt.Printf("flowsolve: DYNAMIC: %s\n", dynamic)
	}
	for _, t := range texts {
		if len(t) > 100 {
			t = t[:100] + "..."
		}
		fmt.Printf("flowsolve: text %q\n", t)
	}
	if out := *flagFlowNames; out != "" {
		var list []string
		for n := range names {
			list = append(list, n)
		}
		sort.Strings(list)
		if dynamic != "" {
			list = append([]string{"# dynamic: " + dynamic}, list...)
		}
		for _, t := range tr.types {
			list = append(list, "# type: "+strings.TrimPrefix(s.ldr.SymName(t), "type:"))
		}
		if err := os.WriteFile(out, []byte(strings.Join(list, "\n")+"\n"), 0666); err != nil {
			Errorf("flownames: %v", err)
		}
	}
}
