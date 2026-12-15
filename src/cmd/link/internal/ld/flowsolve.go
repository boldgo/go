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
// are unified. Reflection is two nodes. O is what it observes: what flows
// into it is visible to reflection. R, in O, is what reflection can give
// back as the label lR, which stands for everything in R: what code gets
// from it with no type the model knows, and what code stores through what
// it gets. Unsafe pointer conversions join R.

import (
	"encoding/binary"
	"fmt"
	"internal/abi"
	"maps"
	"math"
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
	"cmd/internal/objabi"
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
	lDerived              // a Value derived from what its labels are
	lDeref                // the same, through a pointer
	lDeep                 // the same, through more than one pointer
	lNew                  // a Value of what reflection makes, of a type that is not known
	lRA                   // what of R passes an assertion to the interface type sym, or has the type sym
	lOpaque               // a Value of what its labels do not say
	lMade                 // the func MakeFunc made at valCall node
	lIter                 // the iterator Value.Seq or Seq2 gave at valCall node
	nKinds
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
	cCopyFrom          // copy(container, src) through copy hub a
	cCopyTo            // copy(dst, container) through copy hub a
	cCallIface         // call site a with the node, b, as receiver
	cCallFunc          // call site a with the node as the func
	cDictSlot          // a := slot b of the dictionary
	cAssertDyn         // a := b asserted to the type, of a dictionary's slot
	cUnbox             // a gets what the node's boxes point to
	cAssert            // the node asserted to type b flows into a
	cDeref             // a is a Value derived through a pointer from the node
	cStr               // a is the node, a string, converted to an interface
	cWrite             // the node is node b of wset a
	cCallSlice         // the node is a Value whose func CallSlice calls
	cReflAssert        // the node is TypeAssert's dictionary: a := the Value b asserted to its type
	cIface             // what the Values ifaceReads[a] is given hold
	cDesc              // descriptor op b with a and t: see dTypeOf and the like
	cValCall           // valCalls[a] calls the funcs of the node, or if b is not -1 the methods named b of the values at t
	cMethOf            // the node has the types of methCalls[a]
	cMethName          // the node has the names methCalls[a] looks up
	cTmpl              // the node is what templates reach: see tmplModel
	cPrint             // the node is what fmt prints: see printLabel
	cTmplSet           // the node is the receiver of a call that executes or adds funcs: see tmplSetLabel
	cJSONOut           // the node is the out arg of jsonOuts[a]: see jsonOutLabel
	cJSONIn            // the node is an interface the out arg of jsonOuts[a] points to
	cLoadK             // cLoad, but not from the maps keyMaps keeps
	cStoreK            // cStore, but not to the maps keyMaps keeps
	cKeyStore          // a is stored under the key b, a name: see keyApply
	cKeyLoad           // a := what is under the key b
	cKeyCopy           // a map the node is copied into map a; b gets its values
	cKeyCopyTo         // map a is copied into the node
	cKeyMirror         // the node is what map a holds under a key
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
	refl          bool       // in reflection's own code
	caller        loader.Sym // the function the call is in
}

type flowFunc struct {
	sym   loader.Sym
	sum   *flowsum.Summary
	base  int32
	syms  []loader.Sym
	byref []bool
	used  []bool  // params and results the ops use
	subst []int32 // the node standing for each node
	idle  bool    // a method wrapper nothing calls yet: its ops wait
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
	sets   []*labelSet // per node with many labels: the labels as a set
	cnt    []int32     // per node: its number of labels
	work   []int32

	labels  []flabel
	labelOf map[flabel]int32
	parts   []int32 // per label: its first part node, or -1

	cons     []fcons
	onR      []bool
	onRA     map[[2]int32]bool      // constraint and type: applied to what of R passes an assertion to the type
	rsubs    map[loader.Sym][]int32 // by type, the constraints applied to what of R passes an assertion to it
	rsubT    []loader.Sym
	raLabels []int32 // the lRA labels           // the types of rsubs, in order
	calls    []fcall
	bound    map[[3]int32]struct{}

	funcs   map[loader.Sym]*flowFunc
	pending []*flowFunc
	names   map[string]int32
	nameStr []string

	keyParent  []int32
	fields     map[[2]int32]int32
	keyFields  map[int32][]int32
	unsafeKeys map[int32]bool
	reflKeys   map[int32]loader.Sym // struct keys of types in R: the type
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
	reflF     map[loader.Sym]uint8 // reflBound and reflGives
	unsafeT   map[loader.Sym]bool
	topCalls  map[int32]bool
	wCalls    map[int32]bool
	derived   map[[2]int32]int32

	R, O, panics    int32
	origins         map[[2]int32]string // with -flowdebug=origin, the code that gave a node R or a top
	originSeq       map[[2]int32]int
	edgeBy          map[string]int // with -flowdebug=edges, the edges by the code that made them
	copyHubs        []copyHub
	tracedBig       bool
	edgeTo          int32 // with -flowdebug=edgeto=func:n, that node, whose incoming edges are printed
	edgeToN         int
	edgeName        func(int32) string
	edgeAt          string             // with edgeTo, the op or call that makes edges
	wRsum           bool               // wR writes R's label: it is given it, or more than wRsumAt labels
	originFrom      map[[2]int32]int32 // the node whose constraint gave it, for those apply gave
	applyAt         int32              // with origins, the node apply runs for, or -1
	originNode      int32              // with origins, the node whose containers and boxes they are kept for too, or -1
	originType      loader.Sym         // with origins, the type they are kept for too, or 0
	passing         bool
	wsets           []*wset
	wsetOf          map[loader.Sym]*wset    // by the function whose calls write
	wR              *wset                   // writes all R holds
	wRout           int32                   // what wR writes, through which it reaches where
	wRwhy           [][3]int32              // the wsets that give wR what they are given: wset, node, label
	writers         [][2]int32              // calls that write: the Value and the function, or -1-top
	fresh           map[int32]int32         // by call site, the label of what a New or Make call makes
	freshN          map[int32]int32         // by call site, the node of what a New or Make call makes
	rtypes          [2]loader.Sym           // reflection's descriptor types: *reflect.rtype, internal/reflectlite.rtype
	anyDesc         [2]int32                // the Types of each that describe any type
	ownDesc         [2]int32                // the Types of each reflection's code makes: they reach code only through its API
	descs           [2]map[loader.Sym]int32 // the Types of each, by the type they describe
	rtCalls         map[[2]int32]bool       // the cCallIface constraints a Type reached, by descriptor type
	sfType          [2]int32                // StructField's Type: its field key and index
	methodType      [2]int32                // Method's Type: its field key and index
	valueT          [2]loader.Sym           // reflect.Value, internal/reflectlite.Value
	valTypes        []*valType
	mapOfs          []*mapOf
	valCalls        []*valCall
	yields          map[[2]int32]bool     // the nodes of yield funcs each iterator is called with, by node and valCall or summary site
	yieldN          map[int32]int32       // by the node of a yield func, how many iterators call it
	iterSums        map[[2]int32]*iterSum // by iterator kind and refl, the site that calls yield funcs with what all of them yield
	reflVals        map[reflValKey]*reflVal
	reflRecv        map[[2]int32]int32 // by site and func of reflect, the receiver of its calls
	methCalls       []*methCall
	reflClos        map[string][]loader.Sym  // reflect's closures, by the function they are in
	fnTypes         map[loader.Sym]bool      // holdsFunc of each type asked
	nameTypes       map[int32]loader.Sym     // by the name of a type, its symbol, or 0
	compT           map[compKey][]loader.Sym // by type and depth, what compTypes returns
	compD           map[compKey][]int32      // by type and depth, what compDescs returns
	derivedL        int32
	derefL, deepL   int32
	newL            int32
	opaqueL         int32
	errorT          loader.Sym // the type error
	ifaceReads      []*ifaceRead
	Rs              int32              // what code stores through pointers reflection gives
	rsTyped         map[[2]int32]int32 // the same, by part and the name of its type
	rsOpen          map[int32][]int32  // the parts of R's containers of unknown type, by part
	top, topStr, rl int32
	empty           int32 // a node that never holds a label
	kinds           map[loader.Sym]uint8
	ltrack          map[loader.Sym]bool
	handles         map[loader.Sym]bool
	siteObjs        bool // a label per site for the containers of interfaces and funcs
	locT            map[loader.Sym]bool

	tmplCalls  []tmplCall
	tmplHTML   map[int32]bool // the call sites that make sets of html/template
	later      []flowLater
	indirect   string                    // a template text entry used as a func value
	tmplRefl   string                    // a template text entry or Execute reflection can call
	tmplFuncs  string                    // a Funcs reflection can call
	tm         *tmplModel                // the template evaluator's model, once a template can run
	pm         *printModel               // fmt's print model, once fmt can print
	printFns   map[loader.Sym]int        // see printArgs
	copyFns    map[loader.Sym]bool       // see mapsCopy
	keyMaps    map[int32]*keyMap         // by label, the maps whose values are kept by key
	keyTs      map[loader.Sym]bool       // see keyable
	keyed      []int32                   // per root, 1 + the label of the clean map whose values it is
	keyQ       []int32                   // the maps that became dirty, for keyFlush
	keyAdd     bool                      // addLabel is a keyMirror's
	recvs      map[[2]int32]int32        // by node and type, what of the node a method of the type gets
	reflAll    map[loader.Sym]bool       // types reflection calls all exported methods of
	funcType   map[loader.Sym]loader.Sym // a func's type, where it is converted to an interface
	mtypOf     map[loader.Sym]loader.Sym // a method's type, without the receiver
	variadic   map[loader.Sym]int32      // the variadic param of each func reflection calls, if it fills it
	sliceFns   map[loader.Sym]bool       // funcs CallSlice can call
	callSlice  bool                      // CallSlice can call any func reflection holds
	sliceWhy   [2]int32                  // the node and label that let it
	anonTypes  map[int32][]loader.Sym    // the unnamed struct types of each field key
	rev        map[int32][]int32
	revName    func(int32) string
	tmplAPIs   map[loader.Sym]string
	mismatches []string
	nosums     []string
	unknownOps map[string]int // OpUnknown ops by package
	concats    []fconcat
	strSeeds   [][2]int32 // node and string label of each string source
	jsonOuts   []jsonOut
	jsonLabels map[int32]bool  // the labels of the JSON values decoding stores
	jsonObjs   map[int32]int32 // of them the containers, with the jsonVal they hold
	json       jsonInfo
	reflNames  map[int32]bool // names reflection calls methods by
	waiting    map[flowLater]bool
	stats      struct{ mismatch, nosum, unions, cycles int }
	nedges     int                  // edges added
	collapseAt int                  // nedges at which to collapse cycles next
	holds      []uint8              // per root: holdAny, or what of its labels the type of what it stands for keeps
	hsig       map[int32]uint32     // per root that holdCont, the kinds of its type
	hcanon     map[int32]loader.Sym // per root that holdCont, its type if its values hold only strings and scalars
	canons     map[loader.Sym]int32 // by type, the label typedR gives
	hasRl      []bool               // per root: it has R's label
	payloads   map[loader.Sym]*payload
	shaped     map[loader.Sym]bool
	payloadTs  []loader.Sym // the types with methods, once needed

	start, deadline, report time.Time
	stop                    bool // past the deadline
	npts, steps             int
}

// A flowLater is a call, or with c -1 a reflection call, of a function
// that is not reachable yet.
type flowLater struct {
	c, recv int32
	fn      loader.Sym
	vc      int32 // if not 0, valCalls[vc-1] calls fn
	obs     bool  // with c -1, reflection only observes fn's results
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
		globals: map[loader.Sym]int32{}, methods: map[loader.Sym][]fmethod{},
		imeths: map[loader.Sym][]fmethod{}, impl: map[loader.Sym]*implBits{}, data: map[int32]int32{},
		partNames: map[[2]int32]int32{},
		dictRel:   map[loader.Sym]map[int32]loader.Sym{}, reflT: map[loader.Sym]bool{},
		reflF: map[loader.Sym]uint8{}, fnTypes: map[loader.Sym]bool{}, nameTypes: map[int32]loader.Sym{}, unsafeT: map[loader.Sym]bool{},
		topCalls: map[int32]bool{}, wCalls: map[int32]bool{}, topNames: map[topName]bool{}, derived: map[[2]int32]int32{},
		waiting: map[flowLater]bool{}, unknownOps: map[string]int{},
		tmplAPIs: map[loader.Sym]string{}, tmplHTML: map[int32]bool{}, rsTyped: map[[2]int32]int32{}, rsOpen: map[int32][]int32{},
	}
	s.R = s.newNode()
	s.O = s.newNode()
	s.edge(s.R, s.O)
	s.Rs = s.newNode()
	s.edge(s.Rs, s.R)
	s.panics = s.newNode()
	s.empty = s.newNode()
	s.kinds = map[loader.Sym]uint8{}
	s.ltrack = map[loader.Sym]bool{}
	s.handles = map[loader.Sym]bool{}
	s.locT = map[loader.Sym]bool{}
	s.top = s.label(flabel{kind: lTop})
	s.topStr = s.label(flabel{kind: lTopStr})
	s.rl = s.label(flabel{kind: lR})
	s.derivedL = s.label(flabel{kind: lDerived})
	s.derefL = s.label(flabel{kind: lDeref})
	s.deepL = s.label(flabel{kind: lDeep})
	s.newL = s.label(flabel{kind: lNew})
	s.opaqueL = s.label(flabel{kind: lOpaque})
	s.errorT = s.ldr.Lookup("type:error", 0)
	s.onRA = map[[2]int32]bool{}
	s.hsig = map[int32]uint32{}
	s.hcanon = map[int32]loader.Sym{}
	s.canons = map[loader.Sym]int32{}
	s.payloads = map[loader.Sym]*payload{}
	s.shaped = map[loader.Sym]bool{}
	s.copyFns = map[loader.Sym]bool{}
	s.keyMaps = map[int32]*keyMap{}
	s.keyTs = map[loader.Sym]bool{}
	s.rsubs = map[loader.Sym][]int32{}
	s.wsetOf = map[loader.Sym]*wset{}
	if flowDebug["edges"] != "" {
		s.edgeBy = map[string]int{}
	}
	if flowDebug["origin"] != "" {
		s.origins = map[[2]int32]string{}
		s.originFrom = map[[2]int32]int32{}
		s.applyAt = -1
		s.originNode = -1
		if n, err := strconv.Atoi(flowDebug["originnode"]); err == nil {
			s.originNode = int32(n)
		}
		if t := flowDebug["origintype"]; t != "" {
			s.originType = s.ldr.Lookup(t, 0)
		}
	}
	s.fresh = map[int32]int32{}
	s.freshN = map[int32]int32{}
	s.descSetup()
	s.reflInit()
	return s
}

// flowDebug holds the -flowdebug diagnostics; a key given without a
// value maps to "1".
var flowDebug = map[string]string{}

func addFlowDebug(s string) {
	k, v, ok := strings.Cut(s, "=")
	if !ok {
		v = "1"
	}
	flowDebug[k] = v
}

// Nodes and labels.

func (s *flowSolver) newNode() int32 {
	n := int32(len(s.parent))
	s.parent = append(s.parent, n)
	s.pts = append(s.pts, nil)
	s.adj = append(s.adj, nil)
	s.done = append(s.done, 0)
	s.queued = append(s.queued, false)
	s.sets = append(s.sets, nil)
	s.cnt = append(s.cnt, 0)
	s.holds = append(s.holds, holdAny)
	s.hasRl = append(s.hasRl, false)
	s.keyed = append(s.keyed, 0)
	return n
}

// wRsumAt is how many labels wR writes each of before it writes only
// R's label, which stands for them as all it writes R holds. Writing each
// of thousands where R reaches makes the sets too big to solve.
const wRsumAt = 1024

// What a node can hold, from its type: anything, strings only, or nothing,
// as scalars carry no labels; containers, only containers whose type and
// element and key types are of the same kinds (hsig), which shaped code
// agrees on with that of its instances; funcs, only funcs. The stricter
// the larger. holdR is wR's output: once wRsum, all it gives is R's
// label.
const (
	holdAny uint8 = iota
	holdStr
	holdNone
	holdR
	holdCont
	holdFunc
)

// held returns what label l is in the root r, which holds only h, or -1.
func (s *flowSolver) held(r int32, h uint8, l int32) int32 {
	lab := s.labels[l]
	switch h {
	case holdStr:
		switch lab.kind {
		case lStr, lTopStr:
			return l
		case lTop, lR, lRA:
			return s.topStr
		}
	case holdR:
		if s.wRsum {
			return s.rl
		}
		return l
	case holdCont:
		switch lab.kind {
		case lObj:
			if sig := s.kindSig(lab.sym); sig != 0 && sig != s.hsig[r] {
				return -1
			}
		case lType, lFunc, lMethod, lIMethod, lBox, lStr, lTopStr, lTmpl, lDict:
			return -1
		case lR, lRA:
			if t := s.hcanon[r]; t != 0 {
				return s.typedR(t)
			}
		}
		return l
	case holdFunc:
		switch lab.kind {
		case lType, lObj, lBox, lStr, lTopStr, lTmpl, lDict:
			return -1
		}
		return l
	}
	return -1
}

// typeHolds returns what a node of type t holds, and for a container its
// hsig.
func (s *flowSolver) typeHolds(t loader.Sym) (uint8, uint32) {
	switch k := s.kind(t); k {
	case abi.String:
		return holdStr, 0
	case abi.Func:
		return holdFunc, 0
	case abi.Slice, abi.Map, abi.Chan:
		if sig := s.kindSig(t); sig != 0 {
			return holdCont, sig
		}
	default:
		if scalarKind(k) {
			return holdNone, 0
		}
	}
	return holdAny, 0
}

// kindSig returns the kinds of the container type t, its element type and
// its key type, or 0 if they are not known.
func (s *flowSolver) kindSig(t loader.Sym) uint32 {
	k, e := s.kind(t), s.kind(s.elemOf(t))
	if e == abi.Invalid {
		return 0
	}
	sig := uint32(k) | uint32(e)<<8
	if k == abi.Map {
		kk := s.kind(s.keyOf(t))
		if kk == abi.Invalid {
			return 0
		}
		sig |= uint32(kk) << 16
	}
	return sig
}

// setHolds makes node n hold only what h and sig let it.
func (s *flowSolver) setHolds(n int32, h uint8, sig uint32) {
	s.holds[n] = h
	if h == holdCont {
		s.hsig[n] = sig
	}
}

// setCanon makes node n, of type t, a container that holds only strings
// and scalars, hold typedR(t) for R's label: of R's values, only those of
// its type can be there.
func (s *flowSolver) setCanon(n int32, t loader.Sym) {
	if t == 0 || s.holds[n] != holdCont || !s.stringsOnly(t) {
		return
	}
	s.hcanon[n] = t
}

// stringsOnly reports whether container type t holds only strings and
// scalars.
func (s *flowSolver) stringsOnly(t loader.Sym) bool {
	ok := func(e loader.Sym) bool {
		k := s.kind(e)
		return k == abi.String || scalarKind(k)
	}
	switch s.kind(t) {
	case abi.Map:
		return ok(s.keyOf(t)) && ok(s.elemOf(t))
	case abi.Slice, abi.Chan:
		return ok(s.elemOf(t))
	}
	return false
}

// typedR returns the label that stands for R's values of type t, which
// is not an interface type: constraints apply to each of R's labels that
// passes an assertion to t, as for R's label they do to all.
func (s *flowSolver) typedR(t loader.Sym) int32 {
	if l, ok := s.canons[t]; ok {
		return l
	}
	l := s.label(flabel{kind: lRA, sym: t})
	s.canons[t] = l
	return l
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
	if ls := s.sets[r]; ls != nil {
		return ls.has(l)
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
	if h := s.holds[r]; h != holdAny {
		if l = s.held(r, h, l); l < 0 {
			return
		}
	}
	if l = s.descAt(r, l); l < 0 {
		return
	}
	if k := s.keyed[r]; k != 0 && !s.keyAdd {
		s.keyDirty(k - 1)
	}
	if l == s.rl && (r == s.R || r == s.O) || s.has(r, l) {
		return
	}
	if s.labels[l].kind == lRA && (r == s.R || r == s.O || s.hasRl[r]) {
		return
	}
	if r != s.R && s.subsumed(r, l) {
		return
	}
	if !s.wRsum && s.wR != nil && r == s.find(s.wR.c) && (l == s.rl || s.cnt[r] >= wRsumAt) {
		s.wRsum = true
	}
	if s.origins != nil && !s.passing && (l == s.rl || s.labels[l].kind == lTop || s.originLabel(l)) {
		pc, _, line, _ := runtime.Caller(1)
		k := [2]int32{r, l}
		s.origins[k] = fmt.Sprintf("%s:%d", strings.TrimPrefix(runtime.FuncForPC(pc).Name(), "cmd/link/internal/ld.(*flowSolver)."), line)
		if s.originSeq == nil {
			s.originSeq = map[[2]int32]int{}
		}
		s.originSeq[k] = len(s.originSeq)
		if s.applyAt >= 0 {
			s.originFrom[k] = s.applyAt
		}
	}
	if l == s.rl {
		s.hasRl[r] = true
	}
	s.pts[r] = append(s.pts[r], l)
	s.cnt[r]++
	if s.npts++; s.npts&0xffff == 0 {
		s.tick()
	}
	if ls := s.sets[r]; ls != nil {
		ls.add(l, len(s.labels))
	} else if len(s.pts[r]) > 32 {
		// A node with many labels keeps them as a set, and in pts only
		// the ones not processed yet.
		ls := new(labelSet)
		for _, x := range s.pts[r] {
			ls.add(x, len(s.labels))
		}
		s.sets[r] = ls
		s.pts[r] = append([]int32(nil), s.pts[r][s.done[r]:]...)
		s.done[r] = 0
	}
	s.push(r)
}

// subsumed reports whether the root r has label l in having R's: R has
// it, and the constraints of what has R's are applied to R's labels. The
// receiver of a call of a method is the node with the constraint's data,
// which has R's too. wR writes into what R holds by its labels, R's being
// what it writes itself.
func (s *flowSolver) subsumed(r, l int32) bool {
	switch s.labels[l].kind {
	case lType, lObj, lBox, lFunc, lMethod, lIMethod:
		if !s.hasRl[r] || s.wR != nil && (r == s.find(s.wR.deep) || r == s.find(s.wR.w)) {
			return false
		}
		return s.has(s.R, l)
	}
	return false
}

// passLabel adds label l to n along an edge.
func (s *flowSolver) passLabel(n, l int32) {
	if s.steps++; s.steps&0xffff == 0 {
		s.tick()
	}
	if s.stop {
		return
	}
	if s.origins == nil {
		s.addLabel(n, l)
		return
	}
	s.passing = true
	s.addLabel(n, l)
	s.passing = false
}

// labelsOf returns the labels of the root r.
func (s *flowSolver) labelsOf(r int32) []int32 {
	ls := s.sets[r]
	if ls == nil {
		return s.pts[r]
	}
	return ls.appendTo(make([]int32, 0, s.cnt[r]))
}

// processed returns the labels of the root r its edges and constraints
// have met: for a node with a set, all its labels.
func (s *flowSolver) processed(r int32) []int32 {
	if s.sets[r] != nil {
		return s.labelsOf(r)
	}
	return s.pts[r][:s.done[r]]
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
		if t := s.labels[o].sym; t != 0 {
			for i := range int32(3) {
				pt := s.partType(t, i)
				h, sig := s.typeHolds(pt)
				s.setHolds(s.parts[o]+i, h, sig)
				s.setCanon(s.parts[o]+i, pt)
			}
		}
		if s.keyable(o) {
			s.keyed[s.parts[o]+flowsum.PartVal] = o + 1
		}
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
	if s.edgeTo > 0 && rb == s.find(s.edgeTo) && s.edgeToN < 40 {
		s.edgeToN++
		if s.edgeName == nil {
			s.edgeName = s.namer()
		}
		var pcs [8]uintptr
		n := runtime.Callers(2, pcs[:])
		fr := runtime.CallersFrames(pcs[:n])
		var st []string
		for {
			f, more := fr.Next()
			st = append(st, fmt.Sprintf("%s:%d", strings.TrimPrefix(f.Function, "cmd/link/internal/ld.(*flowSolver)."), f.Line))
			if !more {
				break
			}
		}
		fmt.Printf("flowtrace: edge %s (%d labels) -> %s, by %s, at %s\n", s.edgeName(ra), s.cnt[ra], s.edgeName(rb), strings.Join(st, " < "), s.edgeAt)
	}
	if s.edgeBy != nil {
		pc, _, line, _ := runtime.Caller(1)
		s.edgeBy[fmt.Sprintf("%s:%d", strings.TrimPrefix(runtime.FuncForPC(pc).Name(), "cmd/link/internal/ld.(*flowSolver)."), line)]++
	}
	if ls := s.sets[ra]; ls != nil {
		if ls.bits != nil {
			for w, x := range ls.bits {
				for x != 0 {
					s.passLabel(rb, int32(w*64+bits.TrailingZeros64(x)))
					x &= x - 1
				}
			}
			return
		}
		words, i := ls.words, 0
		for w, x := range ls.sum {
			for x != 0 {
				base := int32(w*64+bits.TrailingZeros64(x)) * 64
				x &= x - 1
				for y := words[i]; y != 0; y &= y - 1 {
					s.passLabel(rb, base+int32(bits.TrailingZeros64(y)))
				}
				i++
			}
		}
		return
	}
	for i := 0; i < len(s.pts[ra]); i++ {
		s.passLabel(rb, s.pts[ra][i])
	}
}

// union makes a and b one node.
func (s *flowSolver) union(a, b int32) {
	ra, rb := s.find(a), s.find(b)
	if ra == rb {
		return
	}
	for _, r := range [2]int32{ra, rb} {
		if k := s.keyed[r]; k != 0 {
			s.keyDirty(k - 1)
		}
	}
	if ra == s.R {
		s.joinR(rb)
		return
	}
	if rb == s.R {
		s.joinR(ra)
		return
	}
	if ra == s.O || rb == s.O {
		// O stays a node of its own.
		s.edge(ra, rb)
		s.edge(rb, ra)
		return
	}
	if s.holds[ra] != s.holds[rb] || s.holds[ra] == holdCont && (s.hsig[ra] != s.hsig[rb] || s.hcanon[ra] != s.hcanon[rb]) {
		// Of nodes that hold different labels, as what aliases a typed
		// part can be that of other types too in shaped code, each takes
		// what it can of the other's.
		s.edge(ra, rb)
		s.edge(rb, ra)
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
	s.sets[rb] = nil
	moved := s.adj[rb]
	s.adj[rb] = nil
	s.adj[ra] = append(s.adj[ra], moved...)
	// The labels ra has processed have not met rb's edges and constraints.
	for _, l := range s.processed(ra) {
		for _, a := range moved {
			if a >= 0 {
				s.passLabel(a, l)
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
	h, sig := s.fieldHolds(k, i)
	s.setHolds(n, h, sig)
	s.setCanon(n, s.fieldType(k, i))
	switch {
	case s.descField(k, i):
		s.edge(n, s.O)
	case s.reflKey(k):
		// reflect's own memory, unsafe or not, is reflection's.
		s.edge(n, s.O)
		s.addLabel(n, s.rl)
	case s.unsafeKeys[k]:
		s.joinR(n)
	case s.reflField(k, i):
		s.edge(n, s.O)
	}
	return n
}

// fieldHolds returns what field i of the struct types of key k can hold,
// and its hsig.
func (s *flowSolver) fieldHolds(k, i int32) (uint8, uint32) {
	h, sig := holdAny, uint32(0)
	for j, t := range s.keyTypes(k) {
		if s.kind(t) != abi.Struct || int(i) >= decodetypeStructFieldCount(s.ldr, s.ctxt.Arch, t) {
			return holdAny, 0
		}
		ht, hs := s.typeHolds(decodetypeStructFieldType(s.ctxt, s.ctxt.Arch, t, int(i)))
		switch {
		case j == 0:
			h, sig = ht, hs
		case ht == h && hs == sig:
		case ht <= holdNone && h <= holdNone && ht != holdAny && h != holdAny:
			h = holdStr
		default:
			return holdAny, 0
		}
	}
	return h, sig
}

// fieldType returns the type of field i of the struct types of key k, or
// 0 if they differ.
func (s *flowSolver) fieldType(k, i int32) loader.Sym {
	var ft loader.Sym
	for j, t := range s.keyTypes(k) {
		if s.kind(t) != abi.Struct || int(i) >= decodetypeStructFieldCount(s.ldr, s.ctxt.Arch, t) {
			return 0
		}
		switch f := decodetypeStructFieldType(s.ctxt, s.ctxt.Arch, t, int(i)); {
		case j == 0:
			ft = f
		case f != ft:
			return 0
		}
	}
	return ft
}

// reflField reports whether reflection can read field i of the struct
// type of key k: k's type is in O and the field is exported.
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
	} else if s.unsafeKeys[ra] && !s.reflKey(ra) {
		for _, i := range s.keyFields[ra] {
			if !s.descField(ra, i) {
				s.joinR(s.fields[[2]int32{ra, i}])
			}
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
				s.edge(s.fields[[2]int32{ra, i}], s.O)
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

// staticString labels the global string g with its initial value: what
// -X sets it to, else the string its data holds, else "".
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
	if v, ok := strdata[ldr.SymName(g)]; ok && ldr.SymVersion(g) == 0 {
		s.strSeeds = append(s.strSeeds, [2]int32{n, s.str(v)})
		return
	}
	v := ""
	relocs := ldr.Relocs(g)
	for i := 0; i < relocs.Count(); i++ {
		if r := relocs.At(i); r.Off() == 0 && r.Sym() != 0 {
			v = ldr.DataString(r.Sym())
		}
	}
	s.strSeeds = append(s.strSeeds, [2]int32{n, s.str(v)})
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
		if !s.descField(k, i) && !s.reflKey(k) {
			s.joinR(s.fields[[2]int32{k, i}])
		}
	}
	for _, t := range s.keyTypes(k) {
		s.unsafeType(t)
	}
}

// keyTypes returns the struct types whose field key is k.
func (s *flowSolver) keyTypes(k int32) []loader.Sym {
	name := s.nameStr[k]
	if !strings.HasPrefix(name, "anon:") {
		if t := s.ldr.Lookup("type:"+name, 0); t != 0 {
			return []loader.Sym{t}
		}
		return nil
	}
	if s.anonTypes == nil {
		s.anonTypes = map[int32][]loader.Sym{}
		for t := loader.Sym(1); int(t) < s.ldr.NSym(); t++ {
			if strings.HasPrefix(s.ldr.SymName(t), "type:struct {") {
				k := s.typeKey(t)
				s.anonTypes[k] = append(s.anonTypes[k], t)
			}
		}
	}
	return s.anonTypes[k]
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
	ldr, arch := s.ldr, s.ctxt.Arch
	name := strings.TrimPrefix(ldr.SymName(t), "type:")
	p := ldr.Data(t)
	switch {
	case len(p) == 0:
	case abi.TFlag(p[abi.TFlagOff(arch.PtrSize)])&abi.TFlagNamed != 0:
		if i := strings.IndexByte(name, '['); i >= 0 {
			name = "generic:" + name[:i]
		}
	case decodetypeKind(arch, p) == abi.Struct:
		name = flowsum.AnonKey(decodetypeStructFieldCount(ldr, arch, t), func(i int) (string, abi.Kind) {
			var k abi.Kind
			if ft := decodetypeStructFieldType(s.ctxt, arch, t, i); ft != 0 && len(ldr.Data(ft)) > 0 {
				k = decodetypeKind(arch, ldr.Data(ft))
			}
			return decodetypeStructFieldName(ldr, arch, t, i), k
		})
	}
	return s.intern(name)
}

// reflLabel models what code can do with label l in R. The funcs it holds
// reflection calls only where it is given them: see callVal.
func (s *flowSolver) reflLabel(l int32) {
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		// Code reads what the containers it gets hold, and stores into
		// them through the pointers it gets. Reflection writes only
		// those it makes and what a wset makes writable.
		for p := int32(0); p < 3; p++ {
			n := s.part(l, int(p))
			if lab.node == -1 {
				s.joinR(n)
				continue
			}
			s.edge(n, s.R)
			switch t := s.partName(lab.sym, p); {
			case t == noPart:
			case t < 0:
				s.edge(s.Rs, n)
				s.rsOpen[p] = append(s.rsOpen[p], n)
				for k, rs := range s.rsTyped {
					if k[0] == p {
						s.edge(rs, n)
					}
				}
			default:
				s.edge(s.Rs, n)
				s.edge(s.rsNode(p, t), n)
			}
		}
	case lBox:
		s.edge(lab.node, s.R)
		s.edge(s.Rs, lab.node)
	}
}

// obsLabel models what reflection can do with label l in O: read what
// the containers it observes hold, and use the types of its values.
func (s *flowSolver) obsLabel(l int32) {
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		for p := int32(0); p < 3; p++ {
			s.edge(s.part(l, int(p)), s.O)
		}
	case lBox:
		s.edge(lab.node, s.O)
	case lType:
		s.reflType(lab.sym)
		if s.reflNames != nil {
			s.reflMethods(lab.sym, nil)
		}
	}
}

// rsNode returns the node of what code stores through pointers
// reflection gives into part p of type t of containers: only R's
// containers whose part p has that type get it.
func (s *flowSolver) rsNode(p, t int32) int32 {
	if t < 0 {
		return s.Rs
	}
	k := [2]int32{p, t}
	if n, ok := s.rsTyped[k]; ok {
		return n
	}
	n := s.newNode()
	s.rsTyped[k] = n
	s.edge(n, s.R)
	for _, m := range s.rsOpen[p] {
		s.edge(n, m)
	}
	return n
}

// labelOrigins returns the nodes that got label l other than along an
// edge, among those l reaches n through, and the code that gave it.
func (s *flowSolver) labelOrigins(n, l int32) string {
	rev, name := s.revGraph()
	at := map[int32][]string{}
	for k, o := range s.origins {
		if k[1] == l {
			at[s.find(k[0])] = append(at[s.find(k[0])], name(k[0])+" by "+o)
		}
	}
	seen := map[int32]bool{s.find(n): true}
	q := []int32{s.find(n)}
	var out []string
	for len(q) > 0 && len(out) < 12 {
		v := q[0]
		q = q[1:]
		out = append(out, at[v]...)
		for _, p := range rev[v] {
			if !seen[p] && s.has(p, l) {
				seen[p] = true
				q = append(q, p)
			}
		}
	}
	return strings.Join(out, "; ")
}

// rlPath returns the nodes R reaches n through, from the first that holds
// it without an edge from another that does.
func (s *flowSolver) rlPath(n int32) string { return s.labelPath(n, s.rl) }

func (s *flowSolver) labelPath(n, lab int32) string {
	_, name := s.revGraph()
	var segs []string
	seen := map[int32]bool{}
	for len(segs) < 12 {
		seg, end := s.pathSeg(n, lab)
		segs = append(segs, seg)
		seen[end] = true
		next := int32(-1)
		best := -1
		for k, f := range s.originFrom {
			if k[1] == lab && s.find(k[0]) == end && (best < 0 || s.originSeq[k] < best) {
				next, best = s.find(f), s.originSeq[k]
			}
		}
		if next < 0 || seen[next] {
			break
		}
		segs[len(segs)-1] += " <= by a constraint of " + name(next)
		n = next
	}
	return strings.Join(segs, "; ")
}

// pathSeg returns the edges lab comes to n through, and the node it
// comes from.
func (s *flowSolver) pathSeg(n, lab int32) (string, int32) {
	rev, name := s.revGraph()
	from := map[int32]int32{s.find(n): -1}
	q := []int32{s.find(n)}
	end := s.find(n)
	for len(q) > 0 {
		v := q[0]
		q = q[1:]
		end = v
		found := false
		for _, p := range rev[v] {
			if _, ok := from[p]; ok || (lab == s.rl && p == s.find(s.R)) || !s.has(p, lab) {
				continue
			}
			from[p] = v
			q = append(q, p)
			found = true
		}
		if !found && v != s.find(n) {
			break
		}
	}
	var path []string
	for v := end; v >= 0 && len(path) < 16; v = from[v] {
		path = append(path, name(v))
	}
	return strings.Join(path, " -> "), end
}

// How reflection calls a func: with R's args, and giving back what it
// returns.
const (
	reflBound uint8 = 1 << iota
	reflGives
)

// bindR lets reflection call fn: its params get R and its results flow
// into it, or with obs, where reflection uses them but does not give them
// back, into O. recv, if not -1, is the receiver of a method value.
func (s *flowSolver) bindR(fn loader.Sym, recv int32, obs bool) {
	if !s.ldr.AttrReachable(fn) {
		s.wait(flowLater{c: -1, fn: fn, recv: recv, obs: obs})
		return
	}
	f := s.fn(fn)
	if f == nil {
		return
	}
	s.wake(f)
	if recv >= 0 && f.sum.NParam > 0 && f.used[0] {
		s.edge(recv, f.base)
	}
	nin := int32(f.sum.NParam - f.sum.NResult)
	if !obs && s.reflF[fn]&reflGives == 0 {
		s.reflF[fn] |= reflGives
		for i := nin; i < int32(f.sum.NParam); i++ {
			if f.used[i] {
				s.edge(f.base+i, s.R)
			}
		}
	}
	if s.reflF[fn]&reflBound != 0 {
		return
	}
	s.reflF[fn] |= reflBound
	if s.reflFn(fn) {
		if s.isCallSlice(fn) {
			s.sliceCall(0)
		}
		switch s.reflOpOf(fn) {
		case reflWrite, reflAppend, reflSetStr, reflSetNum, reflSetKey, reflSetElem:
			// Reflection writes what it holds through what it holds.
			w := s.wsetFor(fn)
			s.addLabel(w.w, s.rl)
			s.addLabel(w.c, s.rl)
		}
	}
	switch api := s.tmplAPIOf(fn); {
	case s.tmplRefl == "" && tmplRuns(api):
		s.tmplRefl = s.ldr.SymName(fn)
	case s.tmplFuncs == "" && api == "(*Template).Funcs":
		s.tmplFuncs = s.ldr.SymName(fn)
	}
	var vt loader.Sym
	if !s.callSlice && !s.sliceFns[fn] {
		vt = s.variadicType(fn, nin)
	}
	for i := int32(0); i < nin; i++ {
		if !f.used[i] {
			continue
		}
		if i == nin-1 && vt != 0 {
			// Call makes the variadic slice: it is reflection's own.
			o := s.label(flabel{kind: lObj, sym: vt, node: -1})
			s.addLabel(f.base+i, o)
			s.addLabel(s.R, o)
			if s.variadic == nil {
				s.variadic = map[loader.Sym]int32{}
			}
			s.variadic[fn] = f.base + i
			continue
		}
		switch s.paramHolds(fn, nin, i) {
		case holdStr:
			s.addLabel(f.base+i, s.topStr)
		case holdAny:
			s.addLabel(f.base+i, s.rl)
		}
	}
	for i := nin; i < int32(f.sum.NParam); i++ {
		if f.used[i] {
			s.edge(f.base+i, s.O)
		}
	}
}

// variadicType returns the type of the variadic param of fn, which has
// nin params, or 0 if fn is not variadic or its type is not known.
func (s *flowSolver) variadicType(fn loader.Sym, nin int32) loader.Sym {
	t, ok := s.funcType[fn]
	if !ok {
		t = s.mtypOf[fn]
	}
	if t == 0 {
		return 0
	}
	p := s.ldr.Data(t)
	if len(p) == 0 || decodetypeKind(s.ctxt.Arch, p) != abi.Func || !decodetypeFuncDotdotdot(s.ctxt.Arch, p) {
		return 0
	}
	n := int32(decodetypeFuncInCount(s.ctxt.Arch, p))
	if n != nin && n+1 != nin {
		return 0
	}
	relocs := s.ldr.Relocs(t)
	return decodetypeFuncInType(s.ldr, s.ctxt.Arch, t, &relocs, int(n-1))
}

// isCallSlice reports whether fn is reflect's Value.CallSlice.
func (s *flowSolver) isCallSlice(fn loader.Sym) bool {
	name := s.ldr.SymName(fn)
	return strings.HasSuffix(name, "Value.CallSlice") || strings.HasSuffix(name, "Value).CallSlice")
}

// sliceCall notes that CallSlice can call fn, or with fn 0 any func
// reflection holds: it passes a slice it is given as the variadic param.
func (s *flowSolver) sliceCall(fn loader.Sym) {
	if s.callSlice {
		return
	}
	if fn != 0 {
		if s.sliceFns == nil {
			s.sliceFns = map[loader.Sym]bool{}
		}
		s.sliceFns[fn] = true
		if n, ok := s.variadic[fn]; ok {
			s.addLabel(n, s.rl)
			delete(s.variadic, fn)
		}
		return
	}
	s.callSlice = true
	for _, n := range s.variadic {
		s.addLabel(n, s.rl)
	}
	s.variadic = nil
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
				s.edge(f, s.O)
			}
		}
	}
	if t != s.rtypes[0] && t != s.rtypes[1] {
		// That label of a descriptor type is the Type that describes
		// any type: R holds the Types that reach it.
		s.addLabel(s.R, s.label(flabel{kind: lType, sym: t}))
	}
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
			m := fmethod{name: s.intern(name), mtyp: at[o+4], ifn: at[o+8], tfn: at[o+12]}
			if m.mtyp != 0 {
				if s.mtypOf == nil {
					s.mtypOf = map[loader.Sym]loader.Sym{}
				}
				for _, fn := range []loader.Sym{m.ifn, m.tfn} {
					if fn != 0 {
						s.mtypOf[fn] = m.mtyp
					}
				}
			}
			ms = append(ms, m)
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
	if t == 0 {
		return lab.kind != lType
	}
	switch lab.kind {
	case lType:
	case lFunc, lMethod:
		// The dynamic type of a func has its signature.
		if s.funcKind(t) {
			return s.sameSig(s.sigOf(l), t)
		}
		return s.payloadFor(t).fn
	case lMade, lIter:
		return s.funcKind(t) || s.payloadFor(t).fn
	case lObj:
		p := s.payloadFor(t)
		sig, ok := s.contSig(lab.sym)
		return p.all || !ok || p.sigs[sig]
	case lStr, lTopStr:
		return s.payloadFor(t).str
	case lBox:
		return s.payloadFor(t).box
	case lDerived, lDeref, lDeep, lNew, lOpaque:
		// Only a Value is marked so: these pass where one can.
		return s.payloadFor(t).all
	default:
		return true
	}
	p := s.ldr.Data(t)
	if len(p) == 0 {
		return true
	}
	switch decodetypeKind(s.ctxt.Arch, p) {
	case abi.Interface:
		return lab.kind == lBox || s.implements(l, t)
	case abi.Pointer:
		return lab.kind == lBox || s.handle(s.elemOf(t))
	case abi.Struct:
		// A handle's labels are those of what it refers to.
		return s.handle(t)
	}
	return false
}

// A payload is what labels other than their types the values of some
// types carry: strings, funcs, containers of the sigs, boxes, or with all
// any.
type payload struct {
	all, str, fn, box bool
	sigs              map[contSig]bool
}

// A contSig is the kind and the element and key types of a container
// type, which converting it keeps.
type contSig struct {
	k      abi.Kind
	e, key loader.Sym
}

// contSig returns the sig of container type t, if it is known: shaped
// code makes containers of shape types, which stand for others.
func (s *flowSolver) contSig(t loader.Sym) (contSig, bool) {
	c := contSig{k: s.kind(t), e: s.elemOf(t), key: s.keyOf(t)}
	if s.kind(c.e) == abi.Invalid || c.k == abi.Map && s.kind(c.key) == abi.Invalid {
		return c, false
	}
	shaped, ok := s.shaped[t]
	if !ok {
		shaped = strings.Contains(s.ldr.SymName(t), "go.shape.")
		s.shaped[t] = shaped
	}
	return c, !shaped
}

// payloadFor returns the payload of what passes an assertion to type t:
// of t, or for an interface of the types that have its methods. These are
// all that have, reachable or not, as what is reachable grows.
func (s *flowSolver) payloadFor(t loader.Sym) *payload {
	if p := s.payloads[t]; p != nil {
		return p
	}
	p := &payload{sigs: map[contSig]bool{}}
	switch {
	case s.kind(t) != abi.Interface:
		s.payloadOf(t, p, 0)
	case len(s.imethods(t)) == 0:
		p.all = true
	default:
		if s.payloadTs == nil {
			s.payloadTs = []loader.Sym{}
			for u := loader.Sym(1); u < loader.Sym(s.ldr.NSym()); u++ {
				if s.ldr.IsGoType(u) && s.kind(u) != abi.Interface && len(s.methodsOf(u)) > 0 {
					s.payloadTs = append(s.payloadTs, u)
				}
			}
		}
		for _, u := range s.payloadTs {
			if s.hasMethods(u, t) {
				s.payloadOf(u, p, 0)
			}
		}
	}
	s.payloads[t] = p
	return p
}

// payloadOf adds to p the payload of values of the concrete type t.
func (s *flowSolver) payloadOf(t loader.Sym, p *payload, depth int) {
	switch k := s.kind(t); k {
	case abi.String:
		p.str = true
	case abi.Func:
		p.fn = true
	case abi.Slice, abi.Map, abi.Chan:
		if sig, ok := s.contSig(t); ok {
			p.sigs[sig] = true
		} else {
			p.all = true
		}
	case abi.Struct:
		if s.handle(t) {
			p.all = true
		}
	case abi.Array:
		if depth < 4 {
			s.payloadOf(s.elemOf(t), p, depth+1)
		} else {
			p.all = true
		}
	case abi.Pointer:
		// One that stands for what it points to is boxed, and its copy
		// holds what that does.
		if !s.byref(t) {
			break
		}
		p.box = true
		if depth < 4 {
			s.payloadOf(s.elemOf(t), p, depth+1)
		} else {
			p.all = true
		}
	default:
		if !scalarKind(k) {
			p.all = true
		}
	}
}

// scalarKind reports whether values of kind k hold no labels.
func scalarKind(k abi.Kind) bool {
	return abi.Bool <= k && k <= abi.Complex128
}

// funcKind reports whether t is a func type.
func (s *flowSolver) funcKind(t loader.Sym) bool {
	if t == 0 {
		return false
	}
	p := s.ldr.Data(t)
	return len(p) > 0 && decodetypeKind(s.ctxt.Arch, p) == abi.Func
}

// sigOf returns a type with the signature of the func or method value l,
// or 0 if it is not known.
func (s *flowSolver) sigOf(l int32) loader.Sym {
	lab := s.labels[l]
	if lab.kind == lMethod {
		return s.mtypOf[lab.sym]
	}
	if _, ok := s.mtypOf[lab.sym]; ok {
		// A method expression: its type has the receiver too.
		return 0
	}
	return s.funcType[lab.sym]
}

// sameSig reports whether the func types a and b have the same params and
// results, or a is not known.
func (s *flowSolver) sameSig(a, b loader.Sym) bool {
	if a == 0 || a == b {
		return true
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	pa, pb := ldr.Data(a), ldr.Data(b)
	if !s.funcKind(a) || decodetypeFuncDotdotdot(arch, pa) != decodetypeFuncDotdotdot(arch, pb) {
		return false
	}
	n := decodetypeFuncInCount(arch, pa) + decodetypeFuncOutCount(arch, pa)
	if decodetypeFuncInCount(arch, pa) != decodetypeFuncInCount(arch, pb) || n != decodetypeFuncInCount(arch, pb)+decodetypeFuncOutCount(arch, pb) {
		return false
	}
	ra, rb := ldr.Relocs(a), ldr.Relocs(b)
	for i := range n {
		if decodetypeFuncInType(ldr, arch, a, &ra, i) != decodetypeFuncInType(ldr, arch, b, &rb, i) {
			return false
		}
	}
	return true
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
		s.bindR(fn, -1, false)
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
		return s.typeLabel(decodeItabType(ldr, s.ctxt.Arch, t))
	case ldr.IsDict(t) || strings.Contains(ldr.SymName(t), "."+objabi.GlobalDictPrefix+"."):
		// The dictionaries of instances made outside the generic
		// function's package lack the mark.
		return s.label(flabel{kind: lDict, sym: t})
	case ldr.IsGoType(t):
		return s.typeLabel(t)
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
	if to := flowDebug["edgeto"]; to != "" {
		if i := strings.LastIndexByte(to, ':'); i > 0 && to[:i] == ldr.SymName(fn) {
			k, _ := strconv.Atoi(to[i+1:])
			s.edgeTo = f.base + int32(k)
		}
	}
	// A method wrapper only passes on what it is given, until a call
	// gives it something.
	f.idle = sum.Wrapper
	if !f.idle {
		s.pending = append(s.pending, f)
	}
	return f
}

// wake queues the ops of f, if it waits for a call.
func (s *flowSolver) wake(f *flowFunc) {
	if f.idle {
		f.idle = false
		s.pending = append(s.pending, f)
	}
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
			flowsum.OpPanic, flowsum.OpEscape, flowsum.OpStructConv, flowsum.OpCapture,
			flowsum.OpKeyStore, flowsum.OpKeyCopy:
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
	"strings.TrimSpace": true,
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
		s.tmplHTML[c] = symPkg(s.ldr.SymName(callee)) == "html/template"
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
	if s.edgeTo > 0 {
		s.edgeAt = "ops of " + ldr.SymName(f.sym)
	}
	sum := f.sum
	node := func(a int64) int32 { return f.base + f.subst[a] }
	if name := ldr.SymName(f.sym); tmplEval(name) {
		if name == "text/template.(*Template).execute" {
			s.tmplExecute(f, node)
		}
		return
	}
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
				s.addLabel(node(a[0]), s.typeLabel(t))
				for _, fn := range funcsAt[a[0]] {
					if s.funcType == nil {
						s.funcType = map[loader.Sym]loader.Sym{}
					}
					if old, ok := s.funcType[fn]; ok && old != t {
						// Converted at two types: say not which.
						t = 0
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
			k := s.intern(sum.Strs[a[0]])
			if inReflect && s.descField(k, int32(a[1])) {
				// The Types reflection's code stores there are its
				// own: the Type methods that give them give their
				// descriptors.
				break
			}
			s.edge(node(a[2]), s.field(k, int32(a[1])))
		case flowsum.OpAliasField:
			k := s.intern(sum.Strs[a[1]])
			if inReflect && s.descField(k, int32(a[2])) {
				break
			}
			s.union(node(a[0]), s.field(k, int32(a[2])))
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
		case flowsum.OpKeyStore:
			s.keyStore(node(a[0]), s.intern(sum.Strs[a[1]]), node(a[2]), typ(a[3]))
		case flowsum.OpKeyLoad:
			s.keyLoad(node(a[0]), node(a[1]), s.intern(sum.Strs[a[2]]), typ(a[3]))
		case flowsum.OpKeyCopy:
			s.copyMap(node(a[0]), node(a[1]))
		case flowsum.OpAliasElem:
			s.addCons(node(a[1]), fcons{kind: cAlias, a: node(a[0]), b: int32(a[2]), t: typ(a[3])})
		case flowsum.OpArraySlice:
			o := s.label(flabel{kind: lObj, node: node(a[0])})
			s.union(s.part(o, flowsum.PartElem), node(a[1]))
			s.addLabel(node(a[0]), o)
		case flowsum.OpCall:
			args, results := op.Lists()
			callee := sym(a[0])
			c := s.site(list(args), list(results), -1, inReflect, f.sym)
			s.calls[c].static = true
			if p := symPkg(ldr.SymName(callee)); isTmplPkg(p) && !isTmplPkg(pkg) {
				tc := tmplCall{callee: callee, caller: f.sym, site: c, args: s.calls[c].args}
				s.tmplCalls = append(s.tmplCalls, tc)
				s.tmplCall(tc)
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
			c := s.site(list(args), list(results), s.methodName(sum.Strs[a[1]]), inReflect, f.sym)
			s.addCons(node(a[0]), fcons{kind: cCallIface, a: c, b: node(a[0])})
		case flowsum.OpCallFunc:
			args, results := op.Lists()
			c := s.site(list(args), list(results), -1, inReflect, f.sym)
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
				s.copyElems(dst, node(a[3]), s.partName(sym(a[1]), flowsum.PartElem))
				continue
			}
			et := s.partName(sym(a[1]), flowsum.PartElem)
			for _, v := range a[4:] {
				if v != 0 {
					s.addCons(dst, fcons{kind: cStore, a: node(v - 1), b: flowsum.PartElem, t: et})
				}
			}
		case flowsum.OpCopyElems:
			s.copyElems(node(a[0]), node(a[1]), -1)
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
			if a[0] != 0 && inReflect {
				// reflect's own memory: its code reads R's values from it
				// and what it stores there reflection only observes; what
				// it gives back is what the model of its API gives.
				n := node(a[0] - 1)
				s.edge(n, s.O)
				s.addLabel(n, s.rl)
			} else if a[0] != 0 {
				s.joinR(node(a[0] - 1))
			}
			if a[1] != 0 {
				s.unsafeKey(s.intern(sum.Strs[a[1]-1]))
			}
		case flowsum.OpStructConv:
			s.structConv(s.intern(sum.Strs[a[0]]), s.intern(sum.Strs[a[1]]))
		case flowsum.OpBox:
			s.addLabel(node(a[0]), s.label(flabel{kind: lBox, node: node(a[1])}))
		case flowsum.OpStrConv:
			s.addCons(node(a[1]), fcons{kind: cStr, a: node(a[0])})
		case flowsum.OpAssert:
			if t := sym(a[2]); t != 0 {
				s.addCons(node(a[1]), fcons{kind: cAssert, a: node(a[0]), b: int32(t)})
			} else {
				s.edge(node(a[1]), node(a[0]))
			}
		case flowsum.OpAssertDyn:
			s.addCons(node(a[2]), fcons{kind: cAssertDyn, a: node(a[0]), b: node(a[1])})
		case flowsum.OpUnbox:
			s.union(node(a[0]), node(a[1]))
			s.addCons(node(a[1]), fcons{kind: cUnbox, a: node(a[0])})
		case flowsum.OpConcat:
			parts, _ := op.Lists()
			s.concats = append(s.concats, fconcat{dst: node(a[0]), lits: uint64(a[1]), parts: list(parts)})
		case flowsum.OpSubstr:
			if a[2] == 0 || a[3] == 0 {
				s.strSeeds = append(s.strSeeds, [2]int32{node(a[0]), s.topStr})
				break
			}
			s.concats = append(s.concats, fconcat{dst: node(a[0]), parts: list([]int32{int32(a[1]) - 1}), lo: a[2], hi: a[3]})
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
	dst    int32
	lits   uint64 // bit i set: part i holds only the strings ops give it
	parts  []int32
	lo, hi int64 // for a slice of the one part, its bounds as flowsum.SubstrBound takes them; else 0
}

// obj returns the label of the containers of type t made at site. The
// containers of a type are one label, apart from the one reflection makes
// and the one the template packages make (tmpl), which hold FuncMaps and
// reach no reflection: a label per site makes the sets too big to solve,
// and a callee merges the containers of its callers anyway. With
// siteObjs, the containers that hold interfaces or funcs have a label per
// site, in the template packages too: they are where templates find
// values, and one label of []any makes every variadic call's args those
// of all.
func (s *flowSolver) obj(t loader.Sym, site int32, tmpl bool) int32 {
	switch {
	case t == 0:
		return s.label(flabel{kind: lObj, node: site})
	case s.siteObjs && s.tmplLoc(t):
		return s.label(flabel{kind: lObj, sym: t, node: site})
	case tmpl:
		return s.label(flabel{kind: lObj, sym: t, node: -3})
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

func (s *flowSolver) site(args, results []int32, name int32, refl bool, caller loader.Sym) int32 {
	c := int32(len(s.calls))
	s.calls = append(s.calls, fcall{args: args, results: results, name: name, refl: refl, caller: caller})
	return c
}

// copyElems copies the elements of the containers at src into those at
// dst; et names their type, or is -1 if it is not known.
func (s *flowSolver) copyElems(dst, src, et int32) {
	h := int32(len(s.copyHubs))
	s.copyHubs = append(s.copyHubs, copyHub{mid: map[int32]int32{}, src: s.newNode(), dst: s.newNode(), et: et})
	s.edge(s.copyHubs[h].src, s.copyHubs[h].dst)
	s.addCons(dst, fcons{kind: cCopyFrom, a: h})
	s.addCons(src, fcons{kind: cCopyTo, a: h})
}

// A copyHub is where a copy's elements meet, so that each container on
// either side has one edge rather than one for each on the other: a node
// for the elements of each type name, src for those of the source
// containers whose element type is not known, and dst for the destination
// containers whose element type is not known. src flows into every
// destination's elements and into dst, and every type's node into dst.
type copyHub struct {
	mid      map[int32]int32
	src, dst int32
	et       int32 // the name of the elements' type, -1 if not known
	toR      bool  // some destination is what R holds
}

// copyToR makes hub h copy into the containers R holds: each type's
// elements into those whose elements have that type, as code stores
// through what reflection gives.
func (s *flowSolver) copyToR(h int32) {
	hub := &s.copyHubs[h]
	if hub.toR {
		return
	}
	hub.toR = true
	s.edge(hub.src, s.rsNode(flowsum.PartElem, hub.et))
	for t, m := range hub.mid {
		s.edge(m, s.rsNode(flowsum.PartElem, t))
	}
}

// copyMid returns the node of hub h for elements of the type named t.
func (s *flowSolver) copyMid(h, t int32) int32 {
	hub := &s.copyHubs[h]
	m, ok := hub.mid[t]
	if !ok {
		m = s.newNode()
		hub.mid[t] = m
		s.edge(m, hub.dst)
		if hub.toR {
			s.edge(m, s.rsNode(flowsum.PartElem, t))
		}
	}
	return m
}

// copyLabel handles label l of a copy's destination (dst) or source
// container.
func (s *flowSolver) copyLabel(h, l int32, dst bool) {
	hub := s.copyHubs[h]
	lab := s.labels[l]
	switch lab.kind {
	case lObj:
		t := s.partName(lab.sym, flowsum.PartElem)
		if t == noPart {
			return
		}
		p := s.part(l, flowsum.PartElem)
		switch {
		case !dst && t < 0:
			s.edge(p, hub.src)
		case !dst:
			s.edge(p, s.copyMid(h, t))
		case t < 0:
			s.edge(hub.dst, p)
		default:
			s.edge(s.copyMid(h, t), p)
			s.edge(hub.src, p)
		}
	case lTop:
		if dst {
			// Copied into any container, the elements escape.
			s.edge(hub.dst, s.R)
		} else {
			s.addLabel(hub.src, l)
		}
	}
}

// call binds call site c to fn now if fn is reachable, else when it
// becomes reachable.
func (s *flowSolver) call(c int32, fn loader.Sym, recv int32) {
	if s.edgeTo > 0 {
		s.edgeAt = fmt.Sprintf("call in %s of %s", s.ldr.SymName(s.calls[c].caller), s.ldr.SymName(fn))
	}
	if !s.calls[c].refl && s.reflFn(fn) {
		if f := s.fn(fn); f != nil && !s.calls[c].static && !fits(&s.calls[c], f, recv) {
			return
		}
		s.reflCall(c, fn, recv)
		return
	}
	if !s.ldr.AttrReachable(fn) {
		s.wait(flowLater{c: c, fn: fn, recv: recv})
		return
	}
	s.bind(c, fn, recv, 0)
}

// fits reports whether the args and results of call match those of f,
// with recv, if not -1, as its first param. A dynamic call reaches only
// the funcs it fits.
func fits(call *fcall, f *flowFunc, recv int32) bool {
	off := 0
	if recv >= 0 {
		off = 1
	}
	return off+len(call.args) == f.sum.NParam-f.sum.NResult && len(call.results) == f.sum.NResult
}

func (s *flowSolver) wait(w flowLater) {
	if !s.waiting[w] {
		s.waiting[w] = true
		s.later = append(s.later, w)
	}
}

// update loads the summaries of the functions that became reachable
// since the last update, binds the calls that were waiting for them, and
// solves. The init functions are loaded whether reachable or not: one
// that static initialization emptied has the summary of the assignments
// that became data.
func (s *flowSolver) update() {
	ldr := s.ldr
	for fn := loader.Sym(1); fn < loader.Sym(ldr.NSym()); fn++ {
		if _, ok := s.funcs[fn]; !ok && ldr.SymType(fn).IsText() && (ldr.AttrReachable(fn) || isInitFunc(ldr.SymName(fn))) {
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
		case w.vc > 0:
			s.valCallFn(s.valCalls[w.vc-1], w.fn, w.recv)
		case w.c < 0:
			s.bindR(w.fn, w.recv, w.obs)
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
		tc := tmplCall{callee: fn, site: -1, args: args}
		s.tmplCalls = append(s.tmplCalls, tc)
		s.tmplCall(tc)
	}
	if s.mapsCopy(fn) && len(call.args) == 3 {
		s.copyMap(call.args[1], call.args[2])
		return
	}
	f := s.fn(fn)
	if f == nil {
		s.stats.nosum++
		if name := s.ldr.SymName(fn); len(s.nosums) < 100 && !slices.Contains(s.nosums, name) {
			s.nosums = append(s.nosums, name)
		}
		s.unknownCall(c, s.topAt(fn, -1))
		if !readOnlyAsm(s.ldr.SymName(fn)) {
			s.unknownWrites(c, fn, s.topAt(fn, -1))
		}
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
		s.unknownWrites(c, fn, s.topAt(fn, -1))
		return
	}
	s.wake(f)
	if recv >= 0 && f.used[0] {
		s.edge(recv, f.base)
		if f.byref[0] {
			// A receiver from an interface or a Value is its box.
			s.addCons(recv, fcons{kind: cUnbox, a: f.base})
		}
	}
	for i, a := range call.args {
		if a < 0 || !f.used[off+i] {
			continue
		}
		p := f.base + int32(off+i)
		switch {
		case s.printArgs(fn, off+i):
			s.printCall(a)
		case s.jsonDecode(fn, off+i):
			s.jsonBind(a, p, f.byref[off+i], s.jsonNumber(fn, call.caller))
		case f.byref[off+i]:
			s.union(a, p)
		default:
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

// mapsCopy reports whether fn is an instance of maps.Copy. Its instances
// of a shape are one function, which would give the maps every call
// copies to what all copy from.
func (s *flowSolver) mapsCopy(fn loader.Sym) bool {
	r, ok := s.copyFns[fn]
	if !ok {
		r = strings.HasPrefix(s.ldr.SymName(fn), "maps.Copy[")
		s.copyFns[fn] = r
	}
	return r
}

// readOnlyAsm reports whether name is a function without a summary that
// writes nothing through its args: those of the assembly that compare and
// search memory, and the runtime's that switch stacks to call a func.
func readOnlyAsm(name string) bool {
	switch name {
	case "runtime.cmpstring", "runtime.memequal", "runtime.memequal_varlen", "runtime.mcall", "runtime.switchToCrashStack0":
		return true
	}
	return strings.HasPrefix(name, "internal/bytealg.")
}

// unknownWrites models what the call at c of a function without a
// summary writes: it can write anything through its args. A call of an
// unknown func value calls a func that reflection holds, whose summary
// it binds.
func (s *flowSolver) unknownWrites(c int32, fn loader.Sym, top int32) {
	if s.wCalls[c] {
		return
	}
	s.wCalls[c] = true
	call := s.calls[c]
	w := s.wsetFor(fn)
	for _, a := range call.args {
		if a >= 0 {
			s.edge(a, w.w)
			// And into what what a box points to holds.
			s.addCons(a, fcons{kind: cUnbox, a: w.w})
			s.writers = append(s.writers, [2]int32{a, -1 - top})
		}
	}
	if len(call.args) > 0 {
		s.addLabel(w.c, top)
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

// assertR returns the label of what passes an assertion to the type t,
// not a func, string or scalar type, from what of R label l is: what of R
// passes an assertion to t if t is an interface with methods, or else l.
func (s *flowSolver) assertR(l int32, t loader.Sym) int32 {
	if s.kind(t) != abi.Interface || len(s.imethods(t)) == 0 {
		return l
	}
	n := len(s.labels)
	ra := s.label(flabel{kind: lRA, sym: t})
	if int(ra) == n {
		s.raLabels = append(s.raLabels, ra)
	}
	return ra
}

// typedLoad returns the label of what of R a load from R's containers
// of the type named name gives: typedRl of the type.
func (s *flowSolver) typedLoad(name int32) int32 {
	if name < 0 {
		return s.rl
	}
	t, ok := s.nameTypes[name]
	if !ok {
		t = s.ldr.Lookup("type:"+s.nameStr[name], 0)
		s.nameTypes[name] = t
	}
	return s.typedRl(t)
}

// typedRl returns the label of what of R a value of type t can be, or -1
// for nothing: any string for a string, nothing for a scalar, what passes
// an assertion to an interface or R's values of any other type; R's label
// for a func or a type that is not known.
func (s *flowSolver) typedRl(t loader.Sym) int32 {
	if t == 0 {
		return s.rl
	}
	switch k := s.kind(t); {
	case k == abi.String:
		return s.topStr
	case scalarKind(k):
		return -1
	case k == abi.Interface:
		return s.assertR(s.rl, t)
	case k == abi.Invalid || s.funcKind(t):
		return s.rl
	}
	return s.typedR(t)
}

// subR applies constraint ci to what of R passes an assertion to type t.
func (s *flowSolver) subR(ci int32, t loader.Sym) {
	if s.onR[ci] || s.onRA[[2]int32{ci, int32(t)}] {
		return
	}
	s.onRA[[2]int32{ci, int32(t)}] = true
	if _, ok := s.rsubs[t]; !ok {
		s.rsubT = append(s.rsubT, t)
	}
	s.rsubs[t] = append(s.rsubs[t], ci)
	r := s.find(s.R)
	for _, l := range s.processed(r) {
		if s.asserts(t, l) {
			s.apply(r, ci, l)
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
	if s.origins != nil {
		prev := s.applyAt
		s.applyAt = n
		defer func() { s.applyAt = prev }()
	}
	c := s.cons[ci]
	if c.kind >= cKeyStore {
		s.keyApply(ci, c, l)
		return
	}
	if l == s.rl || s.labels[l].kind == lRA {
		if t := s.labels[l].sym; l != s.rl && s.kind(t) != abi.Interface {
			// R's values of a type: each of R's of it.
			s.subR(ci, t)
			return
		}
		// The parts of the containers in R and what passes an assertion
		// from R are in R: what they hold is R's.
		switch c.kind {
		case cAssert:
			switch t := loader.Sym(c.b); {
			case s.kind(t) == abi.String:
				s.addLabel(c.a, s.topStr)
				return
			case scalarKind(s.kind(t)):
				return
			case t != 0 && s.kind(t) != abi.Interface && !s.funcKind(t):
				// What of R has type t: R's values of it.
				if l == s.rl || s.hasMethods(t, s.labels[l].sym) {
					s.subR(ci, t)
				}
				return
			case !s.funcKind(t):
				s.addLabel(c.a, s.assertR(l, t))
				return
			}
			// What passes an assertion to a func type: the funcs of R
			// of its signature, below.
		case cLoad, cLoadK:
			// Of R's values, those of the type of what is loaded.
			if l := s.typedLoad(c.t); l >= 0 {
				s.addLabel(c.a, l)
			}
			return
		case cReflAssert:
			s.addLabel(c.a, s.rl)
			return
		case cIface:
			s.addLabel(s.ifaceReads[c.a].c, s.rl)
			return
		case cStore, cStoreK:
			s.edge(c.a, s.rsNode(c.b, c.t))
			return
		case cAlias:
			s.joinR(c.a)
			s.edge(c.a, s.rsNode(c.b, c.t))
			return
		case cDeref:
			return
		case cStr:
			s.addLabel(c.a, s.topStr)
			return
		case cAssertDyn:
			s.edge(c.b, c.a)
			s.addCons(c.b, fcons{kind: cUnbox, a: c.a})
			return
		case cUnbox:
			// R holds what its boxes point to.
			return
		case cWrite:
			s.writeLabel(s.wsets[c.a], c.b, l)
			return
		case cCallSlice:
			s.sliceWhy = [2]int32{n, l}
			s.sliceCall(0)
			return
		case cMethName:
			s.methAnyName(s.methCalls[c.a])
			return
		case cMethOf:
			s.methAnyType(s.methCalls[c.a])
			return
		case cTmpl:
			// What templates see of R the closure of what they can see
			// bounds.
			return
		case cPrint:
			s.addLabel(s.pm.Pf, l)
			return
		case cTmplSet:
			s.tmplSetLabel(c, l)
			return
		case cJSONOut, cJSONIn:
			s.jsonOutLabel(c, l)
			return
		case cCopyFrom:
			if l == s.rl {
				s.copyToR(c.a)
				return
			}
		case cCopyTo:
			if l == s.rl {
				// Copied from what R holds, they are R's.
				s.addLabel(s.copyHubs[c.a].src, s.rl)
				return
			}
		}
		if l != s.rl {
			s.subR(ci, s.labels[l].sym)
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
	case cLoad, cLoadK:
		switch lab.kind {
		case lObj:
			if c.kind == cLoadK && s.keyable(l) {
				break
			}
			if s.partFits(l, c.b, c.t) {
				s.edge(s.part(l, int(c.b)), c.a)
			}
		case lTop:
			s.addLabel(c.a, l)
		}
	case cStore, cStoreK:
		switch lab.kind {
		case lObj:
			if c.kind == cStoreK && s.keyable(l) {
				break
			}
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
		s.copyLabel(c.a, l, c.kind == cCopyFrom)
	case cCallIface:
		call := s.calls[c.a]
		switch lab.kind {
		case lType:
			// A Type's methods take the Type, which holds its
			// descriptors: the methods called are those of the
			// descriptor type, whichever type it describes.
			recv := c.b
			if lab.sym == s.rtypes[0] || lab.sym == s.rtypes[1] {
				k := [2]int32{ci, int32(lab.sym)}
				if s.rtCalls[k] {
					break
				}
				if s.rtCalls == nil {
					s.rtCalls = map[[2]int32]bool{}
				}
				s.rtCalls[k] = true
			} else {
				recv = s.dataOf(c.b)
			}
			for _, m := range s.methodsOf(lab.sym) {
				if m.name == call.name && m.ifn != 0 {
					s.call(c.a, m.ifn, recv)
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
		case lMade:
			s.madeCall(c.a, s.valCalls[lab.node])
		case lIter:
			// An iterator takes the yield func and gives nothing.
			if call := s.calls[c.a]; len(call.args) == 1 && call.args[0] >= 0 && len(call.results) == 0 {
				s.iterCall(call.args[0], s.valCalls[lab.node])
			}
		case lIMethod:
			key := [2]int32{c.a, l}
			if _, ok := s.derived[key]; !ok {
				call := s.calls[c.a]
				d := s.site(call.args, call.results, lab.name, call.refl, call.caller)
				s.derived[key] = d
				s.addCons(lab.node, fcons{kind: cCallIface, a: d, b: lab.node})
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
				s.addLabel(c.a, s.topAt(lab.sym, -2-c.b))
			}
		case lTop:
			s.addLabel(c.a, l)
		}
	case cAssertDyn:
		switch lab.kind {
		case lType:
			s.addCons(c.b, fcons{kind: cAssert, a: c.a, b: int32(lab.sym)})
		case lTop:
			s.edge(c.b, c.a)
			s.addCons(c.b, fcons{kind: cUnbox, a: c.a})
		}
	case cUnbox:
		if lab.kind == lBox {
			s.edge(lab.node, c.a)
		}
	case cAssert:
		switch t := loader.Sym(c.b); {
		case s.kind(t) == abi.String:
			// A string holds strings.
			switch lab.kind {
			case lStr, lTopStr:
				s.addLabel(c.a, l)
			case lTop:
				s.addLabel(c.a, s.topStr)
			}
		case scalarKind(s.kind(t)):
		case s.asserts(t, l):
			s.addLabel(c.a, l)
			if lab.kind == lBox && (t == 0 || s.byref(t)) {
				// A value that stands for what it points to.
				s.edge(lab.node, c.a)
			}
		}
	case cDeref:
		if l == s.derefL {
			s.addLabel(c.a, s.deepL)
		}
	case cStr:
		// A string holds strings: what any value means in it is any string.
		switch lab.kind {
		case lStr, lTopStr:
			s.addLabel(c.a, l)
		case lTop:
			s.addLabel(c.a, s.topStr)
		}
	case cWrite:
		s.writeLabel(s.wsets[c.a], c.b, l)
	case cIface:
		s.ifaceLabel(s.ifaceReads[c.a], l)
	case cDesc:
		s.descLabel(c, l)
	case cValCall:
		s.valCallLabel(s.valCalls[c.a], c, l)
	case cMethOf:
		s.methType(s.methCalls[c.a], l)
	case cTmpl:
		s.tmplLabel(s.tm.sets[c.a], l)
	case cPrint:
		s.printLabel(l)
	case cTmplSet:
		s.tmplSetLabel(c, l)
	case cJSONOut, cJSONIn:
		s.jsonOutLabel(c, l)
	case cMethName:
		switch lab.kind {
		case lStr:
			s.methName(s.methCalls[c.a], lab.name)
		case lTopStr, lTop:
			s.methAnyName(s.methCalls[c.a])
		}
	case cReflAssert:
		switch lab.kind {
		case lDict:
			// The dictionary's name has the type argument.
			name := s.ldr.SymName(lab.sym)
			var t loader.Sym
			if i := strings.Index(name, ".TypeAssert["); i >= 0 && strings.HasSuffix(name, "]") {
				t = s.ldr.Lookup("type:"+name[i+len(".TypeAssert["):len(name)-1], 0)
			}
			if t != 0 {
				s.addCons(c.b, fcons{kind: cAssert, a: c.a, b: int32(t)})
			} else {
				s.addLabel(c.a, s.rl)
			}
		case lTop:
			s.addLabel(c.a, s.rl)
		}
	case cCallSlice:
		switch lab.kind {
		case lFunc, lMethod:
			s.sliceCall(lab.sym)
		case lIMethod, lTop, lMade, lIter:
			s.sliceWhy = [2]int32{n, l}
			s.sliceCall(0)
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
				if s.holds[w] != s.holds[v] || s.holds[w] == holdCont && (s.hsig[w] != s.hsig[v] || s.hcanon[w] != s.hcanon[v]) {
					// Nodes that hold different labels are not one.
					continue
				}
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

// tick reports progress every 30 seconds, with -flowsolve or -v, and
// stops the solve at the deadline.
func (s *flowSolver) tick() {
	if s.start.IsZero() {
		return
	}
	now := time.Now()
	if now.After(s.report) && (*flagFlowSolve > 0 || s.ctxt.Debugvlog != 0) {
		var ms runtime.MemStats
		runtime.ReadMemStats(&ms)
		fmt.Printf("flowsolve: after %v: %d nodes, %d labels, %d pts, %d constraints, %d bindings, %d to do, heap %d MB\n",
			now.Sub(s.start).Round(time.Second), len(s.parent), len(s.labels), s.npts, len(s.cons), len(s.bound), len(s.work), ms.HeapAlloc>>20)
		s.report = now.Add(30 * time.Second)
		if flowDebug["top"] != "" {
			s.reportBig()
		}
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
	for len(s.work) > 0 || len(s.pending) > 0 || len(s.keyQ) > 0 {
		if s.stop {
			s.work = nil
			s.pending = nil
			s.keyQ = nil
			return
		}
		if len(s.keyQ) > 0 {
			o := s.keyQ[len(s.keyQ)-1]
			s.keyQ = s.keyQ[:len(s.keyQ)-1]
			s.keyFlush(o)
			continue
		}
		if s.nedges >= s.collapseAt && flowDebug["nocollapse"] == "" {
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
			if s.sets[n] != nil {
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
			if n == s.O {
				s.obsLabel(l)
			}
			if n == s.R {
				s.reflLabel(l)
				for _, t := range s.rsubT {
					if s.asserts(t, l) {
						for _, ci := range s.rsubs[t] {
							s.apply(n, ci, l)
						}
					}
				}
			}
			for j := 0; j < len(s.adj[n]); j++ {
				if a := s.adj[n][j]; a >= 0 {
					s.passLabel(a, l)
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
	s.siteObjs = true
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
	// As deadcode does, let reflection call the methods the texts look up,
	// and all of those of the types the sets whose texts are not known see,
	// until they stop growing.
	for !s.stop {
		tr := s.templates()
		if tr.dynamic != "" {
			break
		}
		var add []string
		for n := range tr.names {
			if id, ok := s.names[n]; !ok || !s.reflNames[id] {
				add = append(add, n)
			}
		}
		var addT []loader.Sym
		for _, t := range tr.types {
			if !s.reflAll[t] {
				addT = append(addT, t)
			}
		}
		more := s.tmplAll(tr.setTypes)
		if s.tm != nil && s.tmplUnset() {
			more = true
		}
		if len(add) == 0 && len(addT) == 0 && !more {
			break
		}
		slices.Sort(add)
		s.reflectNames(add)
		s.reflectTypes(addT)
		s.solve()
	}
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
	var byKind [nKinds]int
	var labelsByKind [nKinds]int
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
	allR, allN, allRl, allTop := len(s.wRwhy), 0, false, false
	if s.wR != nil {
		c := s.find(s.wR.c)
		allN, allRl = int(s.cnt[c]), s.has(c, s.rl)
		for _, l := range s.labelsOf(c) {
			if s.labels[l].kind == lTop {
				allTop = true
			}
		}
	}
	fmt.Printf("flowsolve: %d funcs, %d nodes, %d labels, %d edges, %d constraints, %d calls, %d bindings, %d pts, %d unions, %d in cycles, %d no summary, %d mismatched, %d unknown calls, R %d labels, %d wsets, %d write all R holds given %d labels (R: %v, top: %v), %v, heap %d MB\n",
		nfn, len(s.parent), len(s.labels), edges, cons, len(s.calls), len(s.bound), sumPts, s.stats.unions, s.stats.cycles, s.stats.nosum, s.stats.mismatch, len(s.topCalls), s.cnt[s.find(s.R)], len(s.wsets), allR, allN, allRl, allTop, time.Since(start).Round(time.Millisecond), ms.HeapAlloc>>20)
	if s.edgeBy != nil {
		keys := slices.Collect(maps.Keys(s.edgeBy))
		sort.Slice(keys, func(i, j int) bool { return s.edgeBy[keys[i]] > s.edgeBy[keys[j]] })
		for i, k := range keys {
			if i == 25 {
				break
			}
			fmt.Printf("flowsolve: edges by %s: %d\n", k, s.edgeBy[k])
		}
	}
	if *flagFlowWhy && (allRl || allTop) {
		name := s.namer()
		for _, y := range s.wRwhy {
			w := s.wsets[y[0]]
			fn := "reflection"
			if w.fn != 0 {
				fn = s.ldr.SymName(w.fn)
			}
			fmt.Printf("flowsolve: %s writes all R holds: %s through: %s\n", fn, s.describe(y[2]), s.labelPath(y[1], y[2]))
		}
		c := s.find(s.wR.c)
		var tops []int32
		for _, l := range s.labelsOf(c) {
			if k := s.labels[l].kind; k == lTop || k == lR {
				tops = append(tops, l)
			}
		}
		for _, l := range tops {
			var from []string
			for _, w := range s.wsets {
				if w != s.wR && w.all && s.has(s.find(w.c), l) {
					fn := "reflection"
					if w.fn != 0 {
						fn = s.ldr.SymName(w.fn)
					}
					from = append(from, fn+" given "+s.labelPath(w.c, l))
				}
			}
			fmt.Printf("flowsolve: what writes all R holds is given %s by: %s\n", s.describe(l), strings.Join(from, "; "))
			if s.origins != nil {
				fmt.Printf("flowsolve: %s comes to what writes all R holds from: %s\n", s.describe(l), s.labelOrigins(s.wR.c, l))
			}
		}
		if s.callSlice && s.sliceWhy[1] != 0 {
			fmt.Printf("flowsolve: CallSlice can call any func R holds, given %s through: %s\n", s.describe(s.sliceWhy[1]), s.labelPath(s.sliceWhy[0], s.sliceWhy[1]))
		}
		for _, rs := range append(slices.Collect(maps.Values(s.rsTyped)), s.Rs) {
			if s.has(s.find(rs), s.rl) {
				fmt.Printf("flowsolve: R reaches Rs through: %s\n", s.rlPath(rs))
			}
		}
		if want := flowDebug["members"]; want != "" {
			if want == "@big" {
				size := map[int32]int{}
				big := int32(0)
				for v := range s.parent {
					r := s.find(int32(v))
					if size[r]++; size[r] > size[big] {
						big = r
					}
				}
				want = name(big)
			}
			byFn := map[string]int{}
			total := 0
			for v := range s.parent {
				r := s.find(int32(v))
				if name(r) != want {
					continue
				}
				total++
				m := name(int32(v))
				if i := strings.LastIndex(m, " n"); i > 0 {
					m = m[:i]
				}
				byFn[m]++
			}
			keys := slices.Sorted(maps.Keys(byFn))
			sort.SliceStable(keys, func(i, j int) bool { return byFn[keys[i]] > byFn[keys[j]] })
			var out []string
			for i, k := range keys {
				if i == 80 {
					break
				}
				out = append(out, fmt.Sprintf("%s x%d", k, byFn[k]))
			}
			fmt.Printf("flowsolve: %s has %d members in %d places: %s\n", want, total, len(byFn), strings.Join(out, "; "))
			for v := range s.adj {
				if s.find(int32(v)) != int32(v) || name(int32(v)) != want {
					continue
				}
				kinds := map[uint8]int{}
				var objs []string
				for _, l := range s.labelsOf(int32(v)) {
					lab := s.labels[l]
					kinds[uint8(lab.kind)]++
					if lab.kind == lObj && len(objs) < 60 {
						objs = append(objs, fmt.Sprintf("%s@%s", s.ldr.SymName(lab.sym), name(lab.node)))
					}
				}
				fmt.Printf("flowsolve: %s holds labels by kind %v; objects: %s\n", want, kinds, strings.Join(objs, "; "))
				var first [][2]int32
				for k := range s.originSeq {
					if s.find(k[0]) == int32(v) {
						first = append(first, k)
					}
				}
				sort.Slice(first, func(i, j int) bool { return s.originSeq[first[i]] < s.originSeq[first[j]] })
				var fo []string
				for i, k := range first {
					if i == 25 {
						break
					}
					lab := s.labels[k[1]]
					fo = append(fo, fmt.Sprintf("#%d %d %s@%d to %s by %s", s.originSeq[k], lab.kind, s.ldr.SymName(lab.sym), lab.node, name(k[0]), s.origins[k]))
				}
				fmt.Printf("flowsolve: %s first gets R or top: %s\n", want, strings.Join(fo, "; "))
			}
		}
		if want := flowDebug["node"]; want != "" {
			for v := range s.adj {
				if s.find(int32(v)) != int32(v) || name(int32(v)) != want {
					continue
				}
				for _, l := range s.labelsOf(int32(v)) {
					lab := s.labels[l]
					sym := ""
					if lab.sym > 0 {
						sym = s.ldr.SymName(lab.sym)
					}
					ln := fmt.Sprintf("%d %s@%d", lab.kind, sym, lab.node)
					if strings.Contains(ln, flowDebug["lab"]) {
						fmt.Printf("flowsolve: label %s reaches %s through: %s\n", ln, want, s.labelPath(int32(v), l))
						if s.origins != nil {
							fmt.Printf("flowsolve: label %s comes to %s from: %s\n", ln, want, s.labelOrigins(int32(v), l))
						}
					}
				}
			}
		}
	}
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
		switch f := s.funcs[lab.sym]; {
		case f != nil && lab.node >= 0:
			w += ": " + f.sum.Format(f.sum.Ops[lab.node], func(int64) string { return "sym" })
		case lab.node <= -2:
			slot := -2 - lab.node
			w = fmt.Sprintf("slot %d of %s (%s)", slot, w, s.ldr.SymName(s.dictRel[lab.sym][slot*int32(s.ctxt.Arch.PtrSize)]))
		default:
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
// revGraph returns the solved graph's reverse edges between roots, and a
// namer, for the diagnostics.
func (s *flowSolver) revGraph() (map[int32][]int32, func(int32) string) {
	if s.rev == nil {
		s.rev = map[int32][]int32{}
		for v := range s.adj {
			if s.find(int32(v)) != int32(v) {
				continue
			}
			for _, a := range s.adj[v] {
				if a >= 0 {
					s.rev[s.find(a)] = append(s.rev[s.find(a)], int32(v))
				}
			}
		}
		s.revName = s.namer()
	}
	return s.rev, s.revName
}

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
	special := map[int32]string{s.R: "R", s.O: "O", s.panics: "panics", s.Rs: "Rs"}
	if s.pm != nil {
		special[s.pm.P] = "print P"
	}
	if m := s.tm; m != nil {
		special[m.E], special[m.W] = "template E", "template W"
		for _, st := range m.sets {
			special[st.T], special[st.F] = fmt.Sprintf("template T %d", st.i), fmt.Sprintf("template F %d", st.i)
		}
	}
	for k, n := range s.rsTyped {
		special[n] = fmt.Sprintf("Rs part %d of %s", k[0], s.nameStr[k[1]])
	}
	for _, w := range s.wsets {
		fn := "wR"
		if w.fn != 0 {
			fn = "wset " + s.ldr.SymName(w.fn)
		}
		special[w.w], special[w.deep], special[w.c] = fn+" w", fn+" deep", fn+" c"
		if w.rv >= 0 {
			special[w.rv] = fn + " rv"
		}
	}
	for k, n := range s.fields {
		special[n] = fmt.Sprintf("field %s.%d", s.nameStr[k[0]], k[1])
	}
	for g, n := range s.globals {
		special[n] = "global " + s.ldr.SymName(g)
	}
	partOf := map[int32]int32{}
	for l, p := range s.parts {
		if p >= 0 {
			for k := int32(0); k < 3; k++ {
				partOf[p+k] = int32(l)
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
		if l, ok := partOf[v]; ok {
			lab := s.labels[l]
			site := fmt.Sprint(lab.node)
			if lab.node >= 0 {
				site = name(lab.node)
			}
			return fmt.Sprintf("part %d of obj %s@%s", v-s.parts[l], s.ldr.SymName(lab.sym), site)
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
	if flowDebug["top"] != "" {
		// Whose the roots with over 4096 labels are: by function, or by the
		// kind of node.
		by := map[string]int{}
		for _, r := range roots {
			if s.cnt[r] <= 4096 {
				break
			}
			nm := name(r)
			switch {
			case strings.HasPrefix(nm, "field "):
				nm = "fields"
			case strings.HasPrefix(nm, "part "):
				if i := strings.Index(nm, " of obj "); i >= 0 {
					nm = "part of " + nm[i+len(" of obj "):]
					if j := strings.IndexByte(nm, '@'); j >= 0 {
						nm = nm[:j]
					}
				}
			case strings.LastIndex(nm, " n") > 0:
				nm = nm[:strings.LastIndex(nm, " n")]
			}
			by[nm]++
		}
		var ks []string
		for k := range by {
			ks = append(ks, k)
		}
		sort.Slice(ks, func(i, j int) bool { return by[ks[i]] > by[ks[j]] })
		for _, k := range ks[:min(len(ks), 25)] {
			fmt.Printf("flowsolve: big roots of %s: %d\n", k, by[k])
		}
		fmt.Printf("flowsolve: big roots of %d owners\n", len(ks))
		if flowDebug["tracebig"] != "" && !s.tracedBig && len(ks) > 1000 {
			// How a node of a function that is big got its first type.
			for _, r := range roots[:min(len(roots), 5000)] {
				nm := name(r)
				i := strings.LastIndex(nm, " n")
				if i < 0 || strings.HasPrefix(nm, "part ") || strings.HasPrefix(nm, "wset ") || strings.HasPrefix(nm, "field ") {
					continue
				}
				if pkg := symPkg(nm[:i]); pkg == "fmt" || pkg == "errors" || isTmplPkg(pkg) || strings.HasPrefix(pkg, "internal/") {
					continue
				}
				s.tracedBig = true
				fmt.Printf("flowtrace: tracing %s\n", nm)
				s.trace(fmt.Sprintf("#%d@type", r))
				break
			}
		}
	}
	for _, r := range roots[:min(len(roots), 15)] {
		var k [nKinds]int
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
	case lDerived:
		return "derived"
	case lDeref:
		return "deref"
	case lDeep:
		return "deep"
	case lNew:
		return "new"
	case lRA:
		return "R as " + name
	case lOpaque:
		return "opaque"
	case lMade:
		return fmt.Sprintf("made %d", lab.node)
	case lIter:
		return fmt.Sprintf("iter %d", lab.node)
	}
	return "R"
}

// trace prints how a label of the node spec, "func:node@label", got
// there: the chains of edges from where it entered, through nodes that
// all hold it. The label is the first whose description contains the
// text after @, the container or box made at node "@func:node", or the
// first type. With "func:node/part@label", it traces that part of the
// first container the node holds; "R@label" traces R, and "P@label" what
// fmt prints, as E and W the template model's errors.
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
	if n, err := strconv.Atoi(strings.TrimPrefix(spec, "#")); err == nil && spec[0] == '#' {
		r = s.find(int32(n))
	} else if spec == "P" && s.pm != nil {
		r = s.find(s.pm.P)
	} else if m := s.tm; m != nil && len(spec) == 1 && strings.Contains("EW", spec) {
		r = s.find(map[string]int32{"E": m.E, "W": m.W}[spec])
	} else if spec != "R" {
		n, ok := s.traceNode(spec)
		if !ok {
			return
		}
		r = s.find(n)
	}
	site := int32(-1)
	if at, ok := strings.CutPrefix(want, "@"); ok {
		if site, ok = s.traceNode(at); !ok {
			return
		}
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
		if want == "R" && x != s.rl {
			continue
		}
		lab := s.labels[x]
		if site >= 0 && (lab.kind == lObj || lab.kind == lBox) && lab.node == site || site < 0 && (want == "" && lab.kind == lType || want != "" && strings.Contains(s.describe(x), want)) {
			l = x
			break
		}
	}
	if l < 0 {
		fmt.Printf("flowtrace: %s holds no such label\n", spec)
		return
	}
	fmt.Printf("flowtrace: %s holds %s, %d labels\n", spec, s.describe(l), s.cnt[r])
	if s.origins != nil {
		fmt.Printf("flowtrace: first through: %s\n", s.labelPath(r, l))
		fmt.Printf("flowtrace: origins: %s\n", s.labelOrigins(r, l))
	}
	name := s.namer()
	if s.wR != nil && s.has(s.find(s.wR.c), l) {
		for _, w := range s.wsets {
			if w != s.wR && w.all && s.has(s.find(w.c), l) {
				fn := "reflection"
				if w.fn != 0 {
					fn = s.ldr.SymName(w.fn)
				}
				fmt.Printf("flowtrace: what writes all R holds is given it by %s: #%d %s\n", fn, s.find(w.c), name(w.c))
			}
		}
	}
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

// originLabel reports whether l is a container or box made at the node
// -flowdebug=originnode names, or the type -flowdebug=origintype does.
func (s *flowSolver) originLabel(l int32) bool {
	lab := s.labels[l]
	if lab.kind == lType {
		return s.originType != 0 && lab.sym == s.originType
	}
	return s.originNode >= 0 && lab.node == s.originNode && (lab.kind == lObj || lab.kind == lBox)
}

// traceNode returns the node "func:n" names.
func (s *flowSolver) traceNode(spec string) (int32, bool) {
	i := strings.LastIndexByte(spec, ':')
	k, err := strconv.Atoi(spec[i+1:])
	var f *flowFunc
	if i > 0 && err == nil {
		f = s.funcs[s.ldr.Lookup(spec[:i], abiInternalVer)]
		for fn, g := range s.funcs {
			if f == nil && g != nil && s.ldr.SymName(fn) == spec[:i] {
				f = g
			}
		}
	}
	if f == nil || k < 0 || k >= f.sum.NNodes {
		fmt.Printf("flowtrace: no node %s\n", spec)
		return 0, false
	}
	return f.base + f.subst[k], true
}

func isInitFunc(name string) bool {
	i := strings.LastIndex(name, ".init")
	if i < 0 {
		return false
	}
	// The compiler's init.part.N functions are parts of a package's init.
	rest := strings.TrimPrefix(name[i+len(".init"):], ".part")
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

// anyWhy says, for a report, why a template cannot know what the node n
// holds.
func (s *flowSolver) anyWhy(n int32) string {
	switch {
	case n < 0:
		return "untracked"
	case s.isR(n):
		return "it is what reflection holds"
	}
	for _, l := range s.labelsOf(s.find(n)) {
		switch s.labels[l].kind {
		case lTop, lR, lMade, lIter, lRA:
			return "it holds " + s.describe(l)
		}
	}
	return "unknown"
}

// anyValue reports whether the root r can hold any value, or any string.
func (s *flowSolver) anyValue(r int32) bool {
	if s.has(r, s.rl) || s.has(r, s.top) || s.has(r, s.topStr) {
		return true
	}
	for _, l := range s.raLabels {
		if s.has(r, l) {
			return true
		}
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
// edge's target, or with strs where the constraints that pass a string on
// put it: an assertion's or a conversion's result, what an Interface call
// gives.
func (s *flowSolver) strTarget(a int32, strs bool) int32 {
	if a >= 0 {
		return s.find(a)
	}
	if !strs {
		return -1
	}
	switch c := s.cons[^a]; c.kind {
	case cAssert, cStr:
		return s.find(c.a)
	case cIface:
		return s.find(s.ifaceReads[c.a].c)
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
	for i, p := range cc.parts {
		if p < 0 || s.anyValue(s.find(p)) {
			f.add(d, s.topStr)
			return
		}
		var vs []string
		if i >= 64 || cc.lits>>i&1 == 0 {
			// A variable can hold the zero string, which no op writes.
			vs = append(vs, "")
		}
		for _, l := range f.pts[s.find(p)] {
			lab := s.labels[l]
			if lab.kind != lStr {
				f.add(d, s.topStr)
				return
			}
			vs = append(vs, s.nameStr[lab.name])
		}
		if cc.lo != 0 {
			vs = substrs(vs, cc.lo, cc.hi)
		}
		seen := map[string]bool{}
		var next []string
		for _, o := range out {
			for _, v := range vs {
				if w := o + v; !seen[w] {
					seen[w] = true
					next = append(next, w)
				}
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

// substrs returns the slices of vs from lo to hi; a slice out of range
// panics.
func substrs(vs []string, lo, hi int64) []string {
	var out []string
	for _, v := range vs {
		i, j := flowsum.SubstrBound(lo, len(v)), flowsum.SubstrBound(hi, len(v))
		if 0 <= i && i <= j && j <= len(v) {
			out = append(out, v[i:j])
		}
	}
	return out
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
	names, withArgs map[string]bool        // what the texts look up, and call with arguments
	types           []loader.Sym           // the types a template with unknown texts can see
	setTypes        map[int32][]loader.Sym // by set, those of the sets with unknown texts
	dynamic         string                 // why that is not known, or ""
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
			case lTop, lR, lRA:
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
	setTypes := map[int32][]loader.Sym{}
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
			setTypes[l] = ts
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
		tr.setTypes = setTypes
	}
	if s.tmplRefl != "" {
		tr.dynamic = "reflection can call " + s.tmplRefl
	}
	if s.indirect != "" {
		tr.dynamic = s.indirect
	}
	if s.tm != nil && s.tm.why != "" {
		tr.dynamic = s.tm.why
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
	// known, and s.empty if the value is always the zero value. a if the
	// evaluator can take its address.
	type tloc struct {
		t loader.Sym
		n int32
		a bool
	}
	seen := map[tloc]bool{}
	done := map[tloc]bool{} // by type and a
	via := map[tloc]tloc{}  // the value each was reached from
	var q []tloc
	var cur tloc // the value being walked
	root := map[tloc]string{}
	var src string // what the values added outside the walk come from
	put := func(t loader.Sym, n int32, a bool) {
		if t == 0 {
			return
		}
		switch {
		case !s.tmplLoc(t):
			n = -1
		case n >= 0 && n != s.empty:
			n = s.find(n)
		}
		v := tloc{t, n, a}
		if !seen[v] {
			seen[v] = true
			via[v] = cur
			if cur.t == 0 {
				root[v] = src
			}
			q = append(q, v)
		}
	}
	add := func(t loader.Sym, n int32) { put(t, n, false) }
	// path names v and the values it was reached through: all of them
	// with -flowwhy.
	maxPath := 6
	if *flagFlowWhy {
		maxPath = math.MaxInt
	}
	path := func(v tloc) string {
		var ns []string
		for ; v.t != 0 && len(ns) < maxPath; v = via[v] {
			ns = append(ns, strings.TrimPrefix(ldr.SymName(v.t), "type:"))
			if via[v].t == 0 {
				ns = append(ns, root[v])
			}
		}
		return strings.Join(ns, " from ")
	}
	// atR returns the labels at n, or false if n is not known or can hold
	// any value. With ra, n can hold what of R passes an assertion to an
	// interface type, for the caller to bound.
	atR := func(n int32, ra bool) ([]int32, bool) {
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
			if k := s.labels[l].kind; k == lTop || k == lR || k == lMade || k == lIter || k == lRA && !ra && s.kind(s.labels[l].sym) == abi.Interface {
				return nil, false
			}
		}
		return ls, true
	}
	at := func(n int32) ([]int32, bool) { return atR(n, false) }
	// dyn adds the dynamic values of the interface at node n.
	dyn := func(n int32) bool {
		ls, ok := atR(n, true)
		if !ok {
			return false
		}
		for _, l := range ls {
			// What of R passes an assertion to an interface type is of
			// the types that have its methods.
			if lab := s.labels[l]; lab.kind == lRA && s.kind(lab.sym) != abi.Interface {
				add(lab.sym, -1)
			} else if lab.kind == lRA {
				for _, u := range s.ifaceTypes() {
					if s.kind(u) != abi.Interface && s.hasMethods(u, lab.sym) {
						add(u, -1)
					}
				}
			}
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
	// parts adds the values of type e in part p of the containers at n,
	// addressable if a.
	parts := func(n int32, p int, e loader.Sym, a bool) {
		ls, ok := at(n)
		if !ok {
			put(e, -1, a)
			return
		}
		put(e, s.empty, a)
		for _, l := range ls {
			if s.labels[l].kind == lObj && s.parts[l] >= 0 {
				put(e, s.parts[l]+int32(p), a)
			}
		}
	}
	// fields adds the fields of struct type t, addressable if a.
	fields := func(t loader.Sym, a bool) {
		if s.kind(t) != abi.Struct {
			return
		}
		k := s.keyRoot(s.typeKey(t))
		for i, nf := 0, decodetypeStructFieldCount(ldr, arch, t); i < nf; i++ {
			if !exported(decodetypeStructFieldName(ldr, arch, t, i)) && !decodetypeStructFieldEmbedded(ldr, arch, t, i) {
				continue
			}
			ft := decodetypeStructFieldType(s.ctxt, arch, t, i)
			f, ok := s.fields[[2]int32{k, int32(i)}]
			switch {
			case ok:
			case s.unsafeKeys[k] || s.reflKey(k):
				f = -1
			default:
				f = s.empty // never set
			}
			put(ft, f, a)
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
			if i == 1 && o == s.errorT {
				// A non-nil error stops the execution: the template does
				// not get it.
				continue
			}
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
			case lIMethod, lMade, lIter:
				return nil
			}
		}
		return fns
	}
	for _, d := range data {
		src = "data"
		if !dyn(d) {
			return nil, "data that can be any value: " + s.anyWhy(d)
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
					if !ok || t == 0 {
						return nil, "a FuncMap func whose type is not known: " + name
					}
					src = "a FuncMap func " + name
					if why := fnType(t, []loader.Sym{lab.sym}); why != "" {
						return nil, why
					}
				case lIMethod, lTop, lR, lRA, lMade, lIter:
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
				put(s.elemOf(t), n, true)
			} else {
				put(s.elemOf(t), -1, true)
			}
		case abi.Array:
			put(s.elemOf(t), n, v.a)
		case abi.Slice:
			parts(n, flowsum.PartElem, s.elemOf(t), true)
		case abi.Chan:
			parts(n, flowsum.PartElem, s.elemOf(t), false)
		case abi.Map:
			parts(n, flowsum.PartKey, s.keyOf(t), false)
			parts(n, flowsum.PartVal, s.elemOf(t), false)
		case abi.Func:
			if why := fnType(t, funcsAt(n)); why != "" {
				return nil, why
			}
		}
		// The evaluator calls the methods of a pointer to an addressable
		// value.
		if v.a {
			if abi.TFlag(p[abi.TFlagOff(arch.PtrSize)])&abi.TFlagNamed != 0 {
				relocs := ldr.Relocs(t)
				if r := decodeReloc(ldr, t, &relocs, int32(4*arch.PtrSize+12)); r.Reloc != nil {
					add(r.Sym(), n)
				}
			}
			add(ldr.Lookup("type:*"+name, 0), n)
		}
		if done[tloc{t: t, a: v.a}] {
			continue
		}
		done[tloc{t: t, a: v.a}] = true
		if done[tloc{t: t, a: !v.a}] {
			if v.a {
				fields(t, true)
			}
			continue
		}
		types = append(types, t)
		fields(t, v.a)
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
		r = (s.kind(e) != abi.Struct || s.handle(e)) && s.tracked(e)
	case abi.Slice, abi.Array, abi.Chan:
		r = s.tracked(s.elemOf(t))
	case abi.Map:
		r = s.tracked(s.keyOf(t)) || s.tracked(s.elemOf(t))
	case abi.Struct:
		r = s.handle(t)
	}
	s.ltrack[t] = r
	return r
}

// handle reports whether t is a type the summaries track as a handle,
// whose labels are what it refers to: a reflect.Value, a reflect.MapIter
// or an internal/reflectlite.Value, or a type defined as one of the
// Values, or reflection's descriptor type, whose labels are the
// descriptors; or a wrapper of one.
func (s *flowSolver) handle(t loader.Sym) bool {
	if r, ok := s.handles[t]; ok {
		return r
	}
	r := s.valueHandle(t) || s.wrapField(t) >= 0
	s.handles[t] = r
	return r
}

func (s *flowSolver) valueHandle(t loader.Sym) bool {
	switch s.ldr.SymName(t) {
	case "type:reflect.Value", "type:reflect.MapIter", "type:internal/reflectlite.Value", "type:reflect.rtype", "type:internal/reflectlite.rtype":
		return true
	}
	ldr, arch := s.ldr, s.ctxt.Arch
	if s.kind(t) != abi.Struct || decodetypeStructFieldCount(ldr, arch, t) != 3 || !decodetypeStructFieldEmbedded(ldr, arch, t, 2) {
		return false
	}
	switch ldr.SymName(decodetypeStructFieldType(s.ctxt, arch, t, 2)) {
	case "type:reflect.flag", "type:internal/reflectlite.flag":
		return true
	}
	return false
}

// wrapField returns, as the summaries decide it, the index of the field
// of the struct type t that is a handle and t's only field with pointers,
// which makes t a wrapper of it, tracked as it is; or -1.
func (s *flowSolver) wrapField(t loader.Sym) int {
	ldr, arch := s.ldr, s.ctxt.Arch
	if s.kind(t) != abi.Struct || s.valueHandle(t) {
		return -1
	}
	switch symPkg(strings.TrimPrefix(ldr.SymName(t), "type:")) {
	case "reflect", "internal/reflectlite":
		return -1
	}
	w := -1
	for i := range decodetypeStructFieldCount(ldr, arch, t) {
		ft := decodetypeStructFieldType(s.ctxt, arch, t, i)
		if p := ldr.Data(ft); len(p) > 0 && decodetypePtrdata(arch, p) == 0 {
			continue
		}
		if w >= 0 || !s.handle(ft) {
			return -1
		}
		w = i
	}
	return w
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
// interfaces, funcs or reflect.Values, handles like interfaces, other than
// through structs, whose fields are the same nodes wherever the structs
// are.
func (s *flowSolver) tmplLoc(t loader.Sym) bool {
	if r, ok := s.locT[t]; ok {
		return r
	}
	s.locT[t] = false
	r := false
	switch s.kind(t) {
	case abi.Interface, abi.Func:
		r = true
	case abi.Struct:
		r = t == s.valueT[0] || t == s.valueT[1]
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
	// What templates hold: with executions modeled, T; else what
	// reflection observes.
	ns := []int32{s.O}
	if s.tm != nil {
		ns = ns[:0]
		for _, st := range s.tm.sets {
			ns = append(ns, st.T)
		}
	}
	var ls []int32
	for _, n := range ns {
		ls = append(ls, s.labelsOf(s.find(n))...)
	}
	for _, l := range ls {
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
// in O, as the template evaluator does for the names its texts look up.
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
	for _, l := range s.labelsOf(s.find(s.O)) {
		if lab := s.labels[l]; lab.kind == lType {
			s.reflMethods(lab.sym, add)
		}
	}
	for _, t := range s.rtypes {
		if t != 0 {
			s.reflMethods(t, add)
		}
	}
	if s.tm != nil {
		for _, st := range s.tm.sets {
			for _, t := range slices.Sorted(maps.Keys(st.types)) {
				s.tmplMethods(st, t, add, false)
				s.tmplFields(st, t, add, false)
			}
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
		if s.tm != nil {
			// The model calls them: see tmplAll.
			continue
		}
		for _, m := range s.methodsOf(t) {
			if !exported(s.nameStr[m.name]) {
				continue
			}
			for _, fn := range []loader.Sym{m.ifn, m.tfn} {
				if fn != 0 {
					s.bindR(fn, -1, false)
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
				s.bindR(fn, -1, false)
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
