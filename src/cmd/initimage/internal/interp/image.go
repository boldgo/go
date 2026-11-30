// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// Init images: the state package initializers leave, laid out as the gc
// toolchain lays out memory, for the linker to place in static data
// instead of running the initializers.

import (
	"encoding/binary"
	"fmt"
	"go/types"
	"math"
	"sort"
	"strconv"
	"strings"
	"unsafe"

	"golang.org/x/tools/go/ssa"
)

// Image is what the linker reads.
type Image struct {
	Packages []ImagePkg // whose initializers no longer run
	Syms     []ImageSym
	// Version, if set, is the runtime.Version initializers read.
	Version string `json:",omitempty"`
}

// imageVersion is the runtime.Version an initializer read, if any.
var imageVersion string

// RuntimeVersion is the runtime.Version the linker gives the program.
var RuntimeVersion string

// ImagePkg is a package whose state the image holds. Its state depends
// on the strings XVars, which the linker must not set with -X.
type ImagePkg struct {
	Path  string
	XVars []string `json:",omitempty"`
	// Inits are the package's initializers that still run at startup, by
	// their names in the package, after the image holds its state.
	Inits []string `json:",omitempty"`
}

// ImageSym is the content of a symbol: an existing global's, or a new
// object's.
type ImageSym struct {
	Name   string
	Global bool    `json:",omitempty"`
	Size   int64   // the global's size must agree
	Data   []byte  `json:",omitempty"`
	Ptrs   []int64 `json:",omitempty"` // byte offsets of pointer words, by type
	Relocs []ImageReloc
	RO     bool  `json:",omitempty"`
	Align  int64 `json:",omitempty"` // a new object's; 0 is 8
	// Closure, if set, makes the symbol a closure the linker lays out.
	Closure *ImageClosure `json:",omitempty"`
	// Pkg is the package whose state a new object is.
	Pkg string `json:",omitempty"`
	// Type is a new object's Go type, for reports of what an image holds.
	Type string `json:",omitempty"`
}

// ImageReloc is an address of Sym+Add stored at Off.
type ImageReloc struct {
	Off  int64
	Sym  string
	Add  int64  `json:",omitempty"`
	Text bool   `json:",omitempty"` // Sym is a function's code
	Kind string `json:",omitempty"`
}

type rangeKind uint8

const (
	rStruct rangeKind = iota // the fields of a struct or array value held in parent
	rSlice                   // a slice's backing array
)

type cellRange struct {
	lo, hi uintptr // addresses of the first and past the last cell
	base   unsafe.Pointer
	kind   rangeKind
	parent *value     // rStruct: the cell holding the struct or array
	t      types.Type // rStruct: the struct or array type; rSlice: the element type
	obj    *imgObj    // rSlice, after merging
	seq    int        // when the scan found it
}

type imgObj struct {
	name   string
	t      types.Type
	root   *value  // a global's or new(T)'s cell
	elems  []value // a backing array's cells
	global *ssa.Global
	emit   bool
	sym    *ImageSym
}

type imgLoc struct {
	obj *imgObj
	off int64
}

type imager struct {
	i       *interpreter
	sizes   types.Sizes
	globals map[*value]*imgObj
	ranges  []cellRange
	targets map[*value]types.Type // pointer targets and their types
	roots   map[*value]*imgObj
	locs    map[*value]imgLoc
	objs    []*imgObj
	strs    map[string]string
	fvals   map[*ssa.Function]string
	cvals   map[*closure]string
	clos    map[*closure]bool // closures scanned
	n       int
	seq     int            // things found by the scan
	tseq    map[*value]int // when the scan found each target
	errs    map[*ssa.Package][]string
	seen    map[rangeKey]int // cells scanned
	extra   []ImageSym
	emitted map[*ssa.Package]bool
	maps    map[unsafe.Pointer]*imgMap
	mapList []*imgMap
	shallow map[*ssa.Package]bool
	cur     *ssa.Package
	pkgs    []*ssa.Package
	work    func(*ssa.Package) bool
	need    map[*ssa.Package]bool // packages without initialization work the image refers to
	refs    map[*ssa.Package]map[*ssa.Package]bool
}

type rangeKey struct {
	p uintptr
	k rangeKind
}

func addr(p *value) uintptr { return uintptr(unsafe.Pointer(p)) }

// Image lays out the state of pkgs, which must all have evaluated, and
// reports what keeps each package from having an image and the packages
// without initialization work whose state the image refers to: their
// initializers are left to the compiler, which statically initializes
// their globals, but an image of them costs nothing. It also returns,
// for each package, the other packages whose allocations its state
// points to, whose images it needs.
func (c *Census) Image(pkgs []*ssa.Package, xvars map[*ssa.Package][]string) (*Image, map[*ssa.Package][]string, []*ssa.Package, map[*ssa.Package]map[*ssa.Package]bool) {
	m := &imager{
		i:       c.i,
		sizes:   c.i.sizes,
		globals: map[*value]*imgObj{},
		targets: map[*value]types.Type{},
		tseq:    map[*value]int{},
		roots:   map[*value]*imgObj{},
		locs:    map[*value]imgLoc{},
		strs:    map[string]string{},
		fvals:   map[*ssa.Function]string{},
		cvals:   map[*closure]string{},
		clos:    map[*closure]bool{},
		seen:    map[rangeKey]int{},
		errs:    map[*ssa.Package][]string{},
		shallow: map[*ssa.Package]bool{},
		maps:    map[unsafe.Pointer]*imgMap{},
		pkgs:    c.pkgs,
		work:    c.Work,
		need:    map[*ssa.Package]bool{},
		refs:    map[*ssa.Package]map[*ssa.Package]bool{},
	}
	emit := map[*ssa.Package]bool{}
	for _, p := range pkgs {
		emit[p] = true
	}
	m.emitted = emit
	for _, p := range c.pkgs {
		for _, g := range globalsOf(p) {
			if _, ok := (*c.i.globals[g]).(huge); ok {
				// Untouched: the compiler's zero value stands.
				continue
			}
			name := linkPrefix(g.Pkg.Pkg) + "." + g.Name()
			if n, ok := c.GlobalNames[g]; ok {
				name = n
			}
			// What the linker or the runtime gives a linked global is
			// not the image's to write.
			o := &imgObj{name: name, t: mustDeref(g.Type()), root: c.i.globals[g], global: g, emit: emit[p] && !c.linked[g]}
			m.globals[o.root] = o
			m.objs = append(m.objs, o)
		}
	}
	// Find everything the emitted globals reach.
	for _, o := range m.objs {
		if o.emit {
			m.cur = o.global.Pkg
			m.scanShallow(o.root, o.t)
			m.scan(*o.root, o.t)
		}
	}
	m.cur = nil
	// Merge slice windows into backing arrays; windows into arrays belong
	// to the arrays.
	sort.Slice(m.ranges, func(a, b int) bool {
		ra, rb := &m.ranges[a], &m.ranges[b]
		if ra.lo != rb.lo {
			return ra.lo < rb.lo
		}
		return ra.kind < rb.kind
	})
	var merged []cellRange
	for _, r := range m.ranges {
		if k := len(merged) - 1; k >= 0 && r.lo < merged[k].hi {
			last := &merged[k]
			switch {
			case last.kind == rStruct && r.kind == rSlice && r.hi <= last.hi:
				continue
			case last.kind == rSlice && r.kind == rSlice:
				if r.hi > last.hi {
					last.hi = r.hi
				}
				last.seq = min(last.seq, r.seq)
				continue
			}
			m.errorf("overlapping cells of %s and %s", last.t, r.t)
			continue
		}
		merged = append(merged, r)
	}
	m.ranges = merged
	// New objects: backing arrays, and pointer targets outside globals
	// and backing arrays. They are named in the order the scan found
	// them, which is the same at every build, unlike their addresses.
	type newObj struct {
		seq int
		r   *cellRange
		p   *value
	}
	var news []newObj
	for k := range m.ranges {
		if r := &m.ranges[k]; r.kind == rSlice {
			news = append(news, newObj{seq: r.seq, r: r})
		}
	}
	for p := range m.targets {
		if m.globals[p] == nil && m.rangeOf(p) == nil {
			news = append(news, newObj{seq: m.tseq[p], p: p})
		}
	}
	sort.Slice(news, func(a, b int) bool { return news[a].seq < news[b].seq })
	for _, no := range news {
		m.n++
		name := fmt.Sprintf("go:initimage.%d", m.n)
		if r := no.r; r != nil {
			n := int((r.hi - r.lo) / unsafe.Sizeof(value(nil)))
			cells := unsafe.Slice((*value)(r.base), n)
			r.obj = &imgObj{name: name, t: types.NewArray(r.t, int64(n)), elems: cells, emit: true}
			m.objs = append(m.objs, r.obj)
			continue
		}
		o := &imgObj{name: name, t: m.targets[no.p], root: no.p, emit: true}
		m.roots[no.p] = o
		m.objs = append(m.objs, o)
	}
	img := &Image{Version: imageVersion}
	for _, p := range pkgs {
		img.Packages = append(img.Packages, ImagePkg{Path: LinkPath(p.Pkg), XVars: xvars[p], Inits: c.inits[p]})
	}
	for _, o := range m.objs {
		if !o.emit {
			continue
		}
		m.cur = nil
		cell := o.root
		if cell == nil {
			cell = &o.elems[0]
		}
		if own, ok := cs.ownerOf(cell); ok {
			m.cur = m.pkgs[own>>ownShift]
		}
		o.sym = &ImageSym{Name: o.name, Global: o.global != nil, Size: m.sizes.Sizeof(o.t), Align: m.sizes.Alignof(o.t), Pkg: m.curPath()}
		if o.global == nil {
			o.sym.Type = o.t.String()
		}
		o.sym.Data = make([]byte, o.sym.Size)
		if o.root != nil {
			m.put(o.sym, 0, *o.root, o.t)
		} else {
			et := o.t.(*types.Array).Elem()
			es := m.sizes.Sizeof(et)
			for k := range o.elems {
				m.put(o.sym, int64(k)*es, o.elems[k], et)
			}
		}
		if o.global == nil {
			o.sym.Ptrs = m.ptrWords(o.t, 0, nil)
		}
		img.Syms = append(img.Syms, *o.sym)
	}
	m.emitMaps()
	m.cur = nil
	img.Syms = append(img.Syms, m.extra...)
	for s, name := range m.strs {
		img.Syms = append(img.Syms, ImageSym{Name: name, Size: int64(len(s)), Data: []byte(s), RO: true, Align: 1})
	}
	for f, name := range m.fvals {
		if funcLit(f) {
			img.Syms = append(img.Syms, ImageSym{Name: name, RO: true, Closure: litPos(f)})
			continue
		}
		img.Syms = append(img.Syms, ImageSym{Name: name, Size: 8, Data: make([]byte, 8), RO: true,
			Relocs: []ImageReloc{{Off: 0, Sym: codeSym(f), Text: true}}})
	}
	sort.Slice(img.Syms, func(a, b int) bool { return img.Syms[a].Name < img.Syms[b].Name })
	var need []*ssa.Package
	for p := range m.need {
		need = append(need, p)
	}
	return img, m.errs, need, m.refs
}

// foreign reports a reference to the state of op, a package without an
// image.
func (m *imager) foreign(op *ssa.Package, what string) {
	if m.work != nil && !m.work(op) {
		m.need[op] = true
	}
	m.errorf("refers to %s of %s, which has no image", what, op.Pkg.Path())
}

func (m *imager) curPath() string {
	if m.cur == nil {
		return ""
	}
	return m.cur.Pkg.Path()
}

// addExtra adds new objects of the state of the current package.
func (m *imager) addExtra(syms ...ImageSym) {
	for _, s := range syms {
		s.Pkg = m.curPath()
		m.extra = append(m.extra, s)
	}
}

func (m *imager) errorf(format string, args ...any) {
	if e := m.errs[m.cur]; len(e) < 20 {
		m.errs[m.cur] = append(e, fmt.Sprintf(format, args...))
	}
}

// rangeOf returns the range holding p. Ranges do not overlap.
func (m *imager) rangeOf(p *value) *cellRange {
	a := addr(p)
	k := sort.Search(len(m.ranges), func(k int) bool { return m.ranges[k].lo > a }) - 1
	if k >= 0 && a < m.ranges[k].hi {
		return &m.ranges[k]
	}
	return nil
}

// scanShallow records the struct and array cells of the value in cell p,
// of type t, without following pointers.
func (m *imager) scanShallow(p *value, t types.Type) {
	if _, ok := (*p).(huge); ok || *p == nil {
		return
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		st := (*p).(structure)
		m.addRange(st, rStruct, p, t)
		for k := range st {
			m.scanShallow(&st[k], u.Field(k).Type())
		}
	case *types.Array:
		a := (*p).(array)
		m.addRange(a, rStruct, p, t)
		for k := range a {
			m.scanShallow(&a[k], u.Elem())
		}
	}
}

// addRange records cells and returns how many of them were recorded
// before.
func (m *imager) addRange(cells []value, kind rangeKind, parent *value, t types.Type) int {
	if cap(cells) == 0 {
		return -1
	}
	base := unsafe.Pointer(&cells[:1][0])
	key := rangeKey{uintptr(base), kind}
	n := len(cells)
	if kind == rSlice {
		n = cap(cells)
	}
	done, ok := m.seen[key]
	if ok && done >= n {
		return done
	}
	m.seen[key] = n
	if !ok {
		done = 0
	}
	m.seq++
	m.ranges = append(m.ranges, cellRange{base: base, lo: uintptr(base), hi: uintptr(base) + uintptr(n)*unsafe.Sizeof(value(nil)), kind: kind, parent: parent, t: t, seq: m.seq})
	return done
}

// scan visits v, of type t, and what it reaches. Cells past a slice's
// length that append left nil hold zero values.
func (m *imager) scan(v value, t types.Type) {
	if v == nil {
		return
	}
	if r, ok := v.(rtype); ok {
		if typeSym(r.t) == "" {
			m.errorf("reflect type %s", r.t)
		}
		return
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		st := v.(structure)
		switch {
		case isNamed(t, "sync", "Map"):
			if e := syncEntries(st); e != nil && !e.cache && e.h.len() > 0 {
				m.errorf("sync.Map holding %d entries", e.h.len())
			}
			return
		case refl.value != nil && types.Identical(t, refl.value):
			if rvOf(st).t != nil {
				m.errorf("reflect.Value")
			}
			return
		}
		lz := lazyFields(t, u, st)
		for k := range st {
			if lz.ok && (k == lz.prog || k == lz.onepass) {
				continue
			}
			m.scanField(st, k, u.Field(k).Type())
		}
	case *types.Array:
		a := v.(array)
		for k := range a {
			m.scanField(structure(a), k, u.Elem())
		}
	case *types.Pointer:
		m.scanPtr(v.(*value), u.Elem())
	case *types.Slice:
		s := v.([]value)
		if s == nil || cap(s) == 0 {
			return
		}
		done := m.addRange(s, rSlice, nil, u.Elem())
		s = s[:cap(s)]
		for k := max(done, 0); k < len(s); k++ {
			m.scanField(structure(s), k, u.Elem())
		}
	case *types.Interface:
		it := v.(iface)
		if it.t != nil {
			m.scan(it.v, it.t)
		}
	case *types.Map:
		m.scanMap(v, u)
	case *types.Chan:
		if v.(chan value) != nil {
			m.errorf("channel of type %s", t)
		}
	case *types.Signature:
		switch f := v.(type) {
		case *closure:
			if f != nil {
				m.scanClosure(f)
			}
		case *ssa.Function:
			if f != nil && codeSym(f) == "" && !funcLit(f) {
				m.errorf("function value %s", f)
			}
		}
	case *types.Basic:
		if u.Kind() == types.UnsafePointer {
			up := v.(uptr)
			if up.p != nil {
				m.scanPtr(up.p, up.t.(*types.Pointer).Elem())
			}
		}
	}
}

// scanPtr visits the target of a pointer, of type t. The state of
// packages without an image stays theirs: a pointer may refer to their
// globals but not to the memory their initializers allocated.
func (m *imager) scanPtr(p *value, t types.Type) {
	if p == nil {
		return
	}
	if o, ok := cs.ownerOf(p); ok && m.cur != nil {
		if op := m.pkgs[o>>ownShift]; op != m.cur {
			if m.refs[m.cur] == nil {
				m.refs[m.cur] = map[*ssa.Package]bool{}
			}
			m.refs[m.cur][op] = true
		}
	}
	if _, ok := m.targets[p]; ok {
		return
	}
	m.targets[p] = t
	m.seq++
	m.tseq[p] = m.seq
	if o, ok := cs.ownerOf(p); ok {
		if op := m.pkgs[o>>ownShift]; !m.emitted[op] {
			if !m.shallow[op] {
				m.shallow[op] = true
				for _, g := range globalsOf(op) {
					m.scanShallow(m.i.globals[g], mustDeref(g.Type()))
				}
			}
			if m.globals[p] == nil && m.rangeOf(p) == nil {
				m.foreign(op, "a "+t.String())
			}
			return
		}
	}
	m.scan(*p, t)
}

// scanField visits element k of a struct, array or backing array whose
// cells are cells.
func (m *imager) scanField(cells structure, k int, t types.Type) {
	if cells[k] == nil {
		return
	}
	switch t.Underlying().(type) {
	case *types.Struct:
		st := cells[k].(structure)
		m.addRange(st, rStruct, &cells[k], t)
	case *types.Array:
		a := cells[k].(array)
		m.addRange(a, rStruct, &cells[k], t)
	}
	m.scan(cells[k], t)
}

func isNilMap(v value) bool {
	switch v := v.(type) {
	case map[value]value:
		return v == nil
	case *hashmap:
		return v == nil
	}
	return true
}

// locate returns the object and offset of cell p.
func (m *imager) locate(p *value) (imgLoc, bool) {
	if l, ok := m.locs[p]; ok {
		return l, true
	}
	var l imgLoc
	switch {
	case m.globals[p] != nil:
		l = imgLoc{m.globals[p], 0}
	case m.roots[p] != nil:
		l = imgLoc{m.roots[p], 0}
	default:
		r := m.rangeOf(p)
		if r == nil {
			return imgLoc{}, false
		}
		k := int((addr(p) - r.lo) / unsafe.Sizeof(value(nil)))
		if r.kind == rSlice {
			l = imgLoc{r.obj, int64(k) * m.sizes.Sizeof(r.t)}
		} else {
			pl, ok := m.locate(r.parent)
			if !ok {
				return imgLoc{}, false
			}
			l = pl
			switch u := r.t.Underlying().(type) {
			case *types.Struct:
				var fields []*types.Var
				for f := range u.Fields() {
					fields = append(fields, f)
				}
				l.off += m.sizes.Offsetsof(fields)[k]
			case *types.Array:
				l.off += int64(k) * m.sizes.Sizeof(u.Elem())
			}
		}
	}
	m.locs[p] = l
	return l, true
}

func (m *imager) reloc(s *ImageSym, off int64, sym string, add int64) {
	s.Relocs = append(s.Relocs, ImageReloc{Off: off, Sym: sym, Add: add})
	s.Ptrs = append(s.Ptrs, off)
}

func (m *imager) ptr(s *ImageSym, off int64, p *value) {
	if p == nil {
		return
	}
	l, ok := m.locate(p)
	if !ok {
		m.errorf("pointer to an unlocated cell")
		return
	}
	if !l.obj.emit && l.obj.global == nil {
		m.errorf("pointer to an object of a package without an image")
		return
	}
	m.reloc(s, off, l.obj.name, l.off)
}

func (m *imager) str(x string) string {
	if n, ok := m.strs[x]; ok {
		return n
	}
	m.n++
	n := fmt.Sprintf("go:initimage.s%d", m.n)
	m.strs[x] = n
	return n
}

// put writes v, of type t, at off in s.
func (m *imager) put(s *ImageSym, off int64, v value, t types.Type) {
	if v == nil {
		return
	}
	if r, ok := v.(rtype); ok {
		// A *reflect.rtype points to the type's descriptor.
		if n := typeSym(r.t); n != "" {
			m.reloc(s, off, "type:"+n, 0)
			s.Relocs[len(s.Relocs)-1].Kind = "type"
		}
		return
	}
	le := binary.LittleEndian
	d := s.Data[off:]
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch u.Kind() {
		case types.Bool:
			if v.(bool) {
				d[0] = 1
			}
		case types.Int8:
			d[0] = byte(v.(int8))
		case types.Uint8:
			d[0] = v.(uint8)
		case types.Int16:
			le.PutUint16(d, uint16(v.(int16)))
		case types.Uint16:
			le.PutUint16(d, v.(uint16))
		case types.Int32:
			le.PutUint32(d, uint32(v.(int32)))
		case types.Uint32:
			le.PutUint32(d, v.(uint32))
		case types.Int64:
			le.PutUint64(d, uint64(v.(int64)))
		case types.Uint64:
			le.PutUint64(d, v.(uint64))
		case types.Int:
			le.PutUint64(d, uint64(v.(int)))
		case types.Uint:
			le.PutUint64(d, uint64(v.(uint)))
		case types.Uintptr:
			le.PutUint64(d, uint64(v.(uintptr)))
		case types.Float32:
			le.PutUint32(d, math.Float32bits(v.(float32)))
		case types.Float64:
			le.PutUint64(d, math.Float64bits(v.(float64)))
		case types.Complex64:
			c := v.(complex64)
			le.PutUint32(d, math.Float32bits(real(c)))
			le.PutUint32(d[4:], math.Float32bits(imag(c)))
		case types.Complex128:
			c := v.(complex128)
			le.PutUint64(d, math.Float64bits(real(c)))
			le.PutUint64(d[8:], math.Float64bits(imag(c)))
		case types.String:
			x := v.(string)
			if x != "" {
				m.reloc(s, off, m.str(x), 0)
				le.PutUint64(d[8:], uint64(len(x)))
			}
		case types.UnsafePointer:
			m.ptr(s, off, v.(uptr).p)
		default:
			m.errorf("basic type %s", u)
		}
	case *types.Pointer:
		m.ptr(s, off, v.(*value))
	case *types.Struct:
		st := v.(structure)
		var fields []*types.Var
		for f := range u.Fields() {
			fields = append(fields, f)
		}
		offs := m.sizes.Offsetsof(fields)
		lz := lazyFields(t, u, st)
		for k := range st {
			switch {
			case lz.ok && (k == lz.prog || k == lz.onepass):
			case lz.ok && k == lz.lazy:
				m.newZero(s, off+offs[k], fields[k].Type().(*types.Pointer).Elem())
			default:
				m.put(s, off+offs[k], st[k], fields[k].Type())
			}
		}
	case *types.Array:
		a := v.(array)
		es := m.sizes.Sizeof(u.Elem())
		for k := range a {
			m.put(s, off+int64(k)*es, a[k], u.Elem())
		}
	case *types.Slice:
		sl := v.([]value)
		if sl == nil {
			return
		}
		if cap(sl) == 0 {
			m.reloc(s, off, "runtime.zerobase", 0)
			return
		}
		m.ptr(s, off, &sl[:1][0])
		le.PutUint64(d[8:], uint64(len(sl)))
		le.PutUint64(d[16:], uint64(cap(sl)))
	case *types.Interface:
		it := v.(iface)
		if it.t == nil {
			return
		}
		tn := typeSym(it.t)
		if tn == "" {
			m.errorf("interface holding %s", it.t)
			return
		}
		if u.Empty() {
			m.reloc(s, off, "type:"+tn, 0)
			s.Relocs[len(s.Relocs)-1].Kind = "type"
		} else {
			in := typeSym(t)
			if in == "" {
				m.errorf("interface type %s", t)
				return
			}
			m.reloc(s, off, "go:itab."+tn+","+in, 0)
			s.Relocs[len(s.Relocs)-1].Kind = "itab"
		}
		if directIface(it.t) {
			m.put(s, off+8, it.v, it.t)
			return
		}
		m.n++
		box := &ImageSym{Name: fmt.Sprintf("go:initimage.%d", m.n), Size: m.sizes.Sizeof(it.t), Align: m.sizes.Alignof(it.t), Type: it.t.String()}
		box.Data = make([]byte, box.Size)
		m.put(box, 0, it.v, it.t)
		box.Ptrs = m.ptrWords(it.t, 0, nil)
		m.addExtra(*box)
		m.reloc(s, off+8, box.Name, 0)
	case *types.Signature:
		switch f := v.(type) {
		case *ssa.Function:
			if f == nil {
				return
			}
			if codeSym(f) == "" && !funcLit(f) {
				m.errorf("function value %s", f)
				return
			}
			n, ok := m.fvals[f]
			if !ok {
				m.n++
				n = fmt.Sprintf("go:initimage.f%d", m.n)
				m.fvals[f] = n
			}
			m.reloc(s, off, n, 0)
		case *closure:
			if f == nil {
				return
			}
			if n := m.closureSym(f); n != "" {
				m.reloc(s, off, n, 0)
			}
		}
	case *types.Map:
		m.putMap(s, off, v)
	case *types.Chan:
		if v.(chan value) != nil {
			m.errorf("%s", t)
		}
	default:
		m.errorf("type %s", t)
	}
}

// ptrWords appends the offsets of the pointer words of a t at off: all
// those the collector must scan, the nil ones too, since the program may
// store pointers in them.
func (m *imager) ptrWords(t types.Type, off int64, out []int64) []int64 {
	switch u := t.Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Chan, *types.Signature, *types.Slice:
		return append(out, off)
	case *types.Basic:
		if u.Kind() == types.String || u.Kind() == types.UnsafePointer {
			return append(out, off)
		}
	case *types.Interface:
		return append(out, off, off+8)
	case *types.Struct:
		var fields []*types.Var
		for f := range u.Fields() {
			fields = append(fields, f)
		}
		offs := m.sizes.Offsetsof(fields)
		for k, f := range fields {
			out = m.ptrWords(f.Type(), off+offs[k], out)
		}
	case *types.Array:
		if u.Len() == 0 || len(m.ptrWords(u.Elem(), 0, nil)) == 0 {
			return out
		}
		es := m.sizes.Sizeof(u.Elem())
		for k := range u.Len() {
			out = m.ptrWords(u.Elem(), off+k*es, out)
		}
	}
	return out
}

// regexpFields are the indices of the fields of a regexp.Regexp that
// the image leaves to the regexp package to compile on first use.
type regexpFields struct {
	prog, onepass, lazy int
	ok                  bool
}

// lazyFields returns the fields of st, of type t, the image leaves out:
// the programs of a compiled regexp.Regexp, which the regexp package
// compiles again from the expression and mode when the program first
// uses it, so the binary holds neither the programs nor the time to
// compile them.
func lazyFields(t types.Type, u *types.Struct, st structure) regexpFields {
	if !isNamed(t, "regexp", "Regexp") {
		return regexpFields{}
	}
	f := regexpFields{prog: -1, onepass: -1, lazy: -1}
	mode := false
	for k := range u.NumFields() {
		switch u.Field(k).Name() {
		case "prog":
			f.prog = k
		case "onepass":
			f.onepass = k
		case "lazy":
			f.lazy = k
		case "mode":
			mode = true
		}
	}
	if f.prog < 0 || f.onepass < 0 || f.lazy < 0 || !mode {
		return regexpFields{}
	}
	prog, _ := st[f.prog].(*value)
	lazy, _ := st[f.lazy].(*value)
	f.ok = prog != nil && lazy == nil
	return f
}

// newZero points the word at off in s to a new zero object of type t.
func (m *imager) newZero(s *ImageSym, off int64, t types.Type) {
	m.n++
	z := ImageSym{Name: fmt.Sprintf("go:initimage.%d", m.n), Size: m.sizes.Sizeof(t), Align: m.sizes.Alignof(t), Type: t.String()}
	z.Data = make([]byte, z.Size)
	z.Ptrs = m.ptrWords(t, 0, nil)
	m.addExtra(z)
	m.reloc(s, off, z.Name, 0)
}

// directIface reports whether values of t are stored in interfaces
// directly, as the gc compiler does for pointer-shaped types.
func directIface(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Chan, *types.Signature:
		return true
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Array:
		return u.Len() == 1 && directIface(u.Elem())
	case *types.Struct:
		return u.NumFields() == 1 && directIface(u.Field(0).Type())
	}
	return false
}

func isNamed(t types.Type, pkg, name string) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Name() == name && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == pkg
}

// typeSym is the linker's name for t, the compiler's LinkString of it,
// for the types whose names it is sure of, or "".
func typeSym(t types.Type) string {
	var b strings.Builder
	if !writeLink(&b, t) {
		return ""
	}
	return b.String()
}

func writeLink(b *strings.Builder, t types.Type) bool {
	switch t := t.(type) {
	case *types.Alias:
		return writeLink(b, types.Unalias(t))
	case *types.Named:
		o := t.Obj()
		if o.Pkg() == nil {
			b.WriteString(o.Name())
			return o.Name() == "error"
		}
		if o.Parent() != o.Pkg().Scope() {
			// Local types have a ·N suffix the compiler numbers.
			return false
		}
		b.WriteString(linkPrefix(o.Pkg()) + "." + o.Name())
		if t.TypeArgs().Len() > 0 {
			b.WriteByte('[')
			for k := range t.TypeArgs().Len() {
				if k > 0 {
					b.WriteByte(',')
				}
				if !writeLink(b, t.TypeArgs().At(k)) {
					return false
				}
			}
			b.WriteByte(']')
		}
	case *types.Basic:
		if t.Info()&types.IsUntyped != 0 {
			return false
		}
		if t.Kind() == types.UnsafePointer {
			b.WriteString("unsafe.Pointer")
			return true
		}
		// byte and rune are uint8 and int32.
		b.WriteString(types.Typ[t.Kind()].Name())
	case *types.Pointer:
		b.WriteByte('*')
		return writeLink(b, t.Elem())
	case *types.Slice:
		b.WriteString("[]")
		return writeLink(b, t.Elem())
	case *types.Array:
		fmt.Fprintf(b, "[%d]", t.Len())
		return writeLink(b, t.Elem())
	case *types.Map:
		b.WriteString("map[")
		if !writeLink(b, t.Key()) {
			return false
		}
		b.WriteByte(']')
		return writeLink(b, t.Elem())
	case *types.Chan:
		switch t.Dir() {
		case types.RecvOnly:
			b.WriteString("<-chan ")
		case types.SendOnly:
			b.WriteString("chan<- ")
		default:
			b.WriteString("chan ")
			if c, ok := t.Elem().(*types.Chan); ok && c.Dir() == types.RecvOnly {
				b.WriteByte('(')
				ok := writeLink(b, c)
				b.WriteByte(')')
				return ok
			}
		}
		return writeLink(b, t.Elem())
	case *types.Signature:
		if t.Recv() != nil || t.TypeParams().Len() > 0 {
			return false
		}
		b.WriteString("func")
		return writeLinkSig(b, t)
	case *types.Interface:
		if t.Empty() {
			b.WriteString("interface {}")
			return true
		}
		if !t.IsMethodSet() {
			return false
		}
		ms := make([]*types.Func, t.NumMethods())
		for k := range ms {
			ms[k] = t.Method(k)
		}
		// The compiler orders exported methods first, then by name, then
		// by package path.
		sort.Slice(ms, func(i, j int) bool {
			a, c := ms[i], ms[j]
			if a.Exported() != c.Exported() {
				return a.Exported()
			}
			if a.Name() != c.Name() {
				return a.Name() < c.Name()
			}
			return !a.Exported() && a.Pkg().Path() < c.Pkg().Path()
		})
		b.WriteString("interface {")
		for k, f := range ms {
			if k > 0 {
				b.WriteByte(';')
			}
			b.WriteByte(' ')
			if !f.Exported() {
				b.WriteString(linkPrefix(f.Pkg()) + ".")
			}
			b.WriteString(f.Name())
			if !writeLinkSig(b, f.Signature()) {
				return false
			}
		}
		b.WriteString(" }")
	case *types.Struct:
		b.WriteString("struct {")
		for k := range t.NumFields() {
			if k > 0 {
				b.WriteByte(';')
			}
			b.WriteByte(' ')
			f := t.Field(k)
			if f.Embedded() {
				et := types.Unalias(f.Type())
				if p, ok := et.(*types.Pointer); ok {
					et = types.Unalias(p.Elem())
				}
				// A field an alias renamed is name = type.
				if n, ok := et.(*types.Named); !ok || n.Obj().Name() != f.Name() {
					return false
				}
			} else {
				if !f.Exported() {
					b.WriteString(linkPrefix(f.Pkg()) + ".")
				}
				b.WriteString(f.Name() + " ")
			}
			if !writeLink(b, f.Type()) {
				return false
			}
			if tag := t.Tag(k); tag != "" {
				b.WriteString(" " + strconv.Quote(tag))
			}
		}
		if t.NumFields() > 0 {
			b.WriteByte(' ')
		}
		b.WriteByte('}')
	default:
		return false
	}
	return true
}

// writeLinkSig writes the parameters and results of s.
func writeLinkSig(b *strings.Builder, s *types.Signature) bool {
	b.WriteByte('(')
	for k := range s.Params().Len() {
		if k > 0 {
			b.WriteString(", ")
		}
		pt := s.Params().At(k).Type()
		if s.Variadic() && k == s.Params().Len()-1 {
			b.WriteString("...")
			pt = pt.(*types.Slice).Elem()
		}
		if !writeLink(b, pt) {
			return false
		}
	}
	b.WriteByte(')')
	r := s.Results()
	switch r.Len() {
	case 0:
		return true
	case 1:
		b.WriteByte(' ')
		return writeLink(b, r.At(0).Type())
	}
	b.WriteString(" (")
	for k := range r.Len() {
		if k > 0 {
			b.WriteString(", ")
		}
		if !writeLink(b, r.At(k).Type()) {
			return false
		}
	}
	b.WriteByte(')')
	return true
}

// globalsOf returns p's globals, by name.
func globalsOf(p *ssa.Package) []*ssa.Global {
	var gs []*ssa.Global
	for _, mem := range p.Members {
		if g, ok := mem.(*ssa.Global); ok {
			gs = append(gs, g)
		}
	}
	sort.Slice(gs, func(a, b int) bool { return gs[a].Name() < gs[b].Name() })
	return gs
}

// LinkPath is the path the linker and the runtime know p by, which is
// the path the program's packages are type-checked with.
func LinkPath(p *types.Package) string {
	return p.Path()
}

// linkPrefix is the linker's prefix for p's symbols.
func linkPrefix(p *types.Package) string {
	return pathToPrefix(LinkPath(p))
}

// funcSym is the linker's name for f's code, or "" if it is not sure.
func funcSym(f *ssa.Function) string {
	if f.Parent() != nil || len(f.TypeArgs()) > 0 || f.Synthetic != "" || f.Pkg == nil {
		return ""
	}
	path := linkPrefix(f.Pkg.Pkg)
	if recv := f.Signature.Recv(); recv != nil {
		rt := recv.Type()
		ptr := ""
		if p, ok := rt.(*types.Pointer); ok {
			rt, ptr = p.Elem(), "*"
		}
		n, ok := rt.(*types.Named)
		if !ok || n.TypeArgs().Len() > 0 {
			return ""
		}
		if ptr != "" {
			return path + ".(*" + n.Obj().Name() + ")." + f.Name()
		}
		return path + "." + n.Obj().Name() + "." + f.Name()
	}
	if strings.ContainsAny(f.Name(), "$#") {
		return ""
	}
	return path + "." + f.Name()
}

// codeSym returns the symbol of the code of f, a function that is not a
// function literal, or "".
func codeSym(f *ssa.Function) string {
	if len(f.TypeArgs()) > 0 {
		return instSym(f)
	}
	return funcSym(f)
}

// instSym returns the symbol of the code of f, an instance of a generic
// function, which the compiler makes for function values of it.
func instSym(f *ssa.Function) string {
	o := f.Origin()
	if o == nil || o.Pkg == nil || f.Parent() != nil || f.Signature.Recv() != nil {
		return ""
	}
	var targs []string
	for _, t := range f.TypeArgs() {
		s := typeSym(t)
		if s == "" {
			return ""
		}
		targs = append(targs, s)
	}
	return linkPrefix(o.Pkg.Pkg) + "." + o.Name() + "[" + strings.Join(targs, ",") + "]"
}

// pathToPrefix escapes a package path as symbol names spell it.
func pathToPrefix(s string) string {
	slash := strings.LastIndex(s, "/")
	var b strings.Builder
	for r := 0; r < len(s); r++ {
		if c := s[r]; c <= ' ' || (c == '.' && r > slash) || c == '%' || c == '"' || c >= 0x7F {
			const hex = "0123456789abcdef"
			b.WriteByte('%')
			b.WriteByte(hex[c>>4])
			b.WriteByte(hex[c&0xF])
		} else {
			b.WriteByte(c)
		}
	}
	return b.String()
}
