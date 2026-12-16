// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

// The reach of the initializers that run at startup. Such an initializer
// may take another path at startup than it took in the capture, and do
// whatever its code can; the state the image holds must not depend on
// that. Its reach is what the code it can run refers to, as the linker's
// deadcode pass finds it from the program's entry, and what the globals
// among that point to at that point of the run, through which it can also
// call func values and the methods of types in interfaces. An imaged
// initializer after it must not write what it reaches, nor read what it
// can write: writes are in the capture's log, and reads are caught by
// another run, with that state on closed pages. Of a global the code
// refers to, it can write only what the code stores to or lets the
// address of escape (globalWrites); one reached through memory, by its
// address, it can write.

import (
	"bufio"
	"cmd/internal/objabi"
	"encoding/binary"
	"fmt"
	"internal/abi"
	"io"
	"os"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

type gsym struct {
	name    string
	flags   uint8
	refs    []uint32
	ifaces  []uint32
	calls   []msig
	named   []string
	methods []gmethod
}

type msig struct {
	name string
	typ  uint32
}

type gmethod struct {
	msig
	ifn, tfn uint32
}

const (
	gType    = 1
	gUsed    = 2
	gReflect = 4
	gText    = 8
	gNone    = ^uint32(0)
)

type graph struct {
	syms   []gsym
	byName map[string][]uint32
}

func readGraph(file string) (*graph, error) {
	fd, err := os.Open(file)
	if err != nil {
		return nil, err
	}
	defer fd.Close()
	r := bufio.NewReaderSize(fd, 1<<20)
	const magic = "initcapture graph 1\n"
	head := make([]byte, len(magic))
	if _, err := io.ReadFull(r, head); err != nil || string(head) != magic {
		return nil, fmt.Errorf("%s: not a capture's graph", file)
	}
	var rerr error
	var buf [4]byte
	u32 := func() uint32 {
		if _, err := io.ReadFull(r, buf[:]); err != nil && rerr == nil {
			rerr = err
		}
		return binary.LittleEndian.Uint32(buf[:])
	}
	str := func() string {
		n := u32()
		if rerr != nil || n > 1<<24 {
			rerr = fmt.Errorf("%s: corrupt", file)
			return ""
		}
		b := make([]byte, n)
		if _, err := io.ReadFull(r, b); err != nil && rerr == nil {
			rerr = err
		}
		return string(b)
	}
	list := func() []uint32 {
		n := u32()
		if n == 0 || rerr != nil {
			return nil
		}
		l := make([]uint32, n)
		for i := range l {
			l[i] = u32()
		}
		return l
	}
	n := u32()
	g := &graph{syms: make([]gsym, n), byName: make(map[string][]uint32, n)}
	for i := range g.syms {
		s := &g.syms[i]
		s.name = str()
		f, err := r.ReadByte()
		if err != nil && rerr == nil {
			rerr = err
		}
		s.flags = f
		s.refs = list()
		s.ifaces = list()
		for range u32() {
			s.calls = append(s.calls, msig{str(), u32()})
		}
		for range u32() {
			s.named = append(s.named, str())
		}
		for range u32() {
			m := gmethod{msig: msig{str(), u32()}}
			m.ifn, m.tfn = u32(), u32()
			s.methods = append(s.methods, m)
		}
		if rerr != nil {
			return nil, fmt.Errorf("%s: %v", file, rerr)
		}
		// The many symbols without a name are not one.
		if s.name != "" {
			g.byName[s.name] = append(g.byName[s.name], uint32(i))
		}
	}
	return g, nil
}

// A flood is deadcode's, from the roots it is given as it goes.
type flood struct {
	g       *graph
	marked  []bool
	used    []bool // converted to an interface
	queue   []uint32
	reflect bool
	calls   map[msig]bool
	named   map[string]bool
	pending []pendingMethod
	// globals are the data symbols marked since the last take, and
	// newTexts the functions.
	globals  []uint32
	newTexts []uint32
	// parent is what marked each symbol: the symbol it was reached
	// from, or gNone for a root or one reached from memory, at mem's.
	parent []uint32
	mem    map[uint32]uint64
	cur    uint32
	texts  int // functions marked
}

type pendingMethod struct {
	gmethod
	owner uint32
}

func newFlood(g *graph) *flood {
	return &flood{g: g, marked: make([]bool, len(g.syms)), used: make([]bool, len(g.syms)),
		calls: map[msig]bool{}, named: map[string]bool{},
		parent: make([]uint32, len(g.syms)), mem: map[uint32]uint64{}, cur: gNone}
}

func (f *flood) mark(s uint32) {
	if s == gNone || f.marked[s] {
		return
	}
	f.marked[s] = true
	f.parent[s] = f.cur
	f.queue = append(f.queue, s)
	if f.g.syms[s].flags&gText != 0 {
		f.texts++
		f.newTexts = append(f.newTexts, s)
	}
}

func (f *flood) markName(name string) {
	for _, s := range f.g.byName[name] {
		f.mark(s)
	}
}

// markFrom marks the symbols of a name memory at a refers to.
func (f *flood) markFrom(name string, a uint64) {
	for _, s := range f.g.byName[name] {
		if !f.marked[s] {
			f.mem[s] = a
		}
		f.mark(s)
	}
}

// useFrom marks t converted to an interface in memory at a.
func (f *flood) useFrom(t uint32, a uint64) {
	if t != gNone && !f.marked[t] {
		f.mem[t] = a
	}
	f.use(t)
}

// use marks t converted to an interface; a type marked before is visited
// again for its methods.
func (f *flood) use(t uint32) {
	if t == gNone || f.used[t] {
		return
	}
	f.used[t] = true
	if f.marked[t] {
		f.queue = append(f.queue, t)
	} else {
		f.mark(t)
	}
}

func (f *flood) run() {
	for {
		for len(f.queue) > 0 {
			s := f.queue[len(f.queue)-1]
			f.queue = f.queue[:len(f.queue)-1]
			f.cur = s
			gs := &f.g.syms[s]
			if gs.flags&gReflect != 0 {
				f.reflect = true
			}
			isType := gs.flags&gType != 0
			used := isType && f.used[s]
			for _, r := range gs.refs {
				if used && f.g.syms[r].flags&gType != 0 {
					// Reflection gets from a type in an interface to its
					// parts.
					f.use(r)
				} else {
					f.mark(r)
				}
			}
			for _, t := range gs.ifaces {
				f.use(t)
			}
			for _, m := range gs.calls {
				f.calls[m] = true
			}
			for _, n := range gs.named {
				f.named[n] = true
			}
			if used {
				for _, m := range gs.methods {
					f.use(m.typ)
					f.pending = append(f.pending, pendingMethod{m, s})
				}
			}
			if gs.flags&(gType|gText) == 0 && !used {
				f.globals = append(f.globals, s)
			}
		}
		rem := f.pending[:0]
		for _, m := range f.pending {
			if f.reflect && exported(m.name) || f.calls[m.msig] || f.named[m.name] {
				f.cur = m.owner
				f.mark(m.ifn)
				f.mark(m.tfn)
			} else {
				rem = append(rem, m)
			}
		}
		f.pending = rem
		if len(f.queue) == 0 {
			f.cur = gNone
			return
		}
	}
}

func exported(name string) bool {
	r, _ := utf8.DecodeRuneInString(name)
	return unicode.IsUpper(r)
}

// reach is the state of a reach pass.
type reach struct {
	f   *flood
	cur int32 // what is reached now is frozen from this function on, the one after the reaching one
	// Frozen globals, by address, and objects, by their start, with the
	// function they are frozen from.
	globals map[uint64]int32
	objs    map[uint64]int32
	// written holds the globals the code reached can write, with the
	// function they are frozen from for reads.
	written map[uint64]int32
	// pools are the words of the pools reached but their New, which the
	// image clears.
	pools map[uint64]bool
	work  []reachItem
	// via is, for a frozen object or global reached through memory, where
	// the pointer to it is, and gsym, for a global the code reaches, its
	// symbol in the graph; from is where the pointer the walk follows is.
	via  map[uint64]uint64
	gsym map[uint64]uint32
	from uint64
	// nw is what the code reached writes, with effect summaries.
	nw *needWalk
}

type reachItem struct {
	a uint64
	t *rtype
}

// reachPass finds the state the initializers that run at startup reach,
// in the order the program runs them, and keeps those imaged ones that
// write it. It starts and ends with memory as the capture left it.
func (c *conv) reachPass() {
	in := c.in
	rs := &reach{f: newFlood(c.graph), globals: map[uint64]int32{}, objs: map[uint64]int32{}, written: map[uint64]int32{},
		pools: map[uint64]bool{}, via: map[uint64]uint64{}, gsym: map[uint64]uint32{}}
	c.reach = rs
	if c.fx != nil {
		rs.nw = newNeedWalk()
	}
	c.floodSeen = map[string]bool{}
	for i := len(in.writes) - 1; i >= 0; i-- {
		c.put(in.writes[i].addr, in.writes[i].old)
	}
	wi := 0
	var dirty []uint64
	for fi, fn := range in.fns {
		start := wi
		for wi < len(in.writes) && in.writes[wi].fn == int32(fi) {
			wi++
		}
		ws := in.writes[start:wi]
		if !fn.kept && c.keep[int32(fi)] == "" {
		check:
			for _, w := range ws {
				// Tiny objects and small globals share words.
				for a := range w.changed {
					if rs.pools[a&^7] || c.transparent(a) {
						continue
					}
					if from, ok := c.frozenAt(a); ok {
						c.keep[int32(fi)] = "writes " + c.where(a) + ", which " + c.fnName(from-1) + " can reach at startup"
						if c.opt.Log != nil {
							c.paths[int32(fi)] = c.reachPath(a)
						}
						break check
					}
				}
			}
		}
		// What a function reaches is frozen for those after it.
		rs.cur = int32(fi + 1)
		if fn.kept || c.keep[int32(fi)] != "" {
			n, refl := rs.f.texts, rs.f.reflect
			rs.f.markName(c.rootName(fn))
			c.reachDrain()
			if c.opt.Log != nil {
				fmt.Fprintf(c.opt.Log, "flood %s: %d functions more, %d in all", c.rootName(fn), rs.f.texts-n, rs.f.texts)
				for _, w := range []string{"reflect.Value.Set", "reflect.Value.SetMapIndex"} {
					for _, g := range rs.f.g.byName[w] {
						if rs.f.marked[g] && rs.f.parent[g] != gNone && !c.floodSeen[w] {
							c.floodSeen[w] = true
							fmt.Fprintf(c.opt.Log, ", reaches %s", w)
						}
					}
				}
				if rs.f.reflect && !refl {
					fmt.Fprintf(c.opt.Log, ", calls methods by reflection")
				}
				fmt.Fprintln(c.opt.Log)
			}
		}
		dirty = dirty[:0]
		for _, w := range ws {
			c.put(w.addr, w.nw)
			if a, ok := c.frozenStart(w.addr); ok {
				dirty = append(dirty, a)
			}
		}
		slices.Sort(dirty)
		for _, a := range slices.Compact(dirty) {
			c.reachAgain(a)
			if rs.nw != nil {
				c.needAgain(a)
			}
		}
		c.reachDrain()
	}
	if wi != len(in.writes) {
		panic("native: writes out of order")
	}
}

func (c *conv) rootName(fn *fnInfo) string {
	return objabi.PathToPrefix(fn.pkg) + "." + fn.name
}

// frozenAt returns the function from which the state at a is frozen.
func (c *conv) frozenAt(a uint64) (int32, bool) {
	rs := c.reach
	if r := c.in.region(a); r != nil && r.heap {
		o, _ := c.in.object(a)
		if o == nil {
			return 0, false
		}
		f, ok := rs.objs[o.addr]
		return f, ok
	}
	s, _ := c.in.symAt(a)
	if s == nil {
		return 0, false
	}
	f, ok := rs.globals[s.addr]
	return f, ok
}

// frozenStart returns the start of the frozen object or global holding a.
func (c *conv) frozenStart(a uint64) (uint64, bool) {
	rs := c.reach
	if r := c.in.region(a); r != nil && r.heap {
		o, _ := c.in.object(a)
		if o == nil {
			return 0, false
		}
		_, ok := rs.objs[o.addr]
		return o.addr, ok
	}
	s, _ := c.in.symAt(a)
	if s == nil {
		return 0, false
	}
	_, ok := rs.globals[s.addr]
	return s.addr, ok
}

// reachPath tells how the initializers that run at startup reach a.
func (c *conv) reachPath(a uint64) string {
	rs, f := c.reach, c.reach.f
	var b strings.Builder
	b.WriteString(c.where(a))
	hops := 0
	for hops < 64 {
		start, ok := c.frozenStart(a)
		if !ok {
			break
		}
		if v, ok := rs.via[start]; ok {
			a = v
			b.WriteString(" <- " + c.where(a))
			hops++
			continue
		}
		g, ok := rs.gsym[start]
		if !ok {
			break
		}
		a = 0
		for s := g; hops < 64; hops++ {
			p := f.parent[s]
			if p == gNone {
				if m, ok := f.mem[s]; ok && m != 0 {
					a = m
					b.WriteString(" <- " + c.where(a))
				}
				break
			}
			b.WriteString(" <- " + f.g.syms[p].name)
			s = p
		}
		if a == 0 {
			break
		}
	}
	return b.String()
}

// reachAgain walks a frozen object or global again, for what writes put
// in it.
func (c *conv) reachAgain(a uint64) {
	if r := c.in.region(a); r != nil && r.heap {
		o, end := c.in.object(a)
		c.reachObjWalk(o, end)
		return
	}
	s, _ := c.in.symAt(a)
	if t := c.globalType(s); t != nil {
		c.reach.work = append(c.reach.work, reachItem{s.addr, t})
	}
}

func (c *conv) globalType(s *symInfo) *rtype {
	ts, ok := c.in.byName[s.gotype]
	if s.gotype == "" || !ok {
		return nil
	}
	t, err := c.typeAt(c.in.syms[ts].addr)
	if err != nil {
		return nil
	}
	return t
}

// reachDrain floods from what was marked and walks the memory of what
// that reaches, until neither finds more.
func (c *conv) reachDrain() {
	rs := c.reach
	for {
		rs.f.run()
		rs.from = 0
		for _, t := range rs.f.newTexts {
			if c.fx != nil {
				rs.nw.text = t
				if ge, ok := c.fx.ge(t); ok {
					for g, e := range ge {
						c.needGlobal(g, e)
					}
					c.fx.stores(t, c.needLinkTo)
					for i, e := range c.fx.nodeEffects(t) {
						c.addNeed(nodeAddrBase|uint64(i), e.depths(), true)
					}
					continue
				}
				// Code without a summary writes what it stores to and
				// what it lets the address of escape, and through what
				// it loads, below anything it refers to.
				addrs, ok := c.globalWrites(rs.f.g.syms[t].name)
				if ok {
					c.needRefs(t, 1)
				} else {
					c.needRefs(t, 0)
				}
				for _, a := range addrs {
					c.needPtr(a, allDepths)
				}
				continue
			}
			addrs, ok := c.globalWrites(rs.f.g.syms[t].name)
			if !ok {
				c.refsWritten(t)
			}
			for _, a := range addrs {
				c.writable(a)
			}
		}
		rs.f.newTexts = rs.f.newTexts[:0]
		if c.fx == nil {
			for _, g := range rs.f.globals {
				// Data that holds the address of a global lets code
				// write it.
				c.refsWritten(g)
			}
		}
		for _, g := range rs.f.globals {
			if i, ok := c.in.byName[rs.f.g.syms[g].name]; ok {
				if a := c.in.syms[i].addr; c.reachGlobal(&c.in.syms[i]) {
					rs.gsym[a] = g
				}
			}
		}
		rs.f.globals = rs.f.globals[:0]
		if rs.nw != nil {
			c.needDrain()
		}
		if len(rs.work) == 0 {
			return
		}
		for len(rs.work) > 0 {
			it := rs.work[len(rs.work)-1]
			rs.work = rs.work[:len(rs.work)-1]
			c.reachVal(it.a, it.t)
		}
	}
}

// writable records that the code reached can write the global at a.
func (c *conv) writable(a uint64) {
	if _, ok := c.reach.written[a]; !ok {
		c.reach.written[a] = c.reach.cur
	}
}

// refsWritten records the globals the graph symbol s refers to as written.
func (c *conv) refsWritten(s uint32) {
	g := c.reach.f.g
	for _, r := range g.syms[s].refs {
		if g.syms[r].flags&(gText|gType) != 0 {
			continue
		}
		if i, ok := c.in.byName[g.syms[r].name]; ok {
			c.writable(c.in.syms[i].addr)
		}
	}
}

// reachGlobal freezes the global s, if it is program state, and walks it.
// It reports whether s is new to the frozen.
func (c *conv) reachGlobal(s *symInfo) bool {
	rs := c.reach
	sec := c.in.section(s.addr)
	if sec == nil || !sec.write || c.transparentGlobal(s) {
		return false
	}
	if _, ok := rs.globals[s.addr]; ok {
		return false
	}
	rs.globals[s.addr] = rs.cur
	if rs.from != 0 {
		rs.via[s.addr] = rs.from
	}
	if t := c.globalType(s); t != nil {
		rs.work = append(rs.work, reachItem{s.addr, t})
	}
	return true
}

func (c *conv) reachObj(o *allocRec, end uint64) {
	if o == nil || o.fn < 0 || c.runtimeObj(o) {
		return
	}
	if _, ok := c.reach.objs[o.addr]; ok {
		return
	}
	c.reach.objs[o.addr] = c.reach.cur
	if c.reach.from != 0 {
		c.reach.via[o.addr] = c.reach.from
	}
	c.reachObjWalk(o, end)
}

func (c *conv) reachObjWalk(o *allocRec, end uint64) {
	if o == nil || o.typ == 0 {
		return
	}
	t, err := c.typeAt(o.typ)
	if err != nil || t.size == 0 {
		return
	}
	c.layout(t)
	if len(t.ptrs) == 0 && !t.closure {
		return
	}
	for off := uint64(0); off+t.size <= end-o.addr; off += t.size {
		c.reach.work = append(c.reach.work, reachItem{o.addr + off, t})
		if t.closure {
			break
		}
	}
}

// reachPtr adds what p points to, a value of type t if known.
func (c *conv) reachPtr(p uint64) {
	if p == 0 {
		return
	}
	if c.in.isHeap(p) {
		c.reachObj(c.in.object(p))
		return
	}
	s, _ := c.in.symAt(p)
	sec := c.in.section(p)
	if s == nil || sec == nil || sec.exec {
		return
	}
	// Static data refers to what the graph has; a global is also state,
	// which the code that gets its address can write.
	c.reach.f.markFrom(s.name, c.reach.from)
	if c.reach.nw == nil {
		c.writable(s.addr)
	}
	c.reachGlobal(s)
}

// reachVal adds what the value of type t at a points to.
func (c *conv) reachVal(a uint64, t *rtype) {
	if resetType(t) {
		return
	}
	c.layout(t)
	if len(t.ptrs) == 0 && !t.closure {
		return
	}
	f := c.reach.f
	c.reach.from = a
	switch t.kind {
	case abi.String:
		// Bytes.
	case abi.Slice, abi.Pointer, abi.UnsafePointer, abi.Map, abi.Chan:
		p, _ := c.word(a)
		c.reachPtr(p)
	case abi.Func:
		p, _ := c.word(a)
		if p == 0 {
			return
		}
		if c.in.isHeap(p) {
			c.reachPtr(p)
			return
		}
		if code, ok := c.word(p); ok {
			if name, _, ok := c.funcAt(code); ok {
				f.markFrom(name, a)
			}
		}
	case abi.Interface:
		tw, _ := c.word(a)
		dw, _ := c.word(a + 8)
		if tw == 0 {
			return
		}
		var dyn *rtype
		if t.iface {
			typ, ok := uint64(0), false
			if s, off := c.in.symAt(tw); s != nil && off == 0 {
				f.markName(s.name)
				typ, ok = c.word(tw + 8)
			} else if it, found := c.in.itabs[tw]; found {
				typ, ok = it[1], true
			}
			if !ok {
				return
			}
			dyn, _ = c.typeAt(typ)
		} else {
			dyn, _ = c.typeAt(tw)
		}
		if dyn == nil {
			return
		}
		if dyn.name != "" {
			for _, s := range f.g.byName["type:"+dyn.name] {
				f.useFrom(s, a)
			}
		}
		if dw == 0 || dyn.size == 0 {
			// A zero-size value is at an address another symbol can
			// start at.
			return
		}
		if dyn.tflag&abi.TFlagDirectIface != 0 {
			c.reachVal(a+8, dyn)
		} else {
			c.reachPtr(dw)
		}
	case abi.Array:
		c.layout(t.elem)
		if len(t.elem.ptrs) == 0 && !t.elem.closure {
			return
		}
		for i := range t.len {
			c.reachVal(a+i*t.elem.size, t.elem)
		}
	case abi.Struct:
		if t.closure {
			if code, ok := c.word(a); ok {
				if name, _, ok := c.funcAt(code); ok {
					f.markFrom(name, a)
				}
			}
		}
		pool := t.name == "sync.Pool"
		for _, fd := range t.fields {
			if pool && fd.name != "New" {
				for w := a + fd.off; w < a+fd.off+fd.typ.size; w += 8 {
					c.reach.pools[w] = true
				}
				continue
			}
			c.reachVal(a+fd.off, fd.typ)
		}
	}
}

// writePlan writes what a run must close for each initializer, for the
// linker (globals by name) and the runtime: "n allocations", "g from
// name", "a from seq size hash" and "k fn why" for the initializers that run
// at startup, which the next round reads back. Functions are numbered in
// the order they run; one is frozen from that of the function after the
// one that reaches it.
func (c *conv) writePlan(file string) error {
	in := c.in
	rs := c.reach
	fd, err := os.Create(file)
	if err != nil {
		return err
	}
	w := bufio.NewWriter(fd)
	fmt.Fprintf(w, "n %d\n", len(in.allocs))
	type ent struct {
		from int32
		key  string
	}
	var gs []ent
	// A pool is the runtime's cache, and its New is set once; what an
	// initializer gets from one is as good as what it got in the run.
	// Initializers run one at a time, so a mutex one locks is free again
	// when the next one runs, and locking it gets nothing from the ones
	// before.
	syncType := func(t *rtype) bool {
		if t == nil {
			return false
		}
		switch t.name {
		case "sync.Pool", "sync.Mutex", "sync.RWMutex", "internal/sync.Mutex":
			return true
		}
		return false
	}
	if rs.nw != nil {
		for a, n := range rs.nw.need {
			if n&1 == 0 || in.isHeap(a) {
				continue
			}
			if s, _ := in.symAt(a); s != nil && s.addr == a && !syncType(c.globalType(s)) {
				gs = append(gs, ent{rs.nw.from[a], s.name})
				if c.opt.Log != nil {
					fmt.Fprintf(c.opt.Log, "effects close: %s%s\n", s.name, c.whyWritten(a))
				}
			}
		}
	}
	for a := range rs.globals {
		from, ok := rs.written[a]
		if !ok || rs.nw != nil {
			continue
		}
		if s, _ := in.symAt(a); s != nil && !syncType(c.globalType(s)) {
			gs = append(gs, ent{from, s.name})
		}
	}
	slices.SortFunc(gs, func(x, y ent) int {
		if x.from != y.from {
			return int(x.from - y.from)
		}
		if x.key < y.key {
			return -1
		}
		if x.key > y.key {
			return 1
		}
		return 0
	})
	for _, g := range gs {
		fmt.Fprintf(w, "g %d %s\n", g.from, g.key)
	}
	// For the log of the next round, how each is reached.
	var why *bufio.Writer
	if c.opt.Log != nil {
		wf, err := os.Create(file + ".why")
		if err != nil {
			return err
		}
		defer wf.Close()
		why = bufio.NewWriter(wf)
		defer why.Flush()
		for a := range rs.globals {
			if s, _ := in.symAt(a); s != nil {
				fmt.Fprintf(why, "g %s\t%s\n", s.name, c.reachPath(a))
			}
		}
	}
	type oent struct {
		from            int32
		seq, size, hash uint64
	}
	var objs []oent
	closed := rs.objs
	if rs.nw != nil {
		// What the code reached writes, and what the initializers that
		// run at startup allocate again there.
		closed = map[uint64]int32{}
		for a, n := range rs.nw.need {
			if n&1 != 0 && in.isHeap(a) {
				closed[a] = rs.nw.from[a]
			}
		}
		for a, from := range rs.objs {
			if o, _ := in.object(a); o != nil && o.fn >= 0 && in.fns[o.fn].kept {
				if old, ok := closed[a]; !ok || from < old {
					closed[a] = from
				}
			}
		}
	}
	for a, from := range closed {
		if o, _ := in.object(a); o != nil {
			if t, err := c.typeAt(o.typ); err == nil && syncType(t) {
				continue
			}
			// The run checks the object it lays out is the one meant, by
			// its size and the hash of its type.
			var hash uint64
			if b := in.bytes(o.typ+16, 4); o.typ != 0 && b != nil {
				hash = uint64(binary.LittleEndian.Uint32(b))
			}
			objs = append(objs, oent{from, o.seq, o.size, hash})
		}
	}
	slices.SortFunc(objs, func(x, y oent) int {
		if x.seq < y.seq {
			return -1
		}
		if x.seq > y.seq {
			return 1
		}
		return 0
	})
	for _, o := range objs {
		fmt.Fprintf(w, "a %d %d %d %d\n", o.from, o.seq, o.size, o.hash)
	}
	if why != nil {
		for a := range rs.objs {
			if o, _ := in.object(a); o != nil {
				fmt.Fprintf(why, "a %d\t%s\n", o.seq, c.reachPath(a))
			}
		}
	}
	for i, f := range in.fns {
		if f.kept {
			fmt.Fprintf(w, "k %d %s\n", i, f.why)
		}
	}
	if err := w.Flush(); err != nil {
		fd.Close()
		return err
	}
	return fd.Close()
}

// readAfter keeps the initializers the plan of the round before keeps,
// for the reasons it gives, and for the log reads how that round reached
// what it froze.
func (c *conv) readAfter(file string) error {
	data, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	if c.opt.Log != nil {
		if why, err := os.ReadFile(file + ".why"); err == nil {
			c.planWhy = map[string]string{}
			for line := range strings.SplitSeq(string(why), "\n") {
				if k, v, ok := strings.Cut(line, "\t"); ok {
					c.planWhy[k] = v
				}
			}
		}
	}
	for line := range strings.SplitSeq(string(data), "\n") {
		kind, rest, _ := strings.Cut(line, " ")
		if kind != "k" {
			continue
		}
		n, why, _ := strings.Cut(rest, " ")
		i, err := strconv.Atoi(n)
		if err != nil || i < 0 || i >= len(c.in.fns) {
			return fmt.Errorf("%s: bad line %q", file, line)
		}
		if f := c.in.fns[i]; !f.kept {
			f.kept, f.why = true, why
		}
	}
	return nil
}
