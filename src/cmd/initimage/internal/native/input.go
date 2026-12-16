// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package native makes an init image from a capture: a run of the
// program linked with -initcapture, which records what each package
// initializer function does that a build cannot repeat, and leaves the
// memory it wrote, with the objects it allocated, in a dump. The image
// holds the state of the functions without such effects: their writes,
// with the writes of the others undone, and the objects those reach.
package native

import (
	"bufio"
	"bytes"
	"cmd/internal/objabi"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"os"
	"runtime"
	"sort"
	"strconv"
	"strings"
)

type fnInfo struct {
	task   int
	pkg    string
	name   string // in its package: init, init.0, ...
	effect string // the kind of its first effect, if any
	arg    uint64 // the effect's
	frame  string // the effect's first frame outside the runtime
	kept   bool   // it runs at startup
	why    string
}

type taskInfo struct {
	pkg  string
	base int // its first function's index
	n    int
}

// A region is memory as the capture left it: the program's data, a span
// of the heap with objects of elemsize bytes, or a chunk of the runtime's
// decoded function tables, which names of functions point into.
// decoded is the elemsize of a chunk of decoded function tables.
const decoded = ^uint64(0)

type region struct {
	base, n  uint64
	elemsize uint64
	data     []byte
	heap     bool
}

type allocRec struct {
	addr, size, typ uint64
	seq             uint64 // its place in the order of allocation
	fn              int32
}

type writeRec struct {
	fn            int32
	addr, old, nw uint64
}

// changed yields the address of each byte w changes.
func (w writeRec) changed(yield func(uint64) bool) {
	for d, a := w.old^w.nw, w.addr; d != 0; d, a = d>>8, a+1 {
		if d&0xff != 0 && !yield(a) {
			return
		}
	}
}

type symInfo struct {
	name   string
	size   uint64
	kind   string
	pkg    string
	addr   uint64
	gotype string
}

type section struct {
	addr, size uint64
	exec       bool
	write      bool
	prog       *elf.Section // read-only data
	code       *elf.Section
	data       []byte
}

type input struct {
	fns     []*fnInfo
	tasks   []taskInfo
	regions []region // by address
	itabs   map[uint64][2]uint64
	allocs  []allocRec // by address
	writes  []writeRec // in the order of the functions
	syms    []symInfo  // by address
	byName  map[string]int
	secs    []section
	heapLo  uint64
	heapHi  uint64
	// frozen is the number of ranges a run with a plan closed, and of
	// objects it laid out alone; diverged, if set, how it went another
	// way than the run the plan came from.
	frozen   [2]int
	diverged string
}

func read(report, bin string) (*input, error) {
	in := &input{itabs: map[uint64][2]uint64{}, byName: map[string]int{}}
	if err := in.readReport(report); err != nil {
		return nil, err
	}
	if err := in.readBinary(bin); err != nil {
		return nil, err
	}
	if err := in.readSyms(report + ".syms"); err != nil {
		return nil, err
	}
	if err := in.readMem(report + ".mem"); err != nil {
		return nil, err
	}
	return in, nil
}

func (in *input) readReport(file string) error {
	data, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	sc := bufio.NewScanner(bytes.NewReader(data))
	sc.Buffer(nil, 1<<24)
	for sc.Scan() {
		f := strings.Split(sc.Text(), "\t")
		switch f[0] {
		case "init":
			// The run names a package by its symbols' prefix.
			pkg, err := objabi.PrefixToPath(f[1])
			if err != nil {
				return fmt.Errorf("%s: bad line %q", file, sc.Text())
			}
			in.tasks = append(in.tasks, taskInfo{pkg: pkg, base: len(in.fns)})
		case "fn":
			t := &in.tasks[len(in.tasks)-1]
			prefix := objabi.PathToPrefix(t.pkg) + "."
			name, ok := strings.CutPrefix(f[2], prefix)
			if !ok {
				return fmt.Errorf("%s: initializer %s is not in package %s", file, f[2], t.pkg)
			}
			in.fns = append(in.fns, &fnInfo{task: len(in.tasks) - 1, pkg: t.pkg, name: name})
			t.n++
		case "effect":
			t := &in.tasks[len(in.tasks)-1]
			i, err := strconv.Atoi(f[1])
			if err != nil || i >= t.n {
				return fmt.Errorf("%s: bad line %q", file, sc.Text())
			}
			fn := in.fns[t.base+i]
			fn.effect = f[2]
			fn.kept = true
			fn.why = f[2]
			if len(f) > 3 {
				fn.arg, _ = strconv.ParseUint(f[3], 10, 64)
			}
			if len(f) > 4 {
				fn.frame = firstFrame(f[4])
				fn.why += " at " + fn.frame
			}
		case "frozen":
			if len(f) > 2 {
				in.frozen[0], _ = strconv.Atoi(f[1])
				in.frozen[1], _ = strconv.Atoi(f[2])
			}
		case "diverged":
			in.diverged = strings.Join(f[1:], " ")
		}
	}
	return sc.Err()
}

// firstFrame is the first frame of an effect's stack outside the
// runtime.
func firstFrame(frames string) string {
	for f := range strings.SplitSeq(frames, ";") {
		if !strings.HasPrefix(f, "runtime.") {
			return f
		}
	}
	return frames
}

func (in *input) readBinary(file string) error {
	f, err := elf.Open(file)
	if err != nil {
		return err
	}
	want := map[string]elf.Machine{"amd64": elf.EM_X86_64, "arm64": elf.EM_AARCH64, "riscv64": elf.EM_RISCV, "loong64": elf.EM_LOONGARCH, "ppc64le": elf.EM_PPC64, "s390x": elf.EM_S390}
	if m, ok := want[runtime.GOARCH]; !ok || f.Machine != m || f.Class != elf.ELFCLASS64 {
		return fmt.Errorf("%s: a capture is for %s, this tool's architecture", file, runtime.GOARCH)
	}
	for _, s := range f.Sections {
		if s.Flags&elf.SHF_ALLOC == 0 || s.Size == 0 {
			continue
		}
		sec := section{addr: s.Addr, size: s.Size, exec: s.Flags&elf.SHF_EXECINSTR != 0, write: s.Flags&elf.SHF_WRITE != 0}
		if s.Type != elf.SHT_NOBITS && !sec.exec && !sec.write {
			sec.prog = s
		}
		if s.Type != elf.SHT_NOBITS && sec.exec {
			sec.code = s
		}
		in.secs = append(in.secs, sec)
	}
	sort.Slice(in.secs, func(a, b int) bool { return in.secs[a].addr < in.secs[b].addr })
	return nil
}

func (in *input) section(a uint64) *section {
	i := sort.Search(len(in.secs), func(i int) bool { return in.secs[i].addr+in.secs[i].size > a })
	if i < len(in.secs) && in.secs[i].addr <= a {
		return &in.secs[i]
	}
	return nil
}

func (in *input) readSyms(file string) error {
	data, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	for line := range strings.SplitSeq(string(data), "\n") {
		f := strings.Split(line, "\t")
		if len(f) < 6 {
			continue
		}
		size, err1 := strconv.ParseUint(f[1], 10, 64)
		addr, err2 := strconv.ParseUint(f[4], 10, 64)
		if err1 != nil || err2 != nil {
			return fmt.Errorf("%s: bad line %q", file, line)
		}
		// DWARF's values are offsets in sections that are not loaded,
		// and a symbol in a section of the other kind holds no address.
		sec := in.section(addr)
		if addr == 0 || sec == nil || strings.HasPrefix(f[2], "SDWARF") || sec.exec != strings.HasPrefix(f[2], "STEXT") {
			continue
		}
		gt := f[5]
		if gt == "-" {
			gt = ""
		}
		in.syms = append(in.syms, symInfo{name: f[0], size: size, kind: f[2], pkg: f[3], addr: addr, gotype: gt})
	}
	sort.SliceStable(in.syms, func(a, b int) bool { return in.syms[a].addr < in.syms[b].addr })
	for i, s := range in.syms {
		if _, ok := in.byName[s.name]; !ok && s.name != "" {
			in.byName[s.name] = i
		}
	}
	return nil
}

// symAt returns the symbol holding address a, and a's offset in it.
func (in *input) symAt(a uint64) (*symInfo, uint64) {
	i := sort.Search(len(in.syms), func(i int) bool { return in.syms[i].addr > a })
	// Symbols may share an address; take the last that holds a.
	for j := i - 1; j >= 0 && j >= i-4; j-- {
		if s := &in.syms[j]; s.addr <= a && a < s.addr+max(s.size, 1) {
			return s, a - s.addr
		}
	}
	return nil, 0
}

func (in *input) readMem(file string) error {
	d, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	const magic = "initcapture mem 3\n"
	if !bytes.HasPrefix(d, []byte(magic)) {
		return fmt.Errorf("%s: not a capture's memory", file)
	}
	o := len(magic)
	bad := fmt.Errorf("%s: truncated", file)
	u64 := func() uint64 {
		if o+8 > len(d) {
			o = len(d) + 1
			return 0
		}
		v := binary.LittleEndian.Uint64(d[o:])
		o += 8
		return v
	}
	for first := true; ; first = false {
		base, n, es := u64(), u64(), u64()
		if n == 0 || o+int(n) > len(d) {
			break
		}
		heap := !first && es != decoded
		in.regions = append(in.regions, region{base: base, n: n, elemsize: es, data: d[o : o+int(n)], heap: heap})
		if heap {
			if in.heapLo == 0 || base < in.heapLo {
				in.heapLo = base
			}
			in.heapHi = max(in.heapHi, base+n)
		}
		o += int(n)
	}
	for range u64() {
		it, inter, typ := u64(), u64(), u64()
		in.itabs[it] = [2]uint64{inter, typ}
	}
	fnOf := func(v uint64) int32 {
		t := int(v >> 32)
		if t >= len(in.tasks) {
			return -1
		}
		return int32(in.tasks[t].base + int(uint32(v)))
	}
	na := u64()
	in.allocs = make([]allocRec, 0, min(na, uint64(len(d))/32))
	for i := range na {
		a := allocRec{addr: u64(), size: u64(), typ: u64(), seq: i}
		a.fn = fnOf(u64())
		in.allocs = append(in.allocs, a)
	}
	nw := u64()
	in.writes = make([]writeRec, 0, min(nw, uint64(len(d))/32))
	for range nw {
		w := writeRec{fn: fnOf(u64())}
		w.addr, w.old, w.nw = u64(), u64(), u64()
		in.writes = append(in.writes, w)
	}
	if o != len(d) {
		return bad
	}
	sort.Slice(in.regions, func(a, b int) bool { return in.regions[a].base < in.regions[b].base })
	sort.Slice(in.allocs, func(a, b int) bool { return in.allocs[a].addr < in.allocs[b].addr })
	for _, w := range in.writes {
		// Undone, a write to the memory an object later took would
		// change the object.
		if o, _ := in.object(w.addr); o != nil && o.fn > w.fn {
			return fmt.Errorf("%s: a write at %#x before its object was allocated", file, w.addr)
		}
	}
	return nil
}

func (in *input) region(a uint64) *region {
	i := sort.Search(len(in.regions), func(i int) bool { return in.regions[i].base+in.regions[i].n > a })
	if i < len(in.regions) && in.regions[i].base <= a {
		return &in.regions[i]
	}
	return nil
}

// bytes returns the n bytes at a, as the capture left them, or nil.
func (in *input) bytes(a, n uint64) []byte {
	if r := in.region(a); r != nil {
		if a+n <= r.base+r.n {
			return r.data[a-r.base : a-r.base+n]
		}
		return nil
	}
	s := in.section(a)
	if s == nil || s.prog == nil || a+n > s.addr+s.size {
		return nil
	}
	if s.data == nil {
		d, err := s.prog.Data()
		if err != nil {
			return nil
		}
		s.data = d
	}
	return s.data[a-s.addr : a-s.addr+n]
}

// text fills b with the code at a.
func (in *input) text(a uint64, b []byte) bool {
	s := in.section(a)
	if s == nil || s.code == nil || a+uint64(len(b)) > s.addr+s.size {
		return false
	}
	_, err := s.code.ReadAt(b, int64(a-s.addr))
	return err == nil
}

func (in *input) word(a uint64) (uint64, bool) {
	b := in.bytes(a, 8)
	if b == nil {
		return 0, false
	}
	return binary.LittleEndian.Uint64(b), true
}

// object returns the object allocated at or holding a, and its end.
func (in *input) object(a uint64) (*allocRec, uint64) {
	i := sort.Search(len(in.allocs), func(i int) bool { return in.allocs[i].addr > a })
	if i == 0 {
		return nil, 0
	}
	o := &in.allocs[i-1]
	r := in.region(o.addr)
	if r == nil || !r.heap {
		return nil, 0
	}
	var end uint64
	if o.size == 0 {
		// A tiny object: to the next one or the end of its block.
		end = (o.addr + 16) &^ 15
		if i < len(in.allocs) {
			end = min(end, in.allocs[i].addr)
		}
	} else {
		es := r.elemsize
		if es == 0 || es >= r.n {
			es = r.n
		}
		slot := r.base + (o.addr-r.base)/es*es
		// A frozen object a run laid out alone is in a span larger than
		// it.
		end = min(slot+es, o.addr+o.size)
	}
	if a >= end {
		return nil, 0
	}
	return o, end
}

func (in *input) isHeap(v uint64) bool { return v >= in.heapLo && v < in.heapHi }
