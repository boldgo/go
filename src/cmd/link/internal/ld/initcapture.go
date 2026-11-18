// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"bufio"
	"cmd/link/internal/loader"
	"cmd/link/internal/sym"
	"math"
	"os"
	"strconv"
	"strings"
)

// A capture binary (-initcapture) runs the program's initializers and
// writes a report of what each did that reads or changes the machine, the
// process or the runtime, which an init image cannot hold. The linker
// routes the program's calls of the functions that do such things to
// wrappers in the runtime that note them.

type captureHook struct {
	fn, wrapper string
	// from lists the packages whose calls go to the wrapper; if it is
	// nil, all but the runtime's do.
	from []string
}

var captureHooks = []captureHook{
	{"internal/runtime/syscall/linux.Syscall6", "runtime.captureSyscall6", nil},
	{"syscall.rawSyscallNoError", "runtime.captureRawSyscallNoError", nil},
	// The compiler seeds maps with runtime.rand.
	{"runtime.rand", "runtime.captureRand", []string{"math/rand", "math/rand/v2", "hash/maphash", "net", "os"}},
	{"runtime.randn", "runtime.captureRandn", nil},
	{"runtime.cheaprand", "runtime.captureCheaprand", nil},
	{"runtime.cheaprand64", "runtime.captureCheaprand64", nil},
	{"runtime.cheaprandn", "runtime.captureCheaprandn", nil},
	{"runtime.fastrand", "runtime.captureFastrand", nil},
	{"runtime.fastrandn", "runtime.captureFastrandn", nil},
	{"runtime.fastrand64", "runtime.captureFastrand64", nil},
	{"runtime.vgetrandom", "runtime.captureVgetrandom", nil},
	{"runtime.nanotime", "runtime.captureNanotime", nil},
	{"time.runtimeNow", "runtime.captureRuntimeNow", nil},
	{"time.runtimeNano", "runtime.captureRuntimeNano", nil},
	{"time.now", "runtime.captureNow", nil},
	{"crypto/internal/fips140deps/time.monoTime", "runtime.captureMonoTime", nil},
	{"time.Sleep", "runtime.captureSleep", nil},
	{"time.newTimer", "runtime.captureNewTimer", nil},
	{"syscall.runtime_envs", "runtime.captureEnvs", nil},
	// syscall copies the environment once, in its own initializer.
	{"syscall.Getenv", "syscall.captureGetenv", nil},
	{"syscall.Environ", "syscall.captureEnviron", nil},
	{"internal/godebug.(*Setting).Value", "internal/godebug.captureValue", nil},
	{"runtime.cputicks", "runtime.captureCputicks", nil},
	{"os.runtime_args", "runtime.captureArgs", nil},
	{"syscall.Getpagesize", "runtime.captureGetpagesize", nil},
	{"syscall.runtimeSetenv", "runtime.captureSetenv", nil},
	{"syscall.runtimeUnsetenv", "runtime.captureUnsetenv", nil},
	{"runtime.getAuxv", "runtime.captureGetAuxv", nil},
	{"runtime.GOROOT", "runtime.captureGOROOT", nil},
	{"internal/godebug.setUpdate", "runtime.captureSetUpdate", nil},
	{"internal/godebug.setNewIncNonDefault", "runtime.captureSetNewIncNonDefault", nil},
	{"internal/godebug.registerMetric", "runtime.captureRegisterMetric", nil},
	{"runtime.GOMAXPROCS", "runtime.captureGOMAXPROCS", nil},
	{"runtime.NumCPU", "runtime.captureNumCPU", nil},
	{"runtime.NumGoroutine", "runtime.captureNumGoroutine", nil},
	{"runtime.NumCgoCall", "runtime.captureNumCgoCall", nil},
	{"runtime.ReadMemStats", "runtime.captureReadMemStats", nil},
	{"runtime/debug.setGCPercent", "runtime.captureSetGCPercent", nil},
	{"runtime/debug.setMemoryLimit", "runtime.captureSetMemoryLimit", nil},
	{"runtime.SetBlockProfileRate", "runtime.captureSetBlockProfileRate", nil},
	{"runtime.SetMutexProfileFraction", "runtime.captureSetMutexProfileFraction", nil},
	{"runtime.Caller", "runtime.captureCaller", nil},
	{"runtime.Callers", "runtime.captureCallers", nil},
	{"runtime.Stack", "runtime.captureStack", nil},
	{"runtime.newproc", "runtime.captureNewproc", nil},
	{"runtime.LockOSThread", "runtime.captureLockOSThread", nil},
	{"runtime.cgocall", "runtime.captureCgocall", nil},
	{"runtime.SetFinalizer", "runtime.captureSetFinalizer", nil},
	{"runtime.addCleanup", "runtime.captureAddCleanup", nil},
	{"weak.runtime_registerWeakPointer", "runtime.captureRegisterWeakPointer", nil},
	{"sync.runtime_registerPoolCleanup", "runtime.captureRegisterPoolCleanup", nil},
	{"internal/poll.runtime_pollServerInit", "runtime.capturePollServerInit", nil},
	{"internal/poll.runtime_pollOpen", "runtime.capturePollOpen", nil},
	{"os/signal.signal_enable", "runtime.captureSignalEnable", nil},
	{"os/signal.signal_disable", "runtime.captureSignalDisable", nil},
	{"os/signal.signal_ignore", "runtime.captureSignalIgnore", nil},
	{"os.sigpipe", "runtime.captureSigpipe", nil},
	{"syscall.Exit", "runtime.captureExit", nil},
}

func runtimeOwn(pkg string) bool {
	return pkg == "runtime" || strings.HasPrefix(pkg, "internal/runtime/")
}

// captureExcept lists, by function, packages whose calls keep going to it.
var captureExcept = map[string][]string{
	// sync.Pool sizes its per-P array by it; an image holds no pool's
	// contents.
	"runtime.GOMAXPROCS": {"sync"},
}

// captureTo, in a capture link, returns the wrapper that a call from s to
// rs goes to instead, or 0.
var captureTo func(s, rs loader.Sym) loader.Sym

// captureRoots returns the capture wrappers, for dead code elimination.
func captureRoots() []string {
	var names []string
	for _, h := range captureHooks {
		names = append(names, h.wrapper)
	}
	return names
}

// initCapture sets up the routing of calls to the capture wrappers.
func (ctxt *Link) initCapture() {
	if *flagInitImage != "" {
		Exitf("-initcapture and -initimage are exclusive")
	}
	if !ctxt.IsLinux() {
		Exitf("-initcapture is supported on linux only")
	}
	ldr := ctxt.loader
	type route struct {
		wrapper      loader.Sym
		from, except map[string]bool
	}
	routes := map[loader.Sym]route{}
	for _, h := range captureHooks {
		fn := ldr.Lookup(h.fn, abiInternalVer)
		if fn == 0 {
			continue
		}
		w := ldr.Lookup(h.wrapper, abiInternalVer)
		if w == 0 {
			Exitf("-initcapture: no %s", h.wrapper)
		}
		r := route{wrapper: w, except: map[string]bool{}}
		for _, p := range captureExcept[h.fn] {
			r.except[p] = true
		}
		if h.from != nil {
			r.from = map[string]bool{}
			for _, p := range h.from {
				r.from[p] = true
			}
		}
		routes[fn] = r
	}
	captureTo = func(s, rs loader.Sym) loader.Sym {
		r, ok := routes[rs]
		if !ok || s == r.wrapper {
			return 0
		}
		pkg := ldr.SymPkg(s)
		if r.from != nil && !r.from[pkg] || r.from == nil && runtimeOwn(pkg) || r.except[pkg] {
			return 0
		}
		return r.wrapper
	}
	addstrdata1(ctxt, "runtime.initCapture="+*flagInitCapture)
}

// capturePage bounds the page size of the targets, as the runtime closes
// what captureLayout lays out by pages.
const capturePage = 64 << 10

// captureLabeled lists the globals that hold what the process was started
// with, which a capture lays out on pages of their own.
var captureLabeled = []string{"os.Args", "time.localLoc"}

// captureLayout gathers at the end of the text the code that reads the
// machine, and lays out each global of captureLabeled on pages of its own,
// for the runtime to close while initializers run: the assembly outside the
// standard library and in its packages that make system calls or read the
// processor, and the functions that read what the processor or the number
// of CPUs was found to be.
func (ctxt *Link) captureLayout() {
	ldr := ctxt.loader
	machine := func(name string) bool {
		return strings.HasPrefix(name, "internal/cpu.") ||
			strings.HasPrefix(name, "golang.org/x/sys/cpu.") ||
			strings.HasPrefix(name, "vendor/golang.org/x/sys/cpu.") ||
			name == "runtime.ncpu"
	}
	seen := map[loader.Sym]bool{}
	code := func(s loader.Sym) bool {
		pkg := ldr.SymPkg(s)
		if runtimeOwn(pkg) {
			return false
		}
		if ldr.IsFromAssembly(s) {
			return !ldr.IsStd(s) || pkg == "syscall" || machine(pkg+".")
		}
		relocs := ldr.Relocs(s)
		for i := 0; i < relocs.Count(); i++ {
			t := relocs.At(i).Sym()
			if t == 0 {
				continue
			}
			m, ok := seen[t]
			if !ok {
				m = machine(ldr.SymName(t))
				seen[t] = m
			}
			if m {
				return true
			}
		}
		return false
	}
	var keep, moved []loader.Sym
	for _, s := range ctxt.Textp {
		if s != 0 && ldr.SymType(s) == sym.STEXT && ldr.SubSym(s) == 0 && !ldr.AttrSubSymbol(s) && code(s) {
			moved = append(moved, s)
		} else {
			keep = append(keep, s)
		}
	}
	var ranges [][2]loader.Sym
	if len(moved) > 0 {
		ldr.SetSymAlign(moved[0], capturePage)
		// What textaddress puts after them starts a page.
		next := loader.Sym(0)
		for _, s := range keep {
			if t := ldr.SymType(s); s != 0 && t > sym.STEXT && (next == 0 || t < ldr.SymType(next)) {
				next = s
			}
		}
		if next != 0 {
			ldr.SetSymAlign(next, capturePage)
		}
		ctxt.Textp = append(keep, moved...)
		captureRange(ctxt, "runtime.captureText", [][2]loader.Sym{{moved[0], moved[len(moved)-1]}})
	}
	for _, name := range captureLabeled {
		s := ldr.Lookup(name, 0)
		if s == 0 || !ldr.AttrReachable(s) {
			continue
		}
		sb := ldr.MakeSymbolUpdater(s)
		sb.SetAlign(capturePage)
		sb.SetSize(Rnd(sb.Size(), capturePage))
		if len(sb.Data()) > 0 {
			sb.SetData(append(sb.Data(), make([]byte, sb.Size()-int64(len(sb.Data())))...))
		}
		ranges = append(ranges, [2]loader.Sym{s, s})
	}
	captureRange(ctxt, "runtime.captureLabels", ranges)
	if *flagCaptureFreeze != "" {
		ctxt.captureFreezeLayout()
	}
}

// captureFreezeRank orders the frozen globals of a capture link last in
// their sections, by the function from which they are frozen.
var captureFreezeRank map[loader.Sym]int32

// captureFreezeLayout lays out the globals the plan freezes, by the
// function from which each is frozen, on pages of their own, and sets
// runtime.captureFrozen to their ranges.
func (ctxt *Link) captureFreezeLayout() {
	ldr := ctxt.loader
	f, err := os.Open(*flagCaptureFreeze)
	if err != nil {
		Exitf("-initcapturefreeze: %v", err)
	}
	defer f.Close()
	byName := map[string]loader.Sym{}
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		if !ldr.AttrReachable(s) {
			continue
		}
		n := ldr.SymName(s)
		if _, dup := byName[n]; dup {
			byName[n] = 0
		} else {
			byName[n] = s
		}
	}
	type key struct {
		kind sym.SymKind
		rank int32
	}
	type group struct{ first, last loader.Sym }
	groups := map[key]*group{}
	var keys []key
	before := func(a, b loader.Sym) bool {
		if sa, sb := ldr.SymSize(a), ldr.SymSize(b); sa != sb {
			return sa < sb
		}
		return a < b
	}
	// The runtime reads its state and that of the packages it imports
	// from any thread, the signal handler's too: none of it is closed.
	rtPkgs := map[string]bool{"runtime/cgo": true}
	var addDeps func(l *sym.Library)
	addDeps = func(l *sym.Library) {
		if l == nil || rtPkgs[l.Pkg] {
			return
		}
		rtPkgs[l.Pkg] = true
		for _, d := range l.Imports {
			addDeps(d)
		}
	}
	addDeps(ctxt.LibraryByPkg["runtime"])
	runtimeState := func(s loader.Sym) bool {
		n := ldr.SymName(s)
		return strings.HasPrefix(n, "runtime.") || strings.HasPrefix(n, "internal/runtime/") || rtPkgs[ldr.SymPkg(s)]
	}
	captureFreezeRank = map[loader.Sym]int32{}
	sc := bufio.NewScanner(f)
	sc.Buffer(nil, 1<<20)
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) != 3 || fs[0] != "g" {
			continue
		}
		from, err := strconv.Atoi(fs[1])
		if err != nil || from < 0 || from >= math.MaxInt32-1 {
			Exitf("-initcapturefreeze: bad line %q", sc.Text())
		}
		s := byName[fs[2]]
		if s == 0 || ldr.SymSize(s) == 0 || runtimeState(s) {
			continue
		}
		switch k := ldr.SymType(s); k {
		case sym.SNOPTRDATA, sym.SNOPTRDATAFIPS, sym.SDATA, sym.SDATAFIPS, sym.SBSS, sym.SNOPTRBSS:
			if _, ok := captureFreezeRank[s]; ok {
				continue
			}
			r := int32(from) + 1
			captureFreezeRank[s] = r
			kk := key{k, r}
			g := groups[kk]
			if g == nil {
				g = &group{s, s}
				groups[kk] = g
				keys = append(keys, kk)
			}
			if before(s, g.first) {
				g.first = s
			}
			if before(g.last, s) {
				g.last = s
			}
		}
	}
	if err := sc.Err(); err != nil {
		Exitf("-initcapturefreeze: %v", err)
	}
	if len(keys) == 0 {
		return
	}
	// The groups start pages, and so does a symbol after the last of a
	// section.
	padded := map[sym.SymKind]bool{}
	for _, k := range keys {
		ldr.SetSymAlign(groups[k].first, capturePage)
		if padded[k.kind] {
			continue
		}
		padded[k.kind] = true
		pad := ldr.CreateSymForUpdate("go:initcapture.pad."+k.kind.String(), 0)
		pad.SetType(k.kind)
		pad.SetSize(1)
		pad.SetAlign(capturePage)
		pad.SetReachable(true)
		captureFreezeRank[pad.Sym()] = math.MaxInt32
	}
	tab := ldr.CreateSymForUpdate("go:initcapture.frozen", 0)
	tab.SetType(sym.SNOPTRDATA)
	tab.SetReachable(true)
	ps := int64(ctxt.Arch.PtrSize)
	for _, k := range keys {
		g := groups[k]
		tab.AddUint(ctxt.Arch, uint64(k.rank-1))
		tab.AddAddrPlus(ctxt.Arch, g.first, 0)
		tab.AddAddrPlus(ctxt.Arch, g.last, ldr.SymSize(g.last))
	}
	s := ldr.Lookup("runtime.captureFrozen", 0)
	if s == 0 || ldr.SymSize(s) != 3*ps {
		Exitf("-initcapturefreeze: no runtime.captureFrozen")
	}
	sb := ldr.MakeSymbolUpdater(s)
	sb.SetType(sym.SNOPTRDATA)
	sb.SetData(make([]byte, sb.Size()))
	sb.ResetRelocs()
	sb.SetAddrPlus(ctxt.Arch, 0, tab.Sym(), 0)
	n := uint64(3 * len(keys))
	sb.SetUint(ctxt.Arch, ps, n)
	sb.SetUint(ctxt.Arch, 2*ps, n)
}

// captureRange sets the runtime's array name to the address ranges from
// the start of each first symbol to the end of each second.
func captureRange(ctxt *Link, name string, ranges [][2]loader.Sym) {
	ldr := ctxt.loader
	s := ldr.Lookup(name, 0)
	if s == 0 || len(ranges) == 0 {
		return
	}
	sb := ldr.MakeSymbolUpdater(s)
	n := int64(len(ranges)) * 2 * int64(ctxt.Arch.PtrSize)
	if n > sb.Size() {
		Exitf("-initcapture: %s holds %d bytes, not %d", name, sb.Size(), n)
	}
	sb.SetType(sym.SNOPTRDATA)
	sb.SetData(make([]byte, sb.Size()))
	sb.SetReadOnly(false)
	sb.ResetRelocs()
	for i, r := range ranges {
		off := int64(i) * 2 * int64(ctxt.Arch.PtrSize)
		sb.SetAddrPlus(ctxt.Arch, off, r[0], 0)
		sb.SetAddrPlus(ctxt.Arch, off+int64(ctxt.Arch.PtrSize), r[1], ldr.SymSize(r[1]))
	}
}

// captureTextEnd, after textaddress, ends the text on a page, so that the
// runtime can close the last of it. The symbols textaddress aligned to
// pages are at their addresses already; the sections they are in must not
// move to align them again.
func (ctxt *Link) captureTextEnd() {
	for _, sect := range Segtext.Sections {
		if sect.Align == capturePage {
			sect.Align = int32(Funcalign)
		}
	}
	sect := Segtext.Sections[len(Segtext.Sections)-1]
	sect.Length = uint64(Rnd(int64(sect.Vaddr+sect.Length), capturePage)) - sect.Vaddr
}
