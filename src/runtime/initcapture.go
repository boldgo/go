// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import (
	"internal/goarch"
	"internal/runtime/sys"
	"unsafe"
)

// A capture binary runs the program's initializers and reports, for each
// initializer function, the first thing it did that reads or changes the
// machine, the process or the runtime, which an image of the state the
// initializers leave cannot hold. The linker's -initcapture flag sets
// initCapture to the file the report goes to, and routes the program's
// calls of the functions that do such things to the capture wrappers. The
// program stops before main.main.
var initCapture string

type captureKind uint8

const (
	capSyscall captureKind = 1 + iota
	capClock
	capRandom
	capEnviron
	capMachine
	capCallers
	capGoroutine
	capTimer
	capSignal
	capFinalizer
	capThread
	capCgo
	capExit
	capGodebug
	capCode
	capState
	capFrozen
)

var captureKinds = [...]string{"", "syscall", "clock", "random", "environ", "machine", "callers", "goroutine", "timer", "signal", "finalizer", "thread", "cgo", "exit", "godebug", "code", "state", "frozen"}

// captureText and captureLabels, which the linker sets, hold page-aligned
// ranges: of the code that reads the machine, by its own instructions or
// from state that holds what was read, and of the state that holds what the
// process was started with. While an initializer function that did nothing
// else yet runs, a capture keeps them closed, and its first touch of them
// is what it did.
var (
	captureText   [2]uintptr
	captureLabels [4][2]uintptr
)

type captureEffect struct {
	kind captureKind
	arg  uintptr
	n    int
	pcs  [16]uintptr
}

// A captureKid is a goroutine the running initializer function started.
type captureKid struct {
	g    *g
	goid uint64
	n    int
	pcs  [16]uintptr
}

type captureTask struct {
	t             *initTask
	start, end    int64
	allocs, bytes uint64
	effects       []captureEffect // by initializer function
}

var capture struct {
	on     bool
	closed bool
	g      *g
	fn     uint32
	cur    *captureTask
	tasks  []*captureTask
	kids   []captureKid
}

// captureBegin starts the capture, which is the same every run: with the
// fixed seed randinit uses, one P, no collections, and no preemption, so
// that goroutines run only where this one blocks.
func captureBegin() {
	GOMAXPROCS(1)
	setGCPercent(-1)
	debug.asyncpreemptoff = 1
	capture.on = true
	capture.g = getg()
	inittrace.id = getg().goid
	inittrace.active = true
	debug.malloc = true
	capture.kids = make([]captureKid, 0, 64)
	captureMemBegin()
	captureFreezeBegin()
}

func captureStart(t *initTask) {
	c := &captureTask{t: t, effects: make([]captureEffect, t.nfns)}
	capture.tasks = append(capture.tasks, c)
	c.allocs, c.bytes = inittrace.allocs, inittrace.bytes
	c.start = nanotime()
	capture.fn = 0
	capture.cur = c
}

func captureFn(i uint32) {
	capture.fn = i
	capture.kids = capture.kids[:0]
	// The function draws the same random numbers every run, whatever the
	// scheduler drew before it, which varies with timing: maps' seeds,
	// and when a type assertion grows its cache.
	mp := getg().m
	mp.chacha8.Init64([4]uint64{1, uint64(len(capture.tasks)), uint64(i)})
	mp.cheaprand = uint32(rand())
	mp.cheaprand64 = rand()
	// The function's tiny objects start a block of their own: what ran
	// before, such as the copy of the environment, varies from run to run
	// and would change which of them share a block.
	if c := getMCache(mp); c != nil {
		c.tiny, c.tinyoffset = 0, 0
	}
	captureMemFn()
	captureFreezeFn()
	captureProtect(true)
}

// captureFnDone records, for an initializer function that did nothing
// else, a goroutine it started that has not exited, which it leaves to the
// program.
func captureFnDone() {
	captureProtect(false)
	captureMemFnDone()
	e := &capture.cur.effects[capture.fn]
	for i := range capture.kids {
		k := &capture.kids[i]
		if e.kind == 0 && k.g.goid == k.goid && readgstatus(k.g) != _Gdead {
			e.kind, e.n, e.pcs = capGoroutine, k.n, k.pcs
		}
	}
	capture.kids = capture.kids[:0]
}

// captureOurs reports whether gp runs for the running initializer
// function: it is the goroutine running the initializers, or one the
// function started.
//
//go:nosplit
func captureOurs(gp *g) bool {
	if gp == capture.g {
		return true
	}
	for i := range capture.kids {
		if k := &capture.kids[i]; k.g == gp && k.goid == gp.goid {
			return true
		}
	}
	return false
}

func captureEnd() {
	c := capture.cur
	c.end = nanotime()
	c.allocs = inittrace.allocs - c.allocs
	c.bytes = inittrace.bytes - c.bytes
	capture.cur = nil
}

// captureNote records that the running initializer function did something
// of kind k, unless it did something already, with the stack of the wrapper
// that calls captureNote.
//
//go:nosplit
func captureNote(k captureKind, arg uintptr) {
	gp := getg()
	c := capture.cur
	if c == nil || !captureOurs(gp) {
		return
	}
	e := &c.effects[capture.fn]
	if e.kind != 0 {
		return
	}
	e.kind, e.arg = k, arg
	captureProtect(false)
	captureFreezeOpen()
	pc, sp := sys.GetCallerPC(), sys.GetCallerSP()
	systemstack(func() {
		var u unwinder
		u.initAt(pc, sp, 0, gp, unwindSilentErrors)
		e.n = tracebackPCs(&u, 0, e.pcs[:])
	})
}

// captureReport writes the report and exits.
func captureReport(code int32) {
	captureProtect(false)
	capture.on = false
	capture.cur = nil
	var b []byte
	var sbuf [24]byte
	num := func(v uint64) {
		b = append(b, itoa(sbuf[:], v)...)
	}
	for _, c := range capture.tasks {
		first := add(unsafe.Pointer(c.t), 8)
		pkg := funcpkgpath(findfunc(*(*uintptr)(first)))
		b = append(b, "init\t"...)
		b = append(b, pkg...)
		b = append(b, '\t')
		num(uint64(c.start - runtimeInitTime))
		b = append(b, '\t')
		if c.end != 0 {
			num(uint64(c.end - c.start))
		} else {
			b = append(b, '-')
		}
		b = append(b, '\t')
		num(c.allocs)
		b = append(b, '\t')
		num(c.bytes)
		b = append(b, '\n')
		for i := range c.effects {
			fn := *(*uintptr)(add(first, uintptr(i)*goarch.PtrSize))
			b = append(b, "fn\t"...)
			num(uint64(i))
			b = append(b, '\t')
			b = append(b, funcname(findfunc(fn))...)
			b = append(b, '\n')
			e := &c.effects[i]
			if e.kind == 0 {
				continue
			}
			b = append(b, "effect\t"...)
			num(uint64(i))
			b = append(b, '\t')
			b = append(b, captureKinds[e.kind]...)
			b = append(b, '\t')
			num(uint64(e.arg))
			b = append(b, '\t')
			frames := CallersFrames(e.pcs[:e.n])
			for k := 0; ; k++ {
				f, more := frames.Next()
				if k > 0 {
					b = append(b, ';')
				}
				b = append(b, f.Function...)
				if !more {
					break
				}
			}
			b = append(b, '\n')
		}
	}
	b = captureFreezeReport(b)
	b = append(b, "exit\t"...)
	num(uint64(code))
	b = append(b, '\n')
	captureWrite(b)
	captureMemDump()
	exit(code)
}
