// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import (
	"internal/runtime/sys"
	"internal/runtime/syscall/linux"
	"unsafe"
)

// The capture wrappers. The linker's table in cmd/link/internal/ld,
// captureHooks, names the function each stands in for.

func captureWrite(b []byte) {
	name := append([]byte(initCapture), 0)
	fd := open(&name[0], _O_WRONLY|_O_CREAT|_O_TRUNC, 0o644)
	if fd < 0 {
		throw("initcapture: cannot create the report")
	}
	for len(b) > 0 {
		n := write1(uintptr(fd), unsafe.Pointer(&b[0]), int32(min(len(b), 1<<20)))
		if n <= 0 {
			throw("initcapture: cannot write the report")
		}
		b = b[n:]
	}
	closefd(fd)
}

//go:uintptrkeepalive
//go:nosplit
func captureSyscall6(num, a1, a2, a3, a4, a5, a6 uintptr) (r1, r2, errno uintptr) {
	captureNote(capSyscall, num)
	return linux.Syscall6(num, a1, a2, a3, a4, a5, a6)
}

//go:uintptrkeepalive
//go:nosplit
func captureRawSyscallNoError(trap, a1, a2, a3 uintptr) (r1, r2 uintptr) {
	captureNote(capSyscall, trap)
	r1, r2, _ = linux.Syscall6(trap, a1, a2, a3, 0, 0, 0)
	return
}

//go:nosplit
func captureRand() uint64 {
	captureNote(capRandom, 0)
	return rand()
}

//go:nosplit
func captureRandn(n uint32) uint32 {
	captureNote(capRandom, 0)
	return randn(n)
}

//go:nosplit
func captureCheaprand() uint32 {
	captureNote(capRandom, 0)
	return cheaprand()
}

//go:nosplit
func captureCheaprand64() int64 {
	captureNote(capRandom, 0)
	return cheaprand64()
}

//go:nosplit
func captureCheaprandn(n uint32) uint32 {
	captureNote(capRandom, 0)
	return cheaprandn(n)
}

func captureFastrand() uint32 {
	captureNote(capRandom, 0)
	return legacy_fastrand()
}

func captureFastrandn(n uint32) uint32 {
	captureNote(capRandom, 0)
	return legacy_fastrandn(n)
}

func captureFastrand64() uint64 {
	captureNote(capRandom, 0)
	return legacy_fastrand64()
}

func captureVgetrandom(p []byte, flags uint32) (int, bool) {
	captureNote(capRandom, 0)
	return vgetrandom(p, flags)
}

//go:nosplit
func captureNanotime() int64 {
	captureNote(capClock, 0)
	return nanotime()
}

//go:nosplit
func captureCputicks() int64 {
	captureNote(capClock, 0)
	return cputicks()
}

func captureRuntimeNow() (int64, int32, int64) {
	captureNote(capClock, 0)
	return time_runtimeNow()
}

func captureRuntimeNano() int64 {
	captureNote(capClock, 0)
	return time_runtimeNano()
}

func captureNow() (int64, int32, int64) {
	captureNote(capClock, 0)
	return time_now()
}

func captureMonoTime() int64 {
	captureNote(capClock, 0)
	return crypto_internal_fips140deps_time_monoTime()
}

func captureSleep(ns int64) {
	captureNote(capTimer, 0)
	timeSleep(ns)
}

func captureNewTimer(when, period int64, f func(arg any, seq uintptr, delay int64), arg any, c *hchan) *timeTimer {
	captureNote(capTimer, 0)
	return newTimer(when, period, f, arg, c)
}

func captureEnvs() []string {
	captureNote(capEnviron, 0)
	return syscall_runtime_envs()
}

func captureArgs() []string {
	captureNote(capEnviron, 0)
	return os_runtime_args()
}

func captureGetpagesize() int {
	captureNote(capEnviron, 0)
	return syscall_Getpagesize()
}

func captureSetenv(key, value string) {
	captureNote(capEnviron, 0)
	syscall_runtimeSetenv(key, value)
}

func captureUnsetenv(key string) {
	captureNote(capEnviron, 0)
	syscall_runtimeUnsetenv(key)
}

func captureGetAuxv() []uintptr {
	captureNote(capEnviron, 0)
	return getAuxv()
}

func captureGOROOT() string {
	captureNote(capEnviron, 0)
	return GOROOT()
}

func captureSetUpdate(update func(string, string)) {
	captureNote(capGodebug, 0)
	godebug_setUpdate(update)
}

func captureSetNewIncNonDefault(newIncNonDefault func(string) func()) {
	captureNote(capGodebug, 0)
	godebug_setNewIncNonDefault(newIncNonDefault)
}

func captureRegisterMetric(name string, read func() uint64) {
	captureNote(capGodebug, 0)
	godebug_registerMetric(name, read)
}

func captureGOMAXPROCS(n int) int {
	captureNote(capMachine, 0)
	return GOMAXPROCS(n)
}

func captureNumCPU() int {
	captureNote(capMachine, 0)
	return NumCPU()
}

func captureNumGoroutine() int {
	captureNote(capMachine, 0)
	return NumGoroutine()
}

func captureNumCgoCall() int64 {
	captureNote(capMachine, 0)
	return NumCgoCall()
}

func captureReadMemStats(m *MemStats) {
	captureNote(capMachine, 0)
	ReadMemStats(m)
}

func captureSetGCPercent(in int32) int32 {
	captureNote(capMachine, 0)
	return setGCPercent(in)
}

func captureSetMemoryLimit(in int64) int64 {
	captureNote(capMachine, 0)
	return setMemoryLimit(in)
}

func captureSetBlockProfileRate(rate int) {
	captureNote(capMachine, 0)
	SetBlockProfileRate(rate)
}

func captureSetMutexProfileFraction(rate int) int {
	captureNote(capMachine, 0)
	return SetMutexProfileFraction(rate)
}

func captureCaller(skip int) (uintptr, string, int, bool) {
	captureNote(capCallers, 0)
	return Caller(skip + 1)
}

func captureCallers(skip int, pc []uintptr) int {
	captureNote(capCallers, 0)
	return Callers(skip+1, pc)
}

func captureStack(buf []byte, all bool) int {
	captureNote(capCallers, 0)
	return Stack(buf, all)
}

// captureProtect closes or opens the ranges of captureText and
// captureLabels.
//
//go:nosplit
func captureProtect(close bool) {
	if capture.closed == close {
		return
	}
	capture.closed = close
	text, state := uintptr(_PROT_READ|_PROT_EXEC), uintptr(_PROT_READ|_PROT_WRITE)
	if close {
		text, state = _PROT_READ, _PROT_NONE
	}
	if r := captureText; r[0] != r[1] {
		linux.Syscall6(linux.SYS_MPROTECT, r[0], r[1]-r[0], text, 0, 0, 0)
	}
	for _, r := range captureLabels {
		if r[0] != r[1] {
			linux.Syscall6(linux.SYS_MPROTECT, r[0], r[1]-r[0], state, 0, 0, 0)
		}
	}
}

// captureFault reports whether the fault c describes is a touch of a
// closed range; if so, it records it for the running initializer
// function, with the stack of gp, which touched it, and opens them. A
// touch of frozen state by another goroutine counts for the function too.
//
//go:nowritebarrierrec
func captureFault(c *sigctxt, gp *g) bool {
	a := c.fault()
	var k captureKind
	if captureFrozenAt(a) {
		k = capFrozen
	} else if !capture.closed {
		return false
	}
	if a >= captureText[0] && a < captureText[1] {
		k = capCode
	}
	for _, r := range captureLabels {
		if a >= r[0] && a < r[1] {
			k = capState
		}
	}
	if k == 0 {
		return false
	}
	if t := capture.cur; t != nil {
		e := &t.effects[capture.fn]
		if e.kind == 0 {
			e.kind, e.arg = k, a
			if sp := c.sigsp(); gp != nil && sp >= gp.stack.lo && sp < gp.stack.hi {
				var u unwinder
				u.initAt(c.sigpc(), sp, c.siglr(), gp, unwindSilentErrors|unwindTrap)
				e.n = tracebackPCs(&u, 0, e.pcs[:])
			}
		}
	}
	captureProtect(false)
	captureFreezeOpen()
	return true
}

//go:linkname syscall_runtime_captureEnviron syscall.runtime_captureEnviron
func syscall_runtime_captureEnviron() { captureNote(capEnviron, 0) }

//go:linkname godebug_runtime_captureGodebug internal/godebug.runtime_captureGodebug
func godebug_runtime_captureGodebug() { captureNote(capGodebug, 0) }

// captureNewproc starts a goroutine and, in an initializer function,
// notes it, with the stack that started it; newproc leaves it in runnext.
func captureNewproc(fn *funcval) {
	newproc(fn)
	gp := getg()
	ng := gp.m.p.ptr().runnext.ptr()
	if capture.cur == nil || ng == nil {
		return
	}
	k := captureKid{g: ng, goid: ng.goid}
	pc, sp := sys.GetCallerPC(), sys.GetCallerSP()
	systemstack(func() {
		var u unwinder
		u.initAt(pc, sp, 0, gp, unwindSilentErrors)
		k.n = tracebackPCs(&u, 0, k.pcs[:])
	})
	capture.kids = append(capture.kids, k)
}

func captureLockOSThread() {
	captureNote(capThread, 0)
	LockOSThread()
}

//go:nosplit
func captureCgocall(fn, arg unsafe.Pointer) int32 {
	captureNote(capCgo, 0)
	return cgocall(fn, arg)
}

func captureSetFinalizer(obj any, finalizer any) {
	captureNote(capFinalizer, 0)
	SetFinalizer(obj, finalizer)
}

func captureAddCleanup(p unsafe.Pointer, c cleanupFn) uint64 {
	captureNote(capFinalizer, 0)
	return addCleanup(p, c)
}

func captureRegisterWeakPointer(p unsafe.Pointer) unsafe.Pointer {
	captureNote(capFinalizer, 0)
	return internal_weak_runtime_registerWeakPointer(p)
}

func captureRegisterPoolCleanup(f func()) {
	captureNote(capFinalizer, 0)
	sync_runtime_registerPoolCleanup(f)
}

func capturePollServerInit() {
	captureNote(capSyscall, 0)
	poll_runtime_pollServerInit()
}

func capturePollOpen(fd uintptr) (*pollDesc, int) {
	captureNote(capSyscall, 0)
	return poll_runtime_pollOpen(fd)
}

func captureSignalEnable(s uint32) {
	captureNote(capSignal, uintptr(s))
	signal_enable(s)
}

func captureSignalDisable(s uint32) {
	captureNote(capSignal, uintptr(s))
	signal_disable(s)
}

func captureSignalIgnore(s uint32) {
	captureNote(capSignal, uintptr(s))
	signal_ignore(s)
}

func captureSigpipe() {
	captureNote(capSignal, 0)
	os_sigpipe()
}

func captureExit(code int) {
	captureNote(capExit, uintptr(code))
	captureReport(int32(code))
}
