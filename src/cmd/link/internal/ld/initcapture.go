// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/link/internal/loader"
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
		wrapper loader.Sym
		from    map[string]bool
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
		r := route{wrapper: w}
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
		if r.from != nil && !r.from[pkg] || r.from == nil && runtimeOwn(pkg) {
			return 0
		}
		return r.wrapper
	}
	addstrdata1(ctxt, "runtime.initCapture="+*flagInitCapture)
}
