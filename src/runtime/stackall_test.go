// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime_test

import (
	"bytes"
	"io"
	"regexp"
	"runtime"
	"runtime/pprof"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

//go:noinline
func stackAllParked(ch chan int) {
	<-ch
}

// Stack(buf, true) formats other goroutines while they run (each as it
// was when the world was stopped), so check its output while goroutines
// start, run, exit and wake each other, and profiles and collections run.
func TestStackAllWhileRunning(t *testing.T) {
	const parked = 200
	park := make(chan int)
	var wg sync.WaitGroup
	for range parked {
		wg.Add(1)
		go func() {
			defer wg.Done()
			stackAllParked(park)
		}()
	}
	defer func() {
		close(park)
		wg.Wait()
	}()

	header := regexp.MustCompile(`(?m)^goroutine (\d+) \[([^\]]*)\]:$`)
	buf := make([]byte, 1<<20)
	blocked := func(out string) int {
		n := 0
		for _, g := range strings.Split(out, "\n\n") {
			if m := header.FindStringSubmatch(g); m != nil && m[2] == "chan receive" && strings.Contains(g, "runtime_test.stackAllParked(") {
				n++
			}
		}
		return n
	}
	for blocked(string(buf[:runtime.Stack(buf, true)])) < parked {
		time.Sleep(time.Millisecond)
	}

	var stop atomic.Bool
	var bg sync.WaitGroup
	defer func() {
		stop.Store(true)
		bg.Wait()
	}()
	for range 4 {
		bg.Add(1)
		go func() {
			defer bg.Done()
			a, b := make(chan int), make(chan int)
			go func() {
				for v := range a {
					b <- v
				}
				close(b)
			}()
			for i := 0; !stop.Load(); i++ {
				a <- i
				<-b
				done := make(chan bool)
				go func() { done <- true }()
				<-done
			}
			close(a)
			for range b {
			}
		}()
	}
	bg.Add(2)
	go func() {
		defer bg.Done()
		for !stop.Load() {
			runtime.GC()
		}
	}()
	go func() {
		defer bg.Done()
		p := pprof.Lookup("goroutine")
		for !stop.Load() {
			p.WriteTo(io.Discard, 0)
		}
	}()

	iters := 50
	if testing.Short() {
		iters = 10
	}
	for range iters {
		n := runtime.Stack(buf, true)
		if n == len(buf) {
			t.Fatalf("Stack output filled %d bytes", n)
		}
		out := string(buf[:n])
		gs := strings.Split(out, "\n\n")
		if !strings.HasPrefix(gs[0], "goroutine ") || !strings.Contains(gs[0], " [running]:\n") {
			t.Fatalf("Stack output does not start with the calling goroutine:\n%s", gs[0])
		}
		seen := map[string]bool{}
		found := 0
		for _, g := range gs {
			m := header.FindStringSubmatch(g)
			if m == nil {
				t.Fatalf("Stack output has a goroutine without a header:\n%s", g)
			}
			if seen[m[1]] {
				t.Fatalf("Stack output has goroutine %s twice", m[1])
			}
			seen[m[1]] = true
			if strings.Contains(g, "runtime_test.stackAllParked(") {
				found++
				if m[2] != "chan receive" {
					t.Errorf("parked goroutine %s is [%s], want [chan receive]", m[1], m[2])
				}
			}
		}
		if found != parked {
			t.Fatalf("Stack output has %d parked goroutines, want %d:\n%s", found, parked, out)
		}
	}

	// A buffer too small for all goroutines gets filled.
	small := make([]byte, runtime.Stack(buf, true)/3)
	if n := runtime.Stack(small, true); n != len(small) || !bytes.Contains(small, []byte("\n\ngoroutine ")) {
		t.Fatalf("Stack with a %d-byte buffer wrote %d bytes:\n%s", len(small), n, small[:n])
	}
}
