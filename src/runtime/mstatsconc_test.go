// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime_test

import (
	"io"
	"runtime"
	"runtime/metrics"
	"runtime/pprof"
	"sync"
	"sync/atomic"
	"testing"
)

var memStatsSink *[4]int

//go:noinline
func memStatsGrow(n int) int {
	var pad [32]int
	if n == 0 {
		return len(pad)
	}
	return memStatsGrow(n-1) + pad[n%len(pad)]
}

// ReadMemStats does not stop the world, so check that what it returns
// agrees with itself while other goroutines allocate, grow stacks,
// collect, profile and read statistics, and that it counts everything
// allocated before the call.
func TestReadMemStatsConcurrent(t *testing.T) {
	var stop atomic.Bool
	var wg sync.WaitGroup
	defer func() {
		stop.Store(true)
		wg.Wait()
	}()
	run := func(f func()) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for !stop.Load() {
				f()
			}
		}()
	}
	for range 4 {
		var keep [][]byte
		i := 0
		run(func() {
			keep = append(keep, make([]byte, 16<<(i%12)))
			if len(keep) > 500 {
				keep = keep[:0]
			}
			memStatsGrow(i % 128)
			i++
		})
	}
	run(runtime.GC)
	var other runtime.MemStats
	run(func() { runtime.ReadMemStats(&other) })
	samples := []metrics.Sample{{Name: "/gc/heap/allocs:objects"}}
	run(func() { metrics.Read(samples) })
	run(func() { pprof.Lookup("goroutine").WriteTo(io.Discard, 0) })

	iters := 1000
	if testing.Short() {
		iters = 200
	}
	var prev runtime.MemStats
	for range iters {
		const n = 1000
		var before, st runtime.MemStats
		runtime.ReadMemStats(&before)
		for range n {
			memStatsSink = new([4]int)
		}
		runtime.ReadMemStats(&st)

		if got := st.Mallocs - before.Mallocs; got < n {
			t.Fatalf("Mallocs grew by %d over %d allocations", got, n)
		}
		if st.Alloc != st.HeapAlloc {
			t.Fatalf("Alloc %d != HeapAlloc %d", st.Alloc, st.HeapAlloc)
		}
		if st.HeapObjects != st.Mallocs-st.Frees {
			t.Fatalf("HeapObjects %d != Mallocs %d - Frees %d", st.HeapObjects, st.Mallocs, st.Frees)
		}
		if st.HeapIdle+st.HeapInuse != st.HeapSys {
			t.Fatalf("HeapIdle %d + HeapInuse %d != HeapSys %d", st.HeapIdle, st.HeapInuse, st.HeapSys)
		}
		if sum := st.HeapSys + st.StackSys + st.MSpanSys + st.MCacheSys + st.BuckHashSys + st.GCSys + st.OtherSys; st.Sys != sum {
			t.Fatalf("Sys %d != sum of its parts %d: %+v", st.Sys, sum, st)
		}
		if st.HeapReleased > st.HeapIdle || st.StackInuse > st.StackSys || st.MSpanInuse > st.MSpanSys || st.MCacheInuse > st.MCacheSys {
			t.Fatalf("in-use or released above its total: %+v", st)
		}
		var mallocs, frees uint64
		for _, b := range st.BySize {
			if b.Frees > b.Mallocs {
				t.Fatalf("size class %d: %d frees of %d allocations", b.Size, b.Frees, b.Mallocs)
			}
			mallocs += b.Mallocs
			frees += b.Frees
		}
		if mallocs > st.Mallocs || frees > st.Frees {
			t.Fatalf("size classes count %d allocations and %d frees, of %d and %d", mallocs, frees, st.Mallocs, st.Frees)
		}
		if st.NumGC > 0 && st.PauseEnd[(st.NumGC+255)%256] != st.LastGC {
			t.Fatalf("LastGC %d != PauseEnd of the last cycle %d", st.LastGC, st.PauseEnd[(st.NumGC+255)%256])
		}
		if st.Mallocs < prev.Mallocs || st.Frees < prev.Frees || st.TotalAlloc < prev.TotalAlloc || st.NumGC < prev.NumGC || st.PauseTotalNs < prev.PauseTotalNs {
			t.Fatalf("statistics went back:\nbefore %+v\nafter %+v", prev, st)
		}
		prev = st
	}
}

func TestReadMemStatsNoStop(t *testing.T) {
	stops := func() uint64 {
		s := []metrics.Sample{{Name: "/sched/pauses/total/other:seconds"}}
		metrics.Read(s)
		var n uint64
		for _, c := range s[0].Value.Float64Histogram().Counts {
			n += c
		}
		return n
	}
	var st runtime.MemStats
	n0 := stops()
	for range 100 {
		runtime.ReadMemStats(&st)
	}
	if n := stops() - n0; n != 0 {
		t.Errorf("ReadMemStats stopped the world %d times", n)
	}
	if allocs := testing.AllocsPerRun(100, func() { runtime.ReadMemStats(&st) }); allocs != 0 {
		t.Errorf("ReadMemStats allocates %v times", allocs)
	}
}
