// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// memAvailable returns the memory the system has available for new
// work, or 0 if it does not know. In a cgroup with a memory limit, as in
// a container, whose /proc/meminfo still describes the host, it is at
// most what the limits of the cgroup and its ancestors leave.
func memAvailable() int64 {
	return available(os.ReadFile)
}

func available(read func(string) ([]byte, error)) int64 {
	n := meminfoAvailable(read)
	if c := cgroupAvailable(read); c > 0 && (n == 0 || c < n) {
		n = c
	}
	return n
}

func meminfoAvailable(read func(string) ([]byte, error)) int64 {
	data, err := read("/proc/meminfo")
	if err != nil {
		return 0
	}
	for line := range strings.Lines(string(data)) {
		if rest, ok := strings.CutPrefix(line, "MemAvailable:"); ok {
			kb, err := strconv.ParseInt(strings.TrimSuffix(strings.TrimSpace(rest), " kB"), 10, 64)
			if err != nil {
				return 0
			}
			return kb << 10
		}
	}
	return 0
}

// cgroupAvailable returns the least that the memory limits of this
// process's cgroup and its ancestors leave, or 0 if none is set or the
// cgroup is not known.
func cgroupAvailable(read func(string) ([]byte, error)) int64 {
	dir, root, v1 := memoryCgroup(read)
	if dir == "" {
		return 0
	}
	var least int64
	for {
		if n := cgroupLeft(read, dir, v1); n > 0 && (least == 0 || n < least) {
			least = n
		}
		if len(dir) <= len(root) {
			return least
		}
		dir = filepath.Dir(dir)
	}
}

// memoryCgroup returns the directory of this process's memory cgroup,
// the mount point of its hierarchy, and whether that is a cgroup v1
// hierarchy.
func memoryCgroup(read func(string) ([]byte, error)) (dir, root string, v1 bool) {
	data, err := read("/proc/self/cgroup")
	if err != nil {
		return "", "", false
	}
	path, found := "", false
	for line := range strings.Lines(string(data)) {
		f := strings.SplitN(strings.TrimSpace(line), ":", 3)
		if len(f) != 3 {
			continue
		}
		if slices.Contains(strings.Split(f[1], ","), "memory") {
			path, v1, found = f[2], true, true
			break
		}
		if f[0] == "0" && f[1] == "" {
			path, found = f[2], true
		}
	}
	if !found {
		return "", "", false
	}
	data, err = read("/proc/self/mountinfo")
	if err != nil {
		return "", "", false
	}
	for line := range strings.Lines(string(data)) {
		pre, post, ok := strings.Cut(strings.TrimSpace(line), " - ")
		f, g := strings.Fields(pre), strings.Fields(post)
		if !ok || len(f) < 5 || len(g) < 3 {
			continue
		}
		if v1 && (g[0] != "cgroup" || !slices.Contains(strings.Split(g[2], ","), "memory")) || !v1 && g[0] != "cgroup2" {
			continue
		}
		mroot, mnt := f[3], f[4]
		rel := ""
		if r, ok := strings.CutPrefix(path, mroot); ok && (mroot == "/" || r == "" || r[0] == '/') {
			rel = r
		}
		return filepath.Join(mnt, rel), mnt, v1
	}
	return "", "", false
}

// cgroupLeft returns what the memory limit of the cgroup at dir leaves,
// the limit less what the cgroup uses but cannot reclaim as file cache,
// or 0 if the cgroup has no limit.
func cgroupLeft(read func(string) ([]byte, error), dir string, v1 bool) int64 {
	limits, usage, cache := []string{"memory.max", "memory.high"}, "memory.current", []string{"active_file", "inactive_file"}
	if v1 {
		limits, usage, cache = []string{"memory.limit_in_bytes"}, "memory.usage_in_bytes", []string{"total_active_file", "total_inactive_file"}
	}
	var limit int64
	for _, name := range limits {
		// A v1 hierarchy writes no limit as nearly 1<<63.
		if n := readInt(read, filepath.Join(dir, name)); n > 0 && n < 1<<62 && (limit == 0 || n < limit) {
			limit = n
		}
	}
	if limit == 0 {
		return 0
	}
	used := readInt(read, filepath.Join(dir, usage))
	if data, err := read(filepath.Join(dir, "memory.stat")); err == nil {
		for line := range strings.Lines(string(data)) {
			k, v, _ := strings.Cut(strings.TrimSpace(line), " ")
			if n, err := strconv.ParseInt(v, 10, 64); err == nil && slices.Contains(cache, k) {
				used -= n
			}
		}
	}
	return max(limit-max(used, 0), limit/16)
}

// readInt returns the number the file holds, or 0 if it holds none (as
// "max", no limit, is).
func readInt(read func(string) ([]byte, error), name string) int64 {
	data, err := read(name)
	if err != nil {
		return 0
	}
	n, err := strconv.ParseInt(strings.TrimSpace(string(data)), 10, 64)
	if err != nil {
		return 0
	}
	return n
}
