// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"io/fs"
	"testing"
)

func TestAvailable(t *testing.T) {
	const (
		meminfo = "MemTotal:       131072000 kB\nMemAvailable:   26000000 kB\n"
		v2mount = "35 24 0:30 / /sys/fs/cgroup rw,nosuid,nodev,noexec,relatime shared:9 - cgroup2 cgroup2 rw,nsdelegate\n"
		v1mount = "30 24 0:26 / /sys/fs/cgroup/cpu,cpuacct rw - cgroup cgroup rw,cpu,cpuacct\n" +
			"31 24 0:27 /docker/x /sys/fs/cgroup/memory rw - cgroup cgroup rw,memory\n"
		mib = 1 << 20
	)
	tests := []struct {
		name  string
		files map[string]string
		want  int64
	}{
		{"no cgroup", map[string]string{"/proc/meminfo": meminfo}, 26000000 << 10},
		{"v2 without a limit", map[string]string{
			"/proc/meminfo":                 meminfo,
			"/proc/self/cgroup":             "0::/a/b\n",
			"/proc/self/mountinfo":          v2mount,
			"/sys/fs/cgroup/a/memory.max":   "max\n",
			"/sys/fs/cgroup/a/b/memory.max": "max\n",
		}, 26000000 << 10},
		{"v2 limit on an ancestor", map[string]string{
			"/proc/meminfo":                     meminfo,
			"/proc/self/cgroup":                 "0::/a/b\n",
			"/proc/self/mountinfo":              v2mount,
			"/sys/fs/cgroup/a/memory.max":       "2147483648\n",
			"/sys/fs/cgroup/a/memory.current":   "1073741824\n",
			"/sys/fs/cgroup/a/memory.stat":      "anon 536870912\nactive_file 268435456\ninactive_file 268435456\nshmem 0\n",
			"/sys/fs/cgroup/a/b/memory.max":     "max\n",
			"/sys/fs/cgroup/a/b/memory.current": "4096\n",
		}, 1536 * mib},
		{"v2 memory.high below memory.max", map[string]string{
			"/proc/meminfo":                 meminfo,
			"/proc/self/cgroup":             "0::/\n",
			"/proc/self/mountinfo":          v2mount,
			"/sys/fs/cgroup/memory.max":     "4294967296\n",
			"/sys/fs/cgroup/memory.high":    "1073741824\n",
			"/sys/fs/cgroup/memory.current": "104857600\n",
		}, 924 * mib},
		{"v1 container", map[string]string{
			"/proc/meminfo":                               meminfo,
			"/proc/self/cgroup":                           "12:memory:/docker/x\n11:cpu,cpuacct:/docker/x\n0::/\n",
			"/proc/self/mountinfo":                        v2mount + v1mount,
			"/sys/fs/cgroup/memory/memory.limit_in_bytes": "1073741824\n",
			"/sys/fs/cgroup/memory/memory.usage_in_bytes": "209715200\n",
			"/sys/fs/cgroup/memory/memory.stat":           "cache 104857600\ntotal_inactive_file 104857600\n",
		}, 924 * mib},
		{"v1 without a limit", map[string]string{
			"/proc/meminfo":                               meminfo,
			"/proc/self/cgroup":                           "12:memory:/docker/x\n",
			"/proc/self/mountinfo":                        v1mount,
			"/sys/fs/cgroup/memory/memory.limit_in_bytes": "9223372036854771712\n",
		}, 26000000 << 10},
		{"over the limit", map[string]string{
			"/proc/self/cgroup":             "0::/\n",
			"/proc/self/mountinfo":          v2mount,
			"/sys/fs/cgroup/memory.max":     "1073741824\n",
			"/sys/fs/cgroup/memory.current": "2147483648\n",
		}, 64 * mib},
	}
	for _, tt := range tests {
		read := func(name string) ([]byte, error) {
			if s, ok := tt.files[name]; ok {
				return []byte(s), nil
			}
			return nil, fs.ErrNotExist
		}
		if got := available(read); got != tt.want {
			t.Errorf("%s: available = %d MiB, want %d MiB", tt.name, got>>20, tt.want>>20)
		}
	}
}
