// Copyright 2025 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !(linux || windows)

package runtime

import "unsafe"

// TODO(thepudds): temporary. add to the actual mem_<os>.go files, and delete this file.

// No-ops for unsupported OSes.

func sysProtectOS(v unsafe.Pointer, n uintptr)   {}
func sysUnprotectOS(v unsafe.Pointer, n uintptr) {}
