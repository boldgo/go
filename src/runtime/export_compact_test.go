// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package runtime

import "internal/abi"

func CompactAlloc(size uintptr) uintptr { return compactAlloc(size) }

func IsAbortPC(pc uintptr) bool { return isAbortPC(pc) }

var AbortPC = abi.FuncPCABI0(abort)
