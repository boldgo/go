// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package objabi

// The interface facts file that the linker writes with -ifacefacts and
// the compiler reads with -ifacefacts starts with IfaceFactsHeader, and
// lists the interface methods that one to IfaceFactsMaxImpls types
// implement.
const (
	IfaceFactsHeader   = "go ifacefacts 1"
	IfaceFactsMaxImpls = 2
)
