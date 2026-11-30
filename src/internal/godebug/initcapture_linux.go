// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package godebug

import _ "unsafe" // go:linkname

// A capture link (cmd/link -initcapture) routes calls of Value to
// captureValue, as a setting's value comes from the environment once
// looked up; other links drop it.

//go:linkname runtime_captureGodebug
func runtime_captureGodebug()

func captureValue(s *Setting) string {
	runtime_captureGodebug()
	return s.Value()
}
