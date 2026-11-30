// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package syscall

// A capture link (cmd/link -initcapture) routes calls of Getenv and
// Environ to these; other links drop them.

func runtime_captureEnviron() // in package runtime

func captureGetenv(key string) (value string, found bool) {
	runtime_captureEnviron()
	return Getenv(key)
}

func captureEnviron() []string {
	runtime_captureEnviron()
	return Environ()
}
