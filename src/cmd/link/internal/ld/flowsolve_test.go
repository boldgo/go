// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"internal/testenv"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestFlowTemplates(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	t.Parallel()

	tmpdir := t.TempDir()

	tests := []struct {
		src     string
		dynamic bool
		names   []string // if not dynamic
	}{
		{"sets", false, []string{"Run"}},
		{"setshtml", false, []string{"Run"}},
		{"setsiface", true, nil},
		{"setsnew", true, nil},
		{"setsall", true, nil},
	}
	for _, test := range tests {
		t.Run(test.src, func(t *testing.T) {
			t.Parallel()
			src := filepath.Join("testdata", "flowtmpl", test.src+".go")
			exe := filepath.Join(tmpdir, test.src+".exe")
			out := filepath.Join(tmpdir, test.src+".names")
			cmd := testenv.Command(t, testenv.GoToolPath(t), "build", "-gcflags=all=-d=flowsum=2", "-ldflags=-flowsolve=1 -flownames="+out, "-o", exe, src)
			if b, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("%v: %v:\n%s", cmd.Args, err, b)
			}
			b, err := os.ReadFile(out)
			if err != nil {
				t.Fatal(err)
			}
			var names []string
			dynamic := false
			for _, l := range strings.Split(strings.TrimSpace(string(b)), "\n") {
				switch {
				case strings.HasPrefix(l, "# dynamic"):
					dynamic = true
				case l != "":
					names = append(names, l)
				}
			}
			if dynamic != test.dynamic {
				t.Fatalf("dynamic is %v, want %v:\n%s", dynamic, test.dynamic, b)
			}
			if !dynamic && !slices.Equal(names, test.names) {
				t.Errorf("names %q, want %q", names, test.names)
			}
		})
	}
}
