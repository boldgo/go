// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"internal/testenv"
	"maps"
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
		types   []string // some of the types, if not dynamic; with a "!", one it lacks
	}{
		{"sets", false, []string{"Run"}, nil},
		{"setshtml", false, []string{"Run"}, nil},
		{"setsiface", false, []string{"Run"}, []string{"main.T"}},
		{"setsnew", true, nil, nil},
		{"setsall", false, []string{"Other"}, []string{"main.T"}},
		{"setsstatic", false, []string{"OK", "Other", "Run"}, nil},
		{"setsrefl", false, []string{"Run"}, nil},
		{"closure", false, nil, []string{"main.T", "*main.T", "*main.D", "main.U", "*errors.errorString"}},
		{"closureany", false, nil, []string{"main.D", "int"}},
		{"closuremap", false, nil, []string{"*main.D", "main.U"}},
		{"closuregeneric", false, nil, []string{"main.T"}},
		{"closurerefl", false, nil, []string{"main.U", "main.W"}},
		{"closuregetter", false, nil, []string{"main.U", "main.W"}},
		{"setsfuncs", false, nil, []string{"main.T"}},
		{"textslice", false, []string{"Name", "Other", "Version"}, nil},
		{"setsjson", false, nil, []string{"map[string]interface {}", "[]interface {}", "float64", "bool", "!encoding/json.Number"}},
		{"setsjsonnum", true, nil, nil},
		{"setsjsonptr", true, nil, nil},
		{"funcskeyed", false, nil, []string{"main.U", "!main.W"}},
		{"funcsdirty", false, nil, []string{"main.U", "main.W"}},
		{"funcsnames", false, nil, []string{"main.U", "main.W"}},
		{"closuremakefunc", false, nil, []string{"main.S", "main.P"}},
		{"closurefieldtype", false, nil, []string{"main.S", "main.P"}},
		{"closuremethodtype", false, nil, []string{"main.Q", "main.P"}},
		{"closurevisible", false, nil, []string{"main.P", "main.O"}},
		{"appendnil", false, nil, []string{"main.T"}},
		{"dictclosure", false, nil, []string{"main.T", "main.W"}},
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
			var names, types []string
			dynamic := false
			for _, l := range strings.Split(strings.TrimSpace(string(b)), "\n") {
				switch {
				case strings.HasPrefix(l, "# dynamic"):
					dynamic = true
				case strings.HasPrefix(l, "# type: "):
					types = append(types, strings.TrimPrefix(l, "# type: "))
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
			for _, typ := range test.types {
				if typ, ok := strings.CutPrefix(typ, "!"); ok {
					if slices.Contains(types, typ) {
						t.Errorf("types %q have %q", types, typ)
					}
					continue
				}
				if !slices.Contains(types, typ) {
					t.Errorf("types %q lack %q", types, typ)
				}
			}
		})
	}
}

func TestTemplateNames(t *testing.T) {
	tests := []struct {
		text           string
		names, withArg []string
	}{
		{"{{.A.B}}", []string{"A", "B"}, nil},
		{"{{.A.B 1}}", []string{"A", "B"}, []string{"B"}},
		{"{{1 | .A}}", []string{"A"}, []string{"A"}},
		{"{{.A | .B}}", []string{"A", "B"}, []string{"B"}},
		{"{{(.A).B 1}}", []string{"A", "B"}, []string{"B"}},
		{"{{$x := .A}}{{$x.B 1}}", []string{"A", "B"}, []string{"B"}},
		{"{{call .A .B}}", []string{"A", "B"}, nil},
		{"{{range .A}}{{print (.B 1)}}{{end}}", []string{"A", "B"}, []string{"B"}},
		{"{{if .A}}{{template `x` .B}}{{end}}", []string{"A", "B"}, nil},
	}
	for _, test := range tests {
		names, withArgs := map[string]bool{}, map[string]bool{}
		templateNames(test.text, "", "", names, withArgs)
		if got := slices.Sorted(maps.Keys(names)); !slices.Equal(got, test.names) {
			t.Errorf("%s: names %q, want %q", test.text, got, test.names)
		}
		if got := slices.Sorted(maps.Keys(withArgs)); !slices.Equal(got, test.withArg) {
			t.Errorf("%s: with arguments %q, want %q", test.text, got, test.withArg)
		}
	}
}

func TestFlowReflectNames(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	t.Parallel()

	tmpdir := t.TempDir()

	tests := []struct {
		src, want string
	}{
		{"methodnoarg", "reflectnames: 3 names"},
		{"methodarg", "reflectnames: off: a template text can call Method of reflect"},
		{"methodpiped", "reflectnames: off: a template text can call Method of reflect"},
		{"methodunread", "reflectnames: 2 names"},
	}
	for _, test := range tests {
		t.Run(test.src, func(t *testing.T) {
			t.Parallel()
			src := filepath.Join("testdata", "flowtmpl", test.src+".go")
			exe := filepath.Join(tmpdir, test.src+".exe")
			cmd := testenv.Command(t, testenv.GoToolPath(t), "build", "-gcflags=all=-d=flowsum=2", "-ldflags=-reflectnames -v", "-o", exe, src)
			b, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %v:\n%s", cmd.Args, err, b)
			}
			if !strings.Contains(string(b), test.want+"\n") {
				t.Errorf("output does not have %q:\n%s", test.want, b)
			}
		})
	}
}

func TestFlowReflectNamesText(t *testing.T) {
	// A string global the program does not set holds "", or what -X
	// sets it to, and a variable in a concatenation can hold "".
	testenv.MustHaveGoBuild(t)
	t.Parallel()

	tmpdir := t.TempDir()
	tests := []struct {
		src, x string
	}{
		{"textzero", ""},
		{"textx", " -X=main.text={{.Name}}"},
		{"textvar", ""},
	}
	for _, test := range tests {
		t.Run(test.src, func(t *testing.T) {
			t.Parallel()
			exe := filepath.Join(tmpdir, test.src+".exe")
			src := filepath.Join("testdata", "flowtmpl", test.src+".go")
			cmd := testenv.Command(t, testenv.GoToolPath(t), "build", "-gcflags=all=-d=flowsum=2", "-ldflags=-reflectnames"+test.x, "-o", exe, src)
			b, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %v:\n%s", cmd.Args, err, b)
			}
			out, err := testenv.Command(t, exe).CombinedOutput()
			if err != nil || string(out) != "name" {
				t.Errorf("got %q, %v; want %q\nlink: %s", out, err, "name", b)
			}
		})
	}
}

func TestFlowSummariesKnown(t *testing.T) {
	// main's summaries have no unknown value: a slice appended to a nil
	// slice (appendnil), a value of an untracked type converted to a type
	// parameter (shapeconv), the dictionary the closures of a method value
	// and a go statement in generic code capture (dictclosure).
	testenv.MustHaveGoBuild(t)
	t.Parallel()

	tmpdir := t.TempDir()
	for _, name := range []string{"appendnil", "shapeconv", "dictclosure"} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			exe := filepath.Join(tmpdir, name+".exe")
			src := filepath.Join("testdata", "flowtmpl", name+".go")
			cmd := testenv.Command(t, testenv.GoToolPath(t), "build", "-gcflags=all=-d=flowsum=2", "-ldflags=-flowdump=main.", "-o", exe, src)
			b, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %v:\n%s", cmd.Args, err, b)
			}
			inMain := false
			for _, l := range strings.Split(string(b), "\n") {
				if strings.HasPrefix(l, "flow ") {
					inMain = strings.HasPrefix(l, "flow main.")
				} else if inMain && strings.HasPrefix(l, "\tunknown ") {
					t.Fatalf("an unknown value in main:\n%s", b)
				}
			}
		})
	}
}

func TestFlowReflectNamesNoWriteAll(t *testing.T) {
	// No wset writes all R holds: setting a Value to a new value of its
	// own type writes nothing, even through a Value of what is not known
	// (ownzero), and a struct that wraps a Value is tracked as the Value
	// (wrapper).
	testenv.MustHaveGoBuild(t)
	t.Parallel()

	tmpdir := t.TempDir()
	for _, name := range []string{"ownzero", "wrapper"} {
		t.Run(name, func(t *testing.T) {
			exe := filepath.Join(tmpdir, name+".exe")
			src := filepath.Join("testdata", "flowtmpl", name+".go")
			cmd := testenv.Command(t, testenv.GoToolPath(t), "build", "-gcflags=all=-d=flowsum=2", "-ldflags=-reflectnames -flowsolve=1", "-o", exe, src)
			b, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %v:\n%s", cmd.Args, err, b)
			}
			if !strings.Contains(string(b), " wsets, 0 write all R holds ") {
				t.Errorf("a wset writes all R holds:\n%s", b)
			}
		})
	}
}

func TestFlowReflectTypes(t *testing.T) {
	// The methods a text that is not known calls are kept, though no
	// known text names them.
	testenv.MustHaveGoBuild(t)
	t.Parallel()

	tmpdir := t.TempDir()
	tests := []struct {
		src, text, want string
		on              bool // -reflectnames keeps all methods of some types only
	}{
		{"closure", "{{.T.Hello}} {{.T.Ptr}} {{.T.Err}} {{(u).Other}}", "hello ptr err other", true},
		{"closurerefl", "{{.Get.Hello}}", "hello", true},
		{"closuregetter", `{{.Fill}}{{(index .M "k").Hello}}`, "hello", true},
		{"closureerr", "{{(mk true).Hello}} {{(.Get true).Other}}", "hello other", true},
		{"closurenew", "{{.T.Hello}} {{.M.u.Other}} {{.F.Other}}", "hello other other", true},
		{"closurecall", "{{.T.Hello}} {{.U.Other}}", "hello other", true},
		{"closureownzero", "{{.P.Hello}} {{range .Q}}{{.Other}}{{end}}", "hello other", true},
		{"closuremakefunc", "{{(value (index query 0)).Secret}}", "secret", true},
		{"closurefieldtype", "{{(value (index query 0)).Secret}}", "secret", true},
		{"closurevisible", "{{(q).Secret}} {{(r).Other}}", "secret other", true},
	}
	for _, test := range tests {
		t.Run(test.src, func(t *testing.T) {
			t.Parallel()
			exe := filepath.Join(tmpdir, test.src+".exe")
			src := filepath.Join("testdata", "flowtmpl", test.src+".go")
			cmd := testenv.Command(t, testenv.GoToolPath(t), "build", "-gcflags=all=-d=flowsum=2", "-ldflags=-reflectnames -v", "-o", exe, src)
			b, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %v:\n%s", cmd.Args, err, b)
			}
			if test.on && !strings.Contains(string(b), "reflectnames: 0 names, all methods of ") {
				t.Fatalf("reflectnames is not on with types:\n%s", b)
			}
			out, err := testenv.Command(t, exe, test.text).CombinedOutput()
			if err != nil || string(out) != test.want {
				t.Errorf("got %q, %v; want %q", out, err, test.want)
			}
		})
	}
}
