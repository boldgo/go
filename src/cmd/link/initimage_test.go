// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"encoding/binary"
	"encoding/json"
	"internal/testenv"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

// TestInitImageInits checks that a package whose state an init image
// holds runs the initializers the image lists, and only those.
func TestInitImageInits(t *testing.T) {
	testenv.MustHaveGoBuild(t)
	if strconv.IntSize != 64 || binary.NativeEndian.Uint16([]byte{1, 0}) != 1 {
		t.Skip("the image below is for little-endian 64-bit targets")
	}
	t.Parallel()
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module example\n",
		"p/p.go": `package p

import "os"

var X = f()

func f() int { os.Stdout.WriteString("var init\n"); return 1 }

func init() { os.Stdout.WriteString("init.0\n") }

func init() { X += 10; os.Stdout.WriteString("init.1\n") }
`,
		"main.go": `package main

import (
	"example/p"
	"os"
	"strconv"
)

func main() { os.Stdout.WriteString(strconv.Itoa(p.X) + "\n") }
`,
	}
	for name, src := range files {
		if err := os.MkdirAll(filepath.Join(dir, filepath.Dir(name)), 0777); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0666); err != nil {
			t.Fatal(err)
		}
	}
	type sym struct {
		Name   string
		Global bool
		Size   int64
		Data   []byte
	}
	type pkg struct {
		Path  string
		Inits []string
	}
	img := struct {
		Packages []pkg
		Syms     []sym
	}{
		Packages: []pkg{{Path: "example/p", Inits: []string{"init.1"}}},
		Syms:     []sym{{Name: "example/p.X", Global: true, Size: 8, Data: binary.LittleEndian.AppendUint64(nil, 42)}},
	}
	data, err := json.Marshal(img)
	if err != nil {
		t.Fatal(err)
	}
	imgFile := filepath.Join(dir, "img.json")
	if err := os.WriteFile(imgFile, data, 0666); err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(dir, "prog")
	// The go command does not key its link cache on the image.
	cmd := testenv.Command(t, testenv.GoToolPath(t), "build", "-ldflags=-X=main.image="+strconv.FormatInt(time.Now().UnixNano(), 10), "-o", exe, ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOLINK_INITIMAGE="+imgFile, "GOFLAGS=", "GOWORK=off")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	out, err := testenv.Command(t, exe).CombinedOutput()
	if err != nil {
		t.Fatalf("run: %v\n%s", err, out)
	}
	if want := "init.1\n52\n"; string(out) != want {
		t.Errorf("output %q, want %q", out, want)
	}

	// An image made for another runtime.Version does not link.
	data, err = json.Marshal(struct {
		Packages []pkg
		Version  string
	}{img.Packages, "go0"})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(imgFile, data, 0666); err != nil {
		t.Fatal(err)
	}
	cmd = testenv.Command(t, testenv.GoToolPath(t), "build", "-ldflags=-X=main.image="+strconv.FormatInt(time.Now().UnixNano(), 10), "-o", exe, ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOLINK_INITIMAGE="+imgFile, "GOFLAGS=", "GOWORK=off")
	if out, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(out), `made for runtime.Version "go0"`) {
		t.Errorf("build with a go0 image: %v\n%s", err, out)
	}
}
