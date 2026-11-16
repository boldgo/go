// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package work

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"cmd/go/internal/base"
	"cmd/go/internal/cache"
	"cmd/go/internal/cfg"
	"cmd/go/internal/load"
	"cmd/go/internal/str"
)

// Init images (-initimage). The initimage tool runs the initializers of
// a program's packages at build time where it can and writes the state
// they leave, which the linker places in the program's data instead of
// running those initializers. The tool reads the program's packages from
// source: what the vet configuration of each build action lists.

// initImageOK reports whether the program p links with -initimage has an
// init image.
func initImageOK(p *load.Package) bool {
	if !cfg.BuildInitImage || cfg.BuildToolchainName != "gc" || p.Name != "main" {
		return false
	}
	if ldBuildmode != "exe" && ldBuildmode != "pie" || cfg.BuildLinkshared {
		return false
	}
	if cfg.BuildRace || cfg.BuildMSan || cfg.BuildASan || cfg.BuildCover {
		return false
	}
	// The image lays out memory as the gc toolchain does for 64-bit
	// little-endian targets.
	switch cfg.Goarch {
	case "amd64", "arm64", "loong64", "mips64le", "ppc64le", "riscv64":
		return true
	}
	return false
}

// initImageAction returns the action that computes the init image of the
// program link links, whose dependencies must be the build actions of
// all the program's packages.
func (b *Builder) initImageAction(link *Action) *Action {
	var deps []*Action
	for _, a1 := range link.Deps {
		if a1.Package == nil {
			continue
		}
		if ea := exportOf(a1); ea.Actor != nil {
			ea.needVet = true
		}
		deps = append(deps, a1)
	}
	a := &Action{
		Mode:   "init image",
		Deps:   deps,
		Actor:  &initImageActor{main: link.Package, link: link},
		Objdir: b.NewObjdir(),
	}
	a.Target = a.Objdir + "initimage.json"
	return a
}

// exportOf returns the action that type-checks the package a builds,
// which holds its vet configuration.
func exportOf(a *Action) *Action {
	for a.Mode == "build" || a.Mode == "build-install" {
		a = a.Deps[0]
	}
	return a
}

// initImageConfig is the configuration of the initimage tool.
type initImageConfig struct {
	GOOS, GOARCH string
	Packages     []initImagePkg
	// XVars are the variables the link sets with -X, as path.name.
	XVars []string
}

type initImagePkg struct {
	ImportPath string
	LinkPath   string // the package path the compiler and linker use
	Dir        string
	GoFiles    []string // absolute, after cgo
	ImportMap  map[string]string
	GoVersion  string
	Archive    string
	Embed      embedConfig
}

type initImageActor struct {
	main *load.Package
	link *Action
}

func (ia *initImageActor) Act(b *Builder, ctx context.Context, a *Action) error {
	xvars := linkXVars(ia.link)
	if b.useCache(a, b.initImageActionID(a, xvars), a.Target, !b.IsCmdList) || b.IsCmdList {
		return nil
	}
	defer b.flushOutput(a)

	sh := b.Shell(a)
	if err := sh.Mkdir(a.Objdir); err != nil {
		return err
	}
	ic := initImageConfig{GOOS: cfg.Goos, GOARCH: cfg.Goarch, XVars: xvars}
	for _, a1 := range a.Deps {
		p1 := a1.Package
		if p1.ImportPath == "unsafe" {
			continue
		}
		ea := exportOf(a1)
		vcfg := ea.vetCfg
		if vcfg == nil {
			return fmt.Errorf("init image: no configuration for %s", p1.ImportPath)
		}
		ip := initImagePkg{
			ImportPath: p1.ImportPath,
			LinkPath:   pkgPath(ea),
			Dir:        p1.Dir,
			ImportMap:  vcfg.ImportMap,
			GoVersion:  vcfg.GoVersion,
			Archive:    a1.built,
			Embed:      embedCfg(p1),
		}
		for _, f := range vcfg.GoFiles {
			if !filepath.IsAbs(f) {
				f = ea.Objdir + f
			}
			ip.GoFiles = append(ip.GoFiles, f)
		}
		ic.Packages = append(ic.Packages, ip)
	}
	js, err := json.MarshalIndent(ic, "", "\t")
	if err != nil {
		return fmt.Errorf("internal error marshaling init image config: %v", err)
	}
	cfgFile := a.Objdir + "initimage.cfg"
	if err := sh.writeFile(cfgFile, js); err != nil {
		return err
	}
	if err := sh.run(".", ia.main.Desc(), nil, cfg.BuildToolexec, base.Tool("initimage"), "-o", a.Target, cfgFile); err != nil {
		return err
	}
	a.built = a.Target

	if !cfg.BuildN {
		// The image has no build ID: cache it as the PGO profile action
		// caches its output.
		r, err := os.Open(a.Target)
		if err != nil {
			return fmt.Errorf("error opening init image for caching: %w", err)
		}
		c := cache.Default()
		outputID, _, err := c.Put(a.actionID, r)
		r.Close()
		if err != nil {
			return fmt.Errorf("error adding init image to cache: %w", err)
		}
		if cfg.BuildX {
			sh.ShowCmd("", "%s # internal", joinUnambiguously(str.StringList("cp", a.Target, c.OutputFile(outputID))))
		}
	}
	return nil
}

// initImageActionID hashes what the image depends on: the source and
// configuration of every package, which their build action IDs cover, the
// tool, and the -X flags of the link.
func (b *Builder) initImageActionID(a *Action, xvars []string) cache.ActionID {
	h := cache.NewHash("init image")
	fmt.Fprintf(h, "init image\n")
	fmt.Fprintf(h, "initimage %s\n", b.toolID("initimage"))
	fmt.Fprintf(h, "goos %s goarch %s\n", cfg.Goos, cfg.Goarch)
	fmt.Fprintf(h, "xvars %q\n", xvars)
	for _, a1 := range a.Deps {
		ea := exportOf(a1)
		fmt.Fprintf(h, "package %s %s %x\n", a1.Package.ImportPath, pkgPath(ea), ea.actionID)
	}
	return h.Sum()
}

// linkXVars returns the variables the link of root sets with -X, as
// [gcToolchain.ld] passes them.
func linkXVars(root *Action) []string {
	var xs []string
	if root.Package.Goroot && strings.HasPrefix(root.Package.ImportPath, "cmd/") {
		xs = append(xs, "cmd/internal/objabi.buildID")
	}
	if root.Package.DefaultGODEBUG != "" {
		xs = append(xs, "runtime.godebugDefault")
	}
	flags := append(append([]string{}, forcedLdflags...), root.Package.Internal.Ldflags...)
	for i := 0; i < len(flags); i++ {
		f := strings.TrimPrefix(flags[i], "-")
		f = strings.TrimPrefix(f, "-")
		var v string
		switch {
		case f == "X" && i+1 < len(flags):
			i++
			v = flags[i]
		case strings.HasPrefix(f, "X="):
			v = f[len("X="):]
		default:
			continue
		}
		if name, _, ok := strings.Cut(v, "="); ok {
			xs = append(xs, name)
		}
	}
	return xs
}
