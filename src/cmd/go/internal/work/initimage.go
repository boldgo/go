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
	"slices"
	"strings"

	"cmd/go/internal/base"
	"cmd/go/internal/cache"
	"cmd/go/internal/cfg"
	"cmd/go/internal/load"
	"cmd/go/internal/str"
)

// Init images (-initimage). The program's initializers run at build time
// and the state they leave goes in the program's data, which the linker
// places there instead of running those that made it. The go command
// links the program to run its initializers and record what each does,
// runs it, and has the initimage tool make the image of the state, of the
// initializers that did nothing a build cannot repeat. Initializers that
// run at startup can take other paths then; while the image holds an
// initializer that reads state one of those can reach, the program runs
// again with that state closed, to find them.
//
// With GOINITIMAGE=interp, the initimage tool instead interprets the
// initializers from source: what the vet configuration of each build
// action lists.
var initImageInterp = os.Getenv("GOINITIMAGE") == "interp"

// initImageRounds bounds the runs that look for reads.
const initImageRounds = 8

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
// from which its vet configuration is built.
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
	xvars, xsets := linkXVars(ia.link)
	if b.useCache(a, b.initImageActionID(a, xvars, xsets), a.Target, !b.IsCmdList) || b.IsCmdList {
		return nil
	}
	defer b.flushOutput(a)

	sh := b.Shell(a)
	if err := sh.Mkdir(a.Objdir); err != nil {
		return err
	}
	run := ia.capture
	if initImageInterp {
		run = ia.interpret
	}
	if err := run(b, a, sh, xvars); err != nil {
		// The program links as it would without the flag.
		sh.Printf("%v\ngo: linking %s without an init image\n", err, ia.main.ImportPath)
		return nil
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

// capture makes the image from runs of the program.
func (ia *initImageActor) capture(b *Builder, a *Action, sh *Shell, xvars []string) error {
	dir := a.Objdir
	p := *ia.main
	la := &Action{Mode: "link", Package: &p, Objdir: dir, Deps: a.Deps}
	importcfg := dir + "importcfg.link"
	if err := b.writeLinkImportcfg(la, importcfg); err != nil {
		return err
	}
	plan := ""
	restarted := false
	for i := 0; i < initImageRounds; i++ {
		report := fmt.Sprintf("%sr%d.txt", dir, i)
		bin := fmt.Sprintf("%scapture%d", dir, i)
		next := fmt.Sprintf("%splan%d", dir, i)
		p.Internal.Ldflags = append(slices.Clip(ia.main.Internal.Ldflags), "-buildmode=exe", "-initcapture="+report)
		var env []string
		args := []string{"-capture", report, "-binary", bin, "-plan", next, "-composed", dir + "composed", "-o", a.Target}
		if plan != "" {
			p.Internal.Ldflags = append(p.Internal.Ldflags, "-initcapturefreeze="+plan)
			env = []string{"GOINITCAPTUREFREEZE=" + plan}
			args = append(args, "-after", plan)
		}
		if err := BuildToolchain.ld(b, la, bin, importcfg, a.Deps[0].built); err != nil {
			return err
		}
		if out, err := sh.runOut(dir, env, bin); err != nil {
			return fmt.Errorf("init image: the initializers' run failed: %v\n%s", err, out)
		}
		// The first run can change what the ones after it read, such as a
		// file it makes, and then they go another way than its plan: the
		// rounds start over once, from a run that sees what it left.
		if plan != "" && !restarted && !cfg.BuildN && initImageDiverged(report) {
			restarted = true
			plan = ""
			i = -1
			continue
		}
		if err := sh.run(dir, ia.main.Desc(), nil, cfg.BuildToolexec, base.Tool("initimage"), args); err != nil {
			return err
		}
		if cfg.BuildN {
			return nil
		}
		// The image stands once a run finds no initializer it holds that
		// reads what is closed, or nothing is.
		done, err := initImageSettled(report, next, i == 0)
		if err != nil || done {
			return err
		}
		plan = next
	}
	return fmt.Errorf("init image: initializers still read state that ones at startup can reach after %d runs", initImageRounds)
}

// initImageDiverged reports whether the run that wrote report went another
// way than the plan it ran with.
func initImageDiverged(report string) bool {
	data, err := os.ReadFile(report)
	if err != nil {
		return false
	}
	for line := range strings.Lines(string(data)) {
		if strings.HasPrefix(line, "diverged\t") {
			return true
		}
	}
	return false
}

// initImageSettled reports whether the run that wrote report found no
// initializer that read frozen state, or, for the first, which closed
// nothing, whether the plan it wrote freezes nothing.
func initImageSettled(report, plan string, first bool) (bool, error) {
	file := report
	if first {
		file = plan
	}
	data, err := os.ReadFile(file)
	if err != nil {
		return false, err
	}
	for line := range strings.Lines(string(data)) {
		if first && (strings.HasPrefix(line, "g ") || strings.HasPrefix(line, "a ")) {
			return false, nil
		}
		if !first && strings.HasPrefix(line, "effect\t") && strings.Contains(line, "\tfrozen\t") {
			return false, nil
		}
	}
	return true, nil
}

// interpret makes the image with the initimage tool's interpreter.
func (ia *initImageActor) interpret(b *Builder, a *Action, sh *Shell, xvars []string) error {
	ic := initImageConfig{GOOS: cfg.Goos, GOARCH: cfg.Goarch, XVars: xvars}
	for _, a1 := range a.Deps {
		p1 := a1.Package
		if p1.ImportPath == "unsafe" {
			continue
		}
		ea := exportOf(a1)
		vcfg, objdir := buildVetConfig(ea)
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
				f = objdir + f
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
	return sh.run(".", ia.main.Desc(), nil, cfg.BuildToolexec, base.Tool("initimage"), "-o", a.Target, cfgFile)
}

// initImageActionID hashes what the image depends on: the source and
// configuration of every package, which their build action IDs cover, the
// tool, and the -X flags of the link, values and all, since a capture runs
// the initializers with them.
func (b *Builder) initImageActionID(a *Action, xvars, xsets []string) cache.ActionID {
	h := cache.NewHash("init image")
	fmt.Fprintf(h, "init image\n")
	fmt.Fprintf(h, "initimage %s\n", b.toolID("initimage"))
	if initImageInterp {
		fmt.Fprintf(h, "interp\n")
	} else {
		fmt.Fprintf(h, "link %s\n", b.toolID("link"))
	}
	fmt.Fprintf(h, "goos %s goarch %s\n", cfg.Goos, cfg.Goarch)
	fmt.Fprintf(h, "xvars %q\n", xvars)
	fmt.Fprintf(h, "xsets %q\n", xsets)
	for _, a1 := range a.Deps {
		ea := exportOf(a1)
		fmt.Fprintf(h, "package %s %s %x\n", a1.Package.ImportPath, pkgPath(ea), ea.actionID)
	}
	return h.Sum()
}

// linkXVars returns the variables the link of root sets with -X, as
// [gcToolchain.ld] passes them, and the name=value settings of those
// root's -ldflags and the forced flags set.
func linkXVars(root *Action) (xs, sets []string) {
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
			sets = append(sets, v)
		}
	}
	return xs, sets
}
