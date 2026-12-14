// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package work

import (
	"context"
	"fmt"
	"os"
	"slices"
	"strings"

	"cmd/go/internal/cache"
	"cmd/go/internal/cfg"
	"cmd/go/internal/load"
	"cmd/go/internal/str"
)

// Whole-program builds (-wholeprogram). Each program builds twice (see
// load.SplitWholeProgram): the link of the first build writes the
// interface facts of the program (the link's -ifacefacts), and every
// package of the second build compiles with them (the compiler's
// -ifacefacts).

const ifaceFactsMode = "iface facts"

// ifaceFactsAction returns the action that writes the interface facts of
// the program that main package first links.
func (b *Builder) ifaceFactsAction(first *load.Package) *Action {
	return b.cacheAction(ifaceFactsMode, first, func() *Action {
		link := b.LinkAction(nil, ModeBuild, ModeBuild, first)
		var deps []*Action
		for _, a1 := range link.Deps {
			if a1.Package != nil {
				deps = append(deps, a1)
			}
		}
		// The action has no package: the build action IDs of those that
		// compile with the facts hash the facts, not a build ID.
		a := &Action{
			Mode:   ifaceFactsMode,
			Deps:   deps,
			Actor:  &ifaceFactsActor{first},
			Objdir: b.NewObjdir(),
		}
		a.Target = a.Objdir + "ifacefacts"
		return a
	})
}

// An ifaceFactsActor links the first build of a program to write its
// interface facts.
type ifaceFactsActor struct {
	main *load.Package
}

func (fa *ifaceFactsActor) Act(b *Builder, ctx context.Context, a *Action) error {
	p := *fa.main
	la := &Action{Mode: "link", Package: &p, Objdir: a.Objdir, Deps: a.Deps}
	h := cache.NewHash(ifaceFactsMode)
	fmt.Fprintf(h, "%s\n", ifaceFactsMode)
	fmt.Fprintf(h, "link %x\n", b.linkActionID(la))
	if b.useCache(a, h.Sum(), a.Target, !b.IsCmdList) || b.IsCmdList {
		return nil
	}
	defer b.flushOutput(a)

	sh := b.Shell(a)
	if err := sh.Mkdir(a.Objdir); err != nil {
		return err
	}
	importcfg := a.Objdir + "importcfg.link"
	if err := b.writeLinkImportcfg(la, importcfg); err != nil {
		return err
	}
	p.Internal.Ldflags = append(slices.Clip(p.Internal.Ldflags), "-s", "-w", "-ifacefacts="+a.Target)
	if err := BuildToolchain.ld(b, la, a.Objdir+"a.out"+cfg.ExeSuffix, importcfg, a.Deps[0].built); err != nil {
		return err
	}
	a.built = a.Target
	if cfg.BuildN {
		return nil
	}

	// The facts have no build ID: cache them as the PGO profile action
	// caches its output.
	r, err := os.Open(a.Target)
	if err != nil {
		return fmt.Errorf("error opening interface facts for caching: %w", err)
	}
	c := cache.Default()
	outputID, _, err := c.Put(a.actionID, r)
	r.Close()
	if err != nil {
		return fmt.Errorf("error adding interface facts to cache: %w", err)
	}
	if cfg.BuildX {
		sh.ShowCmd("", "%s # internal", joinUnambiguously(str.StringList("cp", a.Target, c.OutputFile(outputID))))
	}
	return nil
}

// ifaceFactsFile returns the interface facts file that action a, which
// compiles a package of a whole-program build, compiles with, or "".
func ifaceFactsFile(a *Action) string {
	for _, a1 := range a.Deps {
		if a1.Mode == ifaceFactsMode {
			return a1.built
		}
	}
	return ""
}

// indirectImports returns the build actions of the packages that a's
// package imports only through other packages, sorted by import path, if
// a compiles with interface facts: the compiler can read their export
// data for the types the facts name.
func indirectImports(a *Action) []*Action {
	if ifaceFactsFile(a) == "" {
		return nil
	}
	seen := map[*Action]bool{}
	for _, a1 := range a.Deps {
		seen[a1] = true
	}
	var deps []*Action
	var walk func(a1 *Action)
	walk = func(a1 *Action) {
		for _, a2 := range a1.Deps {
			if a2.Mode != "build-export" || seen[a2] {
				continue
			}
			seen[a2] = true
			if a2.Package != a.Package && a2.built != "" {
				deps = append(deps, a2)
			}
			walk(a2)
		}
	}
	for _, a1 := range a.Deps {
		if a1.Mode == "build-export" {
			walk(a1)
		}
	}
	slices.SortFunc(deps, func(x, y *Action) int {
		return strings.Compare(x.Package.ImportPath, y.Package.ImportPath)
	})
	return deps
}
