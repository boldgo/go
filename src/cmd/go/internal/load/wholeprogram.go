// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package load

import (
	"runtime/debug"
	"slices"
	"strings"

	"cmd/go/internal/cfg"
)

// setWholeProgram arranges the two builds of each main package of pkgs,
// with -wholeprogram. See [SplitWholeProgram].
func setWholeProgram(pkgs []*Package) {
	if !cfg.BuildWholeProgram {
		return
	}
	for _, p := range pkgs {
		if p.Name == "main" {
			SplitWholeProgram(p)
		}
	}
}

// SplitWholeProgram arranges the two builds of main package pmain, with
// -wholeprogram. The packages as loaded make the first build, which a
// copy of pmain links. pmain then imports copies of its dependencies, in
// the second build, whose Internal.FactsFrom (pmain's too) points to the
// first build's main package: they compile with what its link writes.
func SplitWholeProgram(pmain *Package) {
	first := copyPackage(pmain)
	copies := map[*Package]*Package{}
	var split func(p *Package) *Package
	split = func(p *Package) *Package {
		if p1 := copies[p]; p1 != nil {
			return p1
		}
		p1 := p
		if p != pmain {
			p1 = copyPackage(p)
			p1.Internal.ForMain = pmain.ImportPath
		}
		copies[p] = p1
		p1.Internal.FactsFrom = first
		for i, pp := range p1.Internal.Imports {
			p1.Internal.Imports[i] = split(pp)
		}
		return p1
	}
	split(pmain)

	if bi := pmain.Internal.BuildInfo; bi != nil {
		info := *bi
		info.Settings = slices.Clone(bi.Settings)
		appendBuildSetting(&info, "-wholeprogram", "true")
		slices.SortFunc(info.Settings, func(x, y debug.BuildSetting) int {
			return strings.Compare(x.Key, y.Key)
		})
		pmain.Internal.BuildInfo = &info
	}
}

func copyPackage(p *Package) *Package {
	p1 := new(Package)
	*p1 = *p
	p1.Imports = slices.Clone(p.Imports)
	p1.Internal.Imports = slices.Clone(p.Internal.Imports)
	return p1
}
