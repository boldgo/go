// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Initimage runs a program's package initializers at build time, where
// it can, and writes the state they leave as an init image: the contents
// of the packages' globals and of the objects they point to, which the
// linker places in the program's data instead of running those
// initializers at startup.
//
// The go command runs it for 'go build -initimage', with a configuration
// file that describes the program's packages:
//
//	go tool initimage [-v] -o image.json config.json
//
// An initializer runs at build time only if its effect is the same at
// every run of the program: it reads nothing outside the program, such as
// the environment, files, the clock or CPU features, and the interpreter
// can follow everything it does. The state of a package whose initializer
// cannot run at build time is computed at startup, as without an image,
// and so is the state of the packages that read it.
package main

import (
	"cmd/internal/objabi"
	"cmd/internal/objfile"
	"cmp"
	"container/heap"
	"encoding/json"
	"flag"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"internal/buildcfg"
	"log"
	"maps"
	"os"
	"runtime"
	"runtime/debug"
	"runtime/pprof"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"

	"golang.org/x/tools/go/ssa"

	"cmd/initimage/internal/interp"
	"cmd/initimage/internal/native"
)

// config is what the go command writes for the tool.
type config struct {
	GOOS, GOARCH string
	Packages     []pkgConfig
	// XVars are the variables the link sets with -X, as path.name.
	XVars []string
}

type pkgConfig struct {
	ImportPath string // the go command's
	LinkPath   string // the compiler's and linker's
	Dir        string
	GoFiles    []string          // absolute, after cgo
	ImportMap  map[string]string // import path in the source -> ImportPath
	GoVersion  string
	Archive    string // the compiled package
	// Embed is the package's //go:embed configuration, as the compiler's.
	Embed struct {
		Patterns map[string][]string
		Files    map[string]string
	}
}

var verbose = flag.Bool("v", false, "report the packages without an image, and why")

func usage() {
	fmt.Fprintf(os.Stderr, "usage: go tool initimage [-v] -o image.json config.json\n")
	fmt.Fprintf(os.Stderr, "       go tool initimage [-v] -capture report -binary file [-keep image.json] -o image.json\n")
	flag.PrintDefaults()
	os.Exit(2)
}

func main() {
	objabi.AddVersionFlag()
	log.SetFlags(0)
	log.SetPrefix("initimage: ")
	out := flag.String("o", "", "write the image to `file`")
	budget := flag.Int64("budget", 500_000_000, "the most instructions a package's initializer may run")
	cpuprofile := flag.String("cpuprofile", "", "write a CPU profile to `file`")
	memprofile := flag.String("memprofile", "", "write a heap profile to `file` before writing the image")
	memory := flag.Int64("memory", 0, "keep the heap near `MB` megabytes where it can, as GOMEMLIMIT does (default: 3/4 of the memory available)")
	cellBudget := flag.Int("cells", 0, "evaluate no more initializers once the state holds `n` cells, and leave the rest to startup (0: no limit)")
	capture := flag.String("capture", "", "make the image from the run of a binary linked with -initcapture=`report`")
	binary := flag.String("binary", "", "with -capture, the binary that ran")
	keepFrom := flag.String("keep", "", "with -capture, leave to startup what the image `file` leaves to it")
	plan := flag.String("plan", "", "with -capture, write to `file` what the next capture run must close, for each initializer")
	after := flag.String("after", "", "with -capture, the plan `file` the capture ran with")
	composed := flag.String("composed", "", "with -capture, read the composition of the effect summaries from `file` if an earlier run made it of the same ones, and write it there otherwise")
	flag.Usage = usage
	flag.Parse()
	if *cpuprofile != "" {
		f, err := os.Create(*cpuprofile)
		if err != nil {
			log.Fatal(err)
		}
		if err := pprof.StartCPUProfile(f); err != nil {
			log.Fatal(err)
		}
		defer pprof.StopCPUProfile()
	}
	switch {
	case *memory > 0:
		debug.SetMemoryLimit(*memory << 20)
	case os.Getenv("GOMEMLIMIT") == "":
		if n := memAvailable(); n > 0 {
			debug.SetMemoryLimit(n / 4 * 3)
		}
	}
	if *capture != "" {
		if *binary == "" || *out == "" || flag.NArg() != 0 {
			usage()
		}
		captureImage(*capture, *binary, *keepFrom, *plan, *after, *composed, *out)
		return
	}
	if flag.NArg() != 1 || *out == "" {
		usage()
	}
	data, err := os.ReadFile(flag.Arg(0))
	if err != nil {
		log.Fatal(err)
	}
	var cfg config
	if err := json.Unmarshal(data, &cfg); err != nil {
		log.Fatalf("%s: %v", flag.Arg(0), err)
	}
	interp.RuntimeVersion = runtimeVersion()

	embeds := map[*ssa.Global][]interp.EmbedFile{}
	prog, pkgs := load(&cfg, embeds)
	phase("load")
	var extern, xvars []*ssa.Global
	for _, p := range pkgs {
		extern = append(extern, p.extern...)
		xvars = append(xvars, p.xvars...)
	}
	linkPkgs, linkFuncs := links(pkgs)
	externPkg := func(path string) bool {
		return path == "runtime" || strings.HasPrefix(path, "internal/runtime/") ||
			path == "internal/cpu" || path == "golang.org/x/sys/cpu" || path == "vendor/golang.org/x/sys/cpu"
	}
	c := interp.NewCensus(prog, types.SizesFor("gc", cfg.GOARCH), extern, xvars, externPkg)
	c.Budget = *budget
	c.Links, c.LinkFuncs = linkPkgs, linkFuncs
	c.GlobalNames = map[*ssa.Global]string{}
	for _, p := range pkgs {
		for _, ln := range p.linknames {
			if g, ok := p.ssa.Members[ln[0]].(*ssa.Global); ok {
				c.GlobalNames[g] = ln[1]
			}
		}
	}
	work := map[*ssa.Package]bool{}
	for _, p := range pkgs {
		if p.ssa != nil && hasInitTask(p) {
			work[p.ssa] = true
		}
	}
	c.Work = func(p *ssa.Package) bool { return work[p] }
	for g, files := range embeds {
		c.SetEmbed(g, files)
	}

	order := initOrder(prog)
	results := map[*ssa.Package]interp.Result{}
	cells := 0
	for k, p := range order {
		// The image is the same whatever the machine: the budget counts
		// cells, not bytes. An initializer left to startup runs after
		// those before it, whose state the image holds, as it would.
		if *cellBudget > 0 && cells > *cellBudget {
			results[p] = interp.Result{Abort: &interp.Abort{Reason: fmt.Sprintf("the evaluation reached its budget of %d cells", *cellBudget)}}
			continue
		}
		t := time.Now()
		results[p] = c.Init(p)
		cells += results[p].Cells
		if d := time.Since(t); *verbose && d > 2*time.Second {
			r := results[p]
			what := "evaluated"
			if r.Abort != nil {
				what = r.Abort.Reason
				if len(what) > 80 {
					what = what[:80] + "..."
				}
			}
			fmt.Fprintf(os.Stderr, "slow: %s: %v (%d steps; %v finding its reach): %s\n", p.Pkg.Path(), d.Round(time.Millisecond), r.Steps, r.Reach.Round(time.Millisecond), what)
		}
		if k%100 == 99 {
			phase(fmt.Sprintf("evaluated %d of %d packages (%d cells)", k+1, len(order), cells))
		}
	}
	phase(fmt.Sprintf("evaluate (%d cells)", cells))
	if *verbose {
		built := 0
		for fn := range interp.AllFunctions(prog) {
			if len(fn.Blocks) > 0 {
				built++
			}
		}
		fmt.Fprintf(os.Stderr, "functions: %d built, %d run\n", built, len(interp.Called))
	}
	xset := map[string]bool{}
	for _, x := range cfg.XVars {
		xset[prefixName(x)] = true
	}
	img := writeImage(c, order, results, c.Work, xset)
	phase("image")
	if *memprofile != "" {
		f, err := os.Create(*memprofile)
		if err != nil {
			log.Fatal(err)
		}
		if err := pprof.WriteHeapProfile(f); err != nil {
			log.Fatal(err)
		}
		f.Close()
	}
	f, err := os.Create(*out)
	if err != nil {
		log.Fatal(err)
	}
	if err := json.NewEncoder(f).Encode(img); err != nil {
		log.Fatal(err)
	}
	if err := f.Close(); err != nil {
		log.Fatal(err)
	}
}

// memAvailable returns the memory the system has available for new
// work, or 0 if it does not know.
func memAvailable() int64 {
	data, err := os.ReadFile("/proc/meminfo")
	if err != nil {
		return 0
	}
	for line := range strings.Lines(string(data)) {
		if rest, ok := strings.CutPrefix(line, "MemAvailable:"); ok {
			kb, err := strconv.ParseInt(strings.TrimSuffix(strings.TrimSpace(rest), " kB"), 10, 64)
			if err != nil {
				return 0
			}
			return kb << 10
		}
	}
	return 0
}

var start = time.Now()

// phase reports, with -v, the time and memory a phase of the tool ends at.
func phase(name string) {
	if !*verbose {
		return
	}
	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	fmt.Fprintf(os.Stderr, "%s: %v, heap %d MB in use, %d MB from the system\n", name, time.Since(start).Round(time.Millisecond), ms.HeapInuse>>20, ms.Sys>>20)
}

// runtimeVersion is the runtime.Version the linker gives the program, as
// it sets runtime.buildVersion.
func runtimeVersion() string {
	v := buildcfg.Version
	if x := buildcfg.Experiment.String(); x != "" {
		sep := " "
		if !strings.Contains(v, "-") {
			sep = "-"
		}
		v += sep + "X:" + x
	}
	return v
}

// prefixName is the linker's form of a path.name, by which it matches -X
// flags with variables.
func prefixName(x string) string {
	dot := strings.LastIndex(x, ".")
	if dot < 0 {
		return x
	}
	return objabi.PathToPrefix(x[:dot]) + x[dot:]
}

// A pkg is one of the program's packages, from source.
type pkg struct {
	cfg   *pkgConfig
	types *types.Package
	ssa   *ssa.Package
	// extern and xvars are what scanVars finds; linknames, the
	// //go:linkname directives that name a target, as local and target.
	extern, xvars []*ssa.Global
	linknames     [][2]string
}

// load type-checks the program's packages from source and builds their
// SSA, in dependency order, and adds their //go:embed files to embeds.
// Each types.Package has the path the linker knows the package by. The
// syntax and type information of a package go once its SSA is built, so
// that one package's are held at a time, but for generic functions'.
func load(cfg *config, embeds map[*ssa.Global][]interp.EmbedFile) (*ssa.Program, []*pkg) {
	fset := token.NewFileSet()
	byPath := map[string]*pkgConfig{}
	for i := range cfg.Packages {
		p := &cfg.Packages[i]
		byPath[p.ImportPath] = p
	}
	sizes := types.SizesFor("gc", cfg.GOARCH)
	if sizes == nil {
		log.Fatalf("unknown GOARCH %s", cfg.GOARCH)
	}
	prog := ssa.NewProgram(fset, ssa.InstantiateGenerics)
	prog.CreatePackage(types.Unsafe, nil, nil, true)
	done := map[string]*pkg{}
	var pkgs []*pkg
	var check func(path string, stack []string) *types.Package
	check = func(path string, stack []string) *types.Package {
		if path == "unsafe" {
			return types.Unsafe
		}
		if p := done[path]; p != nil {
			return p.types
		}
		if slices.Contains(stack, path) {
			log.Fatalf("import cycle: %s", strings.Join(append(stack, path), " -> "))
		}
		pc := byPath[path]
		if pc == nil {
			log.Fatalf("%s: not in the configuration", path)
		}
		var files []*ast.File
		for _, name := range pc.GoFiles {
			f, err := parser.ParseFile(fset, name, nil, parser.ParseComments|parser.SkipObjectResolution)
			if err != nil {
				log.Fatal(err)
			}
			files = append(files, f)
		}
		for _, f := range files {
			for _, imp := range f.Imports {
				ip, err := strconv.Unquote(imp.Path.Value)
				if err != nil {
					log.Fatal(err)
				}
				check(resolve(pc, ip), append(stack, path))
			}
		}
		info := &types.Info{
			Types:        map[ast.Expr]types.TypeAndValue{},
			Defs:         map[*ast.Ident]types.Object{},
			Uses:         map[*ast.Ident]types.Object{},
			Implicits:    map[ast.Node]types.Object{},
			Instances:    map[*ast.Ident]types.Instance{},
			Scopes:       map[ast.Node]*types.Scope{},
			Selections:   map[*ast.SelectorExpr]*types.Selection{},
			FileVersions: map[*ast.File]string{},
		}
		tc := &types.Config{
			GoVersion: pc.GoVersion,
			Sizes:     sizes,
			Importer: importerFunc(func(ip string) (*types.Package, error) {
				return check(resolve(pc, ip), nil), nil
			}),
		}
		tp, err := tc.Check(pc.LinkPath, fset, files, info)
		if err != nil {
			log.Fatalf("%s: %v", path, err)
		}
		p := &pkg{cfg: pc, types: tp}
		p.ssa = prog.CreatePackage(tp, files, info, true)
		p.ssa.Build()
		p.extern, p.xvars = scanVars(p, files, info)
		scanEmbeds(p, files, embeds)
		p.linknames = linknames(files)
		shed(files, info)
		done[path] = p
		pkgs = append(pkgs, p)
		return tp
	}
	for i := range cfg.Packages {
		check(cfg.Packages[i].ImportPath, nil)
	}
	return prog, pkgs
}

// shed lets go what the syntax and type information of a package whose
// SSA is built hold beyond what the SSA builder still needs: the syntax
// and type information of generic functions, from which it builds
// instances. An ssa.Function keeps the syntax it was built from, so the
// bodies of the others are cut from it.
func shed(files []*ast.File, info *types.Info) {
	type span struct{ lo, hi token.Pos }
	var generic []span
	var cut []ast.Node
	for _, f := range files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && isGeneric(fd) {
				generic = append(generic, span{fd.Pos(), fd.End()})
				continue
			}
			ast.Inspect(d, func(n ast.Node) bool {
				switch n.(type) {
				case *ast.FuncDecl, *ast.FuncLit, *ast.RangeStmt:
					cut = append(cut, n)
				}
				return true
			})
		}
	}
	for _, n := range cut {
		switch n := n.(type) {
		case *ast.FuncDecl:
			n.Body = nil
		case *ast.FuncLit:
			n.Body = nil
		case *ast.RangeStmt:
			n.Body = nil
		}
	}
	info.InitOrder, info.FileVersions = nil, nil
	if len(generic) == 0 {
		return
	}
	slices.SortFunc(generic, func(a, b span) int { return cmp.Compare(a.lo, b.lo) })
	in := func(n ast.Node) bool {
		p := n.Pos()
		i, _ := slices.BinarySearchFunc(generic, p, func(s span, p token.Pos) int { return cmp.Compare(s.lo, p) })
		if i < len(generic) && generic[i].lo == p {
			return true
		}
		return i > 0 && p < generic[i-1].hi
	}
	info.Types = within(info.Types, in)
	info.Defs = within(info.Defs, in)
	info.Uses = within(info.Uses, in)
	info.Implicits = within(info.Implicits, in)
	info.Instances = within(info.Instances, in)
	info.Scopes = within(info.Scopes, in)
	info.Selections = within(info.Selections, in)
}

// isGeneric reports whether fd declares a generic function or a method of
// a generic type.
func isGeneric(fd *ast.FuncDecl) bool {
	if fd.Type.TypeParams != nil {
		return true
	}
	if fd.Recv == nil || len(fd.Recv.List) == 0 {
		return false
	}
	t := fd.Recv.List[0].Type
	for {
		switch x := t.(type) {
		case *ast.StarExpr:
			t = x.X
			continue
		case *ast.ParenExpr:
			t = x.X
			continue
		case *ast.IndexExpr, *ast.IndexListExpr:
			return true
		}
		return false
	}
}

// within returns the entries of m whose keys in reports true for.
func within[K interface {
	comparable
	ast.Node
}, V any](m map[K]V, in func(ast.Node) bool) map[K]V {
	out := make(map[K]V)
	for k, v := range m {
		if in(k) {
			out[k] = v
		}
	}
	return out
}

func resolve(p *pkgConfig, path string) string {
	if q, ok := p.ImportMap[path]; ok {
		return q
	}
	return path
}

type importerFunc func(path string) (*types.Package, error)

func (f importerFunc) Import(path string) (*types.Package, error) { return f(path) }

// hasInitTask reports whether p's compiled package has an inittask: work
// for its initializer at startup.
func hasInitTask(p *pkg) bool {
	f, err := objfile.Open(p.cfg.Archive)
	if err != nil {
		log.Fatal(err)
	}
	defer f.Close()
	name := objabi.PathToPrefix(p.cfg.LinkPath) + "..inittask"
	for _, e := range f.Entries() {
		syms, err := e.Symbols()
		if err != nil {
			log.Fatalf("%s: %v", p.cfg.Archive, err)
		}
		for _, s := range syms {
			if s.Name == name && s.Code != 'U' {
				return true
			}
		}
	}
	return false
}

// scanVars finds p's variables whose values are set outside Go
// initialization (linknamed) and the strings the linker may set with -X:
// those with no initializer or a constant one.
func scanVars(p *pkg, files []*ast.File, info *types.Info) (extern, xvars []*ssa.Global) {
	sp := p.ssa
	for _, file := range files {
		for _, cg := range file.Comments {
			for _, cm := range cg.List {
				f := strings.Fields(cm.Text)
				if len(f) >= 2 && f[0] == "//go:linkname" {
					if g, ok := sp.Members[f[1]].(*ssa.Global); ok {
						extern = append(extern, g)
					}
				}
			}
		}
	}
	inited := map[*types.Var]bool{}
	for _, in := range info.InitOrder {
		constant := len(in.Lhs) == 1 && info.Types[in.Rhs].Value != nil
		for _, v := range in.Lhs {
			inited[v] = !constant
		}
	}
	scope := p.types.Scope()
	for _, name := range scope.Names() {
		v, ok := scope.Lookup(name).(*types.Var)
		if !ok {
			continue
		}
		if b, ok := v.Type().Underlying().(*types.Basic); !ok || b.Kind() != types.String {
			continue
		}
		if inited[v] {
			continue
		}
		if g, ok := sp.Members[name].(*ssa.Global); ok {
			xvars = append(xvars, g)
		}
	}
	return
}

// scanEmbeds finds p's //go:embed variables and their files, which the
// go command matched with the patterns as it does for the compiler.
func scanEmbeds(p *pkg, files []*ast.File, embeds map[*ssa.Global][]interp.EmbedFile) {
	if len(p.cfg.Embed.Patterns) == 0 {
		return
	}
	for _, file := range files {
		for _, d := range file.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, spec := range gd.Specs {
				vs := spec.(*ast.ValueSpec)
				doc := vs.Doc
				if doc == nil && len(gd.Specs) == 1 {
					doc = gd.Doc
				}
				if doc == nil || len(vs.Names) != 1 {
					continue
				}
				names := map[string]bool{}
				found := false
				for _, c := range doc.List {
					f := strings.Fields(c.Text)
					if len(f) == 0 || f[0] != "//go:embed" {
						continue
					}
					found = true
					for _, pat := range f[1:] {
						if u, err := strconv.Unquote(pat); err == nil {
							pat = u
						}
						for _, name := range p.cfg.Embed.Patterns[pat] {
							names[name] = true
						}
					}
				}
				g, ok := p.ssa.Members[vs.Names[0].Name].(*ssa.Global)
				if !found || !ok {
					continue
				}
				var files []interp.EmbedFile
				for _, name := range slices.Sorted(maps.Keys(names)) {
					data, err := os.ReadFile(p.cfg.Embed.Files[name])
					if err != nil {
						log.Fatal(err)
					}
					files = append(files, interp.EmbedFile{Name: name, Data: string(data)})
				}
				embeds[g] = files
			}
		}
	}
}

// linknames returns the //go:linkname directives in files that name a
// target.
func linknames(files []*ast.File) [][2]string {
	var out [][2]string
	for _, file := range files {
		for _, cg := range file.Comments {
			for _, cm := range cg.List {
				if f := strings.Fields(cm.Text); len(f) == 3 && f[0] == "//go:linkname" {
					out = append(out, [2]string{f[1], f[2]})
				}
			}
		}
	}
	return out
}

// links returns, for each package, the packages its //go:linkname
// directives name, in either direction: a package reaches a package whose
// function it pulls, and one whose function it implements reaches it.
func links(pkgs []*pkg) (map[*ssa.Package][]*ssa.Package, map[*ssa.Function]*ssa.Function) {
	byPath := map[string]*ssa.Package{}
	for _, p := range pkgs {
		byPath[p.types.Path()] = p.ssa
	}
	out := map[*ssa.Package][]*ssa.Package{}
	funcs := map[*ssa.Function]*ssa.Function{}
	for _, p := range pkgs {
		self := p.ssa
		for _, ln := range p.linknames {
			target := ln[1]
			slash := strings.LastIndex(target, "/")
			dot := strings.Index(target[slash+1:], ".")
			if dot < 0 {
				continue
			}
			dot += slash + 1
			other := byPath[target[:dot]]
			if self == nil || other == nil || other == self {
				continue
			}
			out[self] = append(out[self], other)
			out[other] = append(out[other], self)
			local, remote := self.Func(ln[0]), other.Func(target[dot+1:])
			switch {
			case local == nil || remote == nil:
			case len(local.Blocks) == 0 && len(remote.Blocks) > 0:
				funcs[local] = remote
			case len(local.Blocks) > 0 && len(remote.Blocks) == 0:
				funcs[remote] = local
			}
		}
	}
	return out, funcs
}

// initOrder is the linker's: repeatedly the package with the least path
// among those whose imports are all initialized.
func initOrder(prog *ssa.Program) []*ssa.Package {
	all := prog.AllPackages()
	byTypes := map[*types.Package]*ssa.Package{}
	for _, p := range all {
		byTypes[p.Pkg] = p
	}
	waiting := map[*ssa.Package]int{}
	users := map[*ssa.Package][]*ssa.Package{}
	for _, p := range all {
		for _, imp := range p.Pkg.Imports() {
			if d := byTypes[imp]; d != nil {
				waiting[p]++
				users[d] = append(users[d], p)
			}
		}
	}
	var q pq
	for _, p := range all {
		if waiting[p] == 0 {
			heap.Push(&q, p)
		}
	}
	var order []*ssa.Package
	for q.Len() > 0 {
		p := heap.Pop(&q).(*ssa.Package)
		order = append(order, p)
		for _, u := range users[p] {
			if waiting[u]--; waiting[u] == 0 {
				heap.Push(&q, u)
			}
		}
	}
	if len(order) != len(all) {
		log.Fatalf("import cycle: ordered %d of %d packages", len(order), len(all))
	}
	return order
}

type pq []*ssa.Package

func (q pq) Len() int           { return len(q) }
func (q pq) Less(i, j int) bool { return q[i].Pkg.Path() < q[j].Pkg.Path() }
func (q pq) Swap(i, j int)      { q[i], q[j] = q[j], q[i] }
func (q *pq) Push(x any)        { *q = append(*q, x.(*ssa.Package)) }
func (q *pq) Pop() any {
	old := *q
	x := old[len(old)-1]
	*q = old[:len(old)-1]
	return x
}

// writeImage chooses the packages with initialization work that
// evaluated, read only packages with images or without initialization
// work, and hold nothing an image cannot, and returns their image.
func writeImage(c *interp.Census, order []*ssa.Package, results map[*ssa.Package]interp.Result, hasWork func(*ssa.Package) bool, xset map[string]bool) *interp.Image {
	in := map[*ssa.Package]bool{}
	why := map[*ssa.Package]string{}
	tried := map[*ssa.Package]bool{} // packages without work the image came to need
	for _, p := range order {
		r := results[p]
		if !r.OK || !hasWork(p) {
			if *verbose && r.Abort != nil && hasWork(p) {
				why[p] = r.Abort.Reason
			}
			continue
		}
		// The image drops the initializer, which must still make
		// these calls.
		if len(r.Residual) > 0 {
			why[p] = "calls " + strings.Join(r.Residual, ", ")
			continue
		}
		if r.Startup != "" {
			why[p] = "holds " + r.Startup
			continue
		}
		if x := setXRead(r, xset); x != "" {
			why[p] = "reads " + x + ", which -X sets"
			continue
		}
		in[p] = true
	}
	// An initializer that wrote another package's state, as a
	// registration does, has an image with that package and only with it.
	for _, p := range order {
		if !in[p] {
			continue
		}
		for q := range results[p].Writes {
			if !in[q] && !hasWork(q) && !tried[q] && results[q].OK {
				in[q] = true
				tried[q] = true
			}
		}
	}
	for {
		for changed := true; changed; {
			changed = false
			for _, p := range order {
				for q := range results[p].Writes {
					switch {
					case in[p] && !in[q]:
						delete(in, p)
						why[p] = "writes state of " + q.Pkg.Path() + ", which has no image"
						changed = true
					case !in[p] && in[q]:
						delete(in, q)
						why[q] = p.Pkg.Path() + ", which has no image, writes its state"
						changed = true
					}
				}
			}
			for p := range in {
				for d := range results[p].Reads {
					// A package without an image recomputes at startup
					// what p read, unless its order can differ.
					if hasWork(d) && !in[d] && (!results[d].OK || results[d].MapIter) {
						delete(in, p)
						why[p] = "reads " + d.Pkg.Path() + ", which has no image"
						changed = true
						break
					}
				}
			}
		}
		var pkgs []*ssa.Package
		xv := map[*ssa.Package][]string{}
		for _, p := range order {
			if in[p] {
				pkgs = append(pkgs, p)
				for _, g := range results[p].XReads {
					xv[p] = append(xv[p], interp.LinkPath(g.Pkg.Pkg)+"."+g.Name())
				}
			}
		}
		img, errs, need, _ := c.Image(pkgs, xv)
		if e := errs[nil]; len(e) > 0 {
			log.Fatal(strings.Join(e, "; "))
		}
		if len(errs) == 0 {
			if *verbose {
				var reasons []string
				for p, w := range why {
					reasons = append(reasons, p.Pkg.Path()+": "+w)
				}
				sort.Strings(reasons)
				for _, r := range reasons {
					fmt.Fprintln(os.Stderr, "no image:", r)
				}
				fmt.Fprintf(os.Stderr, "image: %d packages, %d symbols\n", len(pkgs), len(img.Syms))
			}
			return img
		}
		added := false
		for _, p := range need {
			r := results[p]
			if !tried[p] && r.OK && len(r.Residual) == 0 && r.Startup == "" && setXRead(r, xset) == "" {
				in[p] = true
				tried[p] = true
				added = true
			}
		}
		if added {
			continue
		}
		for p, e := range errs {
			delete(in, p)
			why[p] = strings.Join(e, "; ")
		}
	}
}

// setXRead returns a string r read that -X sets, if any.
func setXRead(r interp.Result, xset map[string]bool) string {
	for _, g := range r.XReads {
		if x := interp.LinkPath(g.Pkg.Pkg) + "." + g.Name(); xset[prefixName(x)] {
			return x
		}
	}
	return ""
}

// captureImage writes the image of a capture's run.
func captureImage(report, binary, keepFrom, plan, after, composed, out string) {
	opt := native.Options{Plan: plan, After: after, Composed: composed}
	if *verbose {
		opt.Log = os.Stderr
	}
	if keepFrom != "" {
		data, err := os.ReadFile(keepFrom)
		if err != nil {
			log.Fatal(err)
		}
		var img interp.Image
		if err := json.Unmarshal(data, &img); err != nil {
			log.Fatalf("%s: %v", keepFrom, err)
		}
		// The packages it has an image of, and their initializers that
		// still run.
		imaged := map[string][]string{}
		for _, p := range img.Packages {
			imaged[p.Path] = p.Inits
		}
		opt.Kept = func(pkg, name string) bool {
			inits, ok := imaged[pkg]
			return !ok || slices.Contains(inits, name)
		}
	}
	img, err := native.Convert(report, binary, opt)
	if err != nil {
		log.Fatal(err)
	}
	data, err := json.Marshal(img)
	if err != nil {
		log.Fatal(err)
	}
	if err := os.WriteFile(out, data, 0o666); err != nil {
		log.Fatal(err)
	}
}
