// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import (
	"cmd/internal/obj"
	"cmd/internal/objabi"
	"cmd/internal/src"
	"cmd/link/internal/loader"
	"cmd/link/internal/sym"
	"encoding/json"
	"fmt"
	"internal/abi"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
)

// Init images. An evaluator run before the link computes the state some
// packages' initializers leave and writes it as symbol contents: the
// globals' data and new objects they point to. The -initimage flag names
// that file. The linker writes the image into the program's data and does
// not schedule those packages' initializers, whose code is then dead
// unless something else uses it.

type initImage struct {
	Packages []struct {
		Path  string
		XVars []string
		// Inits are the package's initializers, by their names in it,
		// that still run at startup.
		Inits []string
	}
	Syms []imageSym
	// Version, if set, is the runtime.Version the image's initializers
	// read, which must be the program's.
	Version string
	// Strict makes a global the image names that the program lacks an
	// error: an image made from a capture of this program holds only
	// globals it has.
	Strict bool
}

// runtimeVersion is the program's runtime.Version.
var runtimeVersion string

type imageSym struct {
	Name   string
	Global bool
	Size   int64
	Data   []byte
	Ptrs   []int64 // a new object's pointer words, by its type
	Relocs []imageReloc
	RO     bool
	Align  int32 // a new object's, 8 if 0
	// Closure, if set, makes the symbol a closure, of the function
	// literal at a position in a package (its symbol prefix), the
	// variables of which are in cells: the ones it captures by reference
	// point to them, the others copy them. A function literal in an
	// instance of a generic function also has the instance's shapes,
	// which its code is for, and dictionary.
	Closure *struct {
		Pkg, File string
		Line, Col int
		Vars      []struct {
			Name string
			Sym  string
			Off  int64
		}
		Shapes string
		Dict   string
	}
}

type imageReloc struct {
	Off  int64
	Sym  string
	Add  int64
	Text bool
	Kind string
	// Pkg, for a function, is the package whose copy of it this is.
	Pkg string
}

var (
	// imageTasks maps the inittask symbols of the packages the image
	// initializes to the tasks that run what remains, or 0.
	imageTasks = map[loader.Sym]loader.Sym{}
	// imageMasks holds the pointer words of the image's new objects,
	// which have no Go type.
	imageMasks = map[loader.Sym][]int64{}
)

func (ctxt *Link) initImage() {
	file := *flagInitImage
	if file == "" {
		return
	}
	data, err := os.ReadFile(file)
	if err != nil {
		Exitf("init image: %v", err)
	}
	var img initImage
	if err := json.Unmarshal(data, &img); err != nil {
		Exitf("init image %s: %v", file, err)
	}
	if img.Version != "" && img.Version != runtimeVersion {
		Exitf("init image: made for runtime.Version %q, linking %q", img.Version, runtimeVersion)
	}
	ldr := ctxt.loader
	for _, p := range img.Packages {
		for _, x := range p.XVars {
			dot := strings.LastIndex(x, ".")
			if _, ok := strdata[objabi.PathToPrefix(x[:dot])+x[dot:]]; ok {
				Exitf("init image: the state of %s depends on %s, which -X sets", p.Path, x)
			}
		}
	}
	syms := make([]loader.Sym, len(img.Syms))
	byName := ctxt.imageClosures(img.Syms)
	// Symbols local to their package, such as the compiler's static
	// temporaries, are not in the name table; a name of one only is
	// unambiguous.
	var all map[string]loader.Sym
	anyName := func(name string) loader.Sym {
		if all == nil {
			all = map[string]loader.Sym{}
			for i := loader.Sym(1); i < loader.Sym(ldr.NSym()); i++ {
				n := ldr.SymName(i)
				if _, dup := all[n]; dup {
					all[n] = 0
				} else {
					all[n] = i
				}
			}
		}
		return all[name]
	}
	// Read-only objects without pointers, such as strings, share the
	// program's string data, or each other's, when their contents and
	// alignment match.
	type constKey struct {
		data  string
		align int32
	}
	var consts map[constKey]loader.Sym
	for i, s := range img.Syms {
		if s.Align == 0 {
			img.Syms[i].Align = 8
			s.Align = 8
		}
		if s.RO && len(s.Relocs) == 0 {
			if consts == nil {
				consts = map[constKey]loader.Sym{}
				for i := loader.Sym(1); i < loader.Sym(ldr.NSym()); i++ {
					if strings.HasPrefix(ldr.SymName(i), "go:string.") {
						consts[constKey{string(ldr.Data(i)), 1}] = i
					}
				}
			}
			k := constKey{string(s.Data) + strings.Repeat("\x00", int(s.Size)-len(s.Data)), s.Align}
			if c, ok := consts[k]; ok {
				byName[s.Name] = c
				continue
			}
			name := s.Name
			if s.Align == 1 {
				// Strings go with the program's, packed.
				name = "go:string." + name
			}
			syms[i] = ldr.CreateStaticSym(name)
			consts[k] = syms[i]
			byName[s.Name] = syms[i]
			continue
		}
		if s.Global {
			g := ldr.Lookup(s.Name, 0)
			if g == 0 && img.Strict {
				if g = anyName(s.Name); g == 0 {
					Exitf("init image: no global %s", s.Name)
				}
			}
			if g == 0 {
				continue
			}
			if size := ldr.SymSize(g); size != s.Size {
				Exitf("init image: %s has size %d, the image %d", s.Name, size, s.Size)
			}
			syms[i] = g
		} else {
			syms[i] = ldr.CreateStaticSym(s.Name)
		}
		byName[s.Name] = syms[i]
	}
	var hashed map[string]loader.Sym
	missing := map[string]string{} // by name, the package of the copy wanted
	// A function can have copies by the same name that are not in the
	// name table, content-addressed, such as a closure in a generic
	// function's instantiation for a shape, or one inlined in several
	// places: they are of the same code, and the image takes the one of
	// the package its run had, if any.
	var copies map[string][]loader.Sym
	textCopy := func(name, pkg string) loader.Sym {
		if copies == nil {
			copies = map[string][]loader.Sym{}
			for i := loader.Sym(1); i < loader.Sym(ldr.NSym()); i++ {
				if ldr.SymType(i).IsText() {
					n := ldr.SymName(i)
					copies[n] = append(copies[n], i)
				}
			}
		}
		cs := copies[name]
		for _, c := range cs {
			if ldr.SymPkg(c) == pkg {
				return c
			}
		}
		if len(cs) > 0 {
			return cs[0]
		}
		return 0
	}
	target := func(name, pkg string, text bool) loader.Sym {
		if s, ok := byName[name]; ok && s != 0 {
			return s
		}
		if text {
			if s := ldr.Lookup(name, sym.ABIToVersion(obj.ABIInternal)); s != 0 {
				return s
			}
		}
		s := ldr.Lookup(name, 0)
		if s == 0 && (strings.HasPrefix(name, "go:itab.") || strings.HasPrefix(name, "type:")) {
			// Content-addressable symbols are not in the name table.
			if hashed == nil {
				hashed = map[string]loader.Sym{}
				for i := loader.Sym(1); i < loader.Sym(ldr.NSym()); i++ {
					if n := ldr.SymName(i); strings.HasPrefix(n, "go:itab.") || strings.HasPrefix(n, "type:") {
						if _, ok := hashed[n]; !ok {
							hashed[n] = i
						}
					}
				}
			}
			s = hashed[name]
		}
		if s == 0 && strings.HasPrefix(name, "go:itab.") {
			s = ctxt.synthItab(name, hashed)
		}
		if s == 0 && img.Strict {
			s = anyName(name)
		}
		if s == 0 && text {
			s = textCopy(name, pkg)
		}
		if s == 0 {
			missing[name] = pkg
		}
		return s
	}
	for i, s := range img.Syms {
		if syms[i] == 0 {
			continue
		}
		sb := ldr.MakeSymbolUpdater(syms[i])
		sb.ResetRelocs()
		d := make([]byte, s.Size)
		copy(d, s.Data)
		sb.SetData(d)
		sb.SetSize(s.Size)
		switch t := sb.Type(); {
		case s.Global:
			// A global stays in its section, FIPS or not, scanned or not
			// by its type, for the pointers the program stores in it
			// later; it has contents now.
			switch t {
			case sym.SNOPTRBSS:
				sb.SetType(sym.SNOPTRDATA)
			case sym.SBSS:
				sb.SetType(sym.SDATA)
			}
		case s.RO:
			sb.SetType(sym.SRODATA)
		case len(s.Ptrs) > 0:
			sb.SetType(sym.SDATA)
		default:
			sb.SetType(sym.SNOPTRDATA)
		}
		sb.SetReadOnly(false)
		for _, r := range s.Relocs {
			t := target(r.Sym, r.Pkg, r.Text)
			if t == 0 {
				continue
			}
			sb.SetAddrPlus(ctxt.Arch, r.Off, t, r.Add)
			if r.Kind == "type" || r.Kind == "itab" {
				// The type is in an interface, as a conversion
				// would mark it, so its methods stay for type
				// assertions and reflection.
				u, _ := sb.AddRel(objabi.R_USEIFACE)
				u.SetSym(t)
				u.SetOff(int32(r.Off))
			}
		}
		if s.Global {
			continue
		}
		sb.SetAlign(s.Align)
		ldr.SetAttrLocal(syms[i], true)
		if !s.RO && len(s.Ptrs) > 0 {
			slices.Sort(s.Ptrs)
			imageMasks[syms[i]] = s.Ptrs
		}
	}
	if len(missing) > 0 {
		// What the program has of each name tells why.
		has := map[string][]string{}
		for i := loader.Sym(1); i < loader.Sym(ldr.NSym()); i++ {
			n := ldr.SymName(i)
			if _, ok := missing[n]; ok {
				has[n] = append(has[n], fmt.Sprintf("%s %v v%d", ldr.SymPkg(i), ldr.SymType(i), ldr.SymVersion(i)))
			}
		}
		var b strings.Builder
		for _, n := range slices.Sorted(maps.Keys(missing)) {
			fmt.Fprintf(&b, "\n\t%s", n)
			if p := missing[n]; p != "" {
				fmt.Fprintf(&b, " of %s", p)
			}
			fmt.Fprintf(&b, "; the program has %d: %s", len(has[n]), strings.Join(has[n], ", "))
		}
		Exitf("init image: no symbols%s", b.String())
	}
	for _, p := range img.Packages {
		prefix := objabi.PathToPrefix(p.Path)
		t := ldr.Lookup(prefix+"..inittask", 0)
		if t == 0 {
			continue
		}
		imageTasks[t] = 0
		if len(p.Inits) == 0 {
			continue
		}
		// An initTask (runtime/proc.go) that runs only those.
		b := ldr.MakeSymbolBuilder("go:initimage.inittask." + prefix)
		b.SetType(sym.SNOPTRDATA)
		b.AddUint32(ctxt.Arch, 0)
		b.AddUint32(ctxt.Arch, uint32(len(p.Inits)))
		for _, n := range p.Inits {
			f := ldr.Lookup(prefix+"."+n, abiInternalVer)
			if f == 0 {
				Exitf("init image: no initializer %s of %s", n, p.Path)
			}
			b.AddAddr(ctxt.Arch, f)
		}
		imageTasks[t] = b.Sym()
	}
}

// synthItab builds the itab name, go:itab.T,I, which only the runtime
// creates in the program: the image holds a T in an I that a type
// assertion made. It returns 0 if the types are not in the program.
func (ctxt *Link) synthItab(name string, types map[string]loader.Sym) loader.Sym {
	ldr := ctxt.loader
	arch := ctxt.Arch
	rest := strings.TrimPrefix(name, "go:itab.")
	comma := strings.LastIndexByte(rest, ',')
	if comma < 0 {
		return 0
	}
	tsym, isym := types["type:"+rest[:comma]], types["type:"+rest[comma+1:]]
	if tsym == 0 || isym == 0 {
		return 0
	}
	ip := ldr.Data(isym)
	n := int(decodetypeIfaceMethodCount(arch, ip))
	irelocs := ldr.Relocs(isym)
	marr := decodeReloc(ldr, isym, &irelocs, int32(commonsize(arch)+arch.PtrSize))
	tp := ldr.Data(tsym)
	if !decodetypeHasUncommon(arch, tp) {
		return 0
	}
	trelocs := ldr.Relocs(tsym)
	uoff := abi.RTypeSize(decodetypeKind(arch, tp), arch.PtrSize)
	mcount := int(decodeInuxi(arch, tp[uoff+4:], 2))
	moff := uoff + int(decodeInuxi(arch, tp[uoff+4+2+2:], 4))
	s := ldr.CreateStaticSym(name)
	sb := ldr.MakeSymbolUpdater(s)
	sb.SetType(sym.SRODATA)
	sb.SetAddr(arch, 0, isym)
	sb.SetAddr(arch, int64(arch.PtrSize), tsym)
	sb.SetUint32(arch, int64(2*arch.PtrSize), uint32(decodeInuxi(arch, tp[2*arch.PtrSize:], 4)))
	fun := int64(2*arch.PtrSize + 8)
	for k := 0; k < n; k++ {
		ioff := int(marr.Add()) + k*8
		iname := decodetypeName(ldr, isym, &irelocs, ioff)
		ityp := decodeRelocSym(ldr, isym, &irelocs, int32(ioff+4))
		var ifn loader.Sym
		for j := 0; j < mcount; j++ {
			off := moff + j*16
			if decodetypeName(ldr, tsym, &trelocs, off) == iname && decodeRelocSym(ldr, tsym, &trelocs, int32(off+4)) == ityp {
				ifn = decodeRelocSym(ldr, tsym, &trelocs, int32(off+8))
				break
			}
		}
		if ifn == 0 {
			return 0
		}
		sb.SetAddr(arch, fun+int64(k*arch.PtrSize), ifn)
	}
	if n == 0 {
		sb.SetUint(arch, fun, 0)
	}
	sb.SetAlign(int32(arch.PtrSize))
	ldr.SetItab(s)
	return s
}

type closureVar struct {
	name      string
	byval     bool
	off, size int64
}

type funcLit struct {
	name string
	sym  loader.Sym
	size int64
	vars []closureVar
}

type funcLitKey struct {
	pkg, file string
	line, col uint
	shapes    string
}

// imageClosures lays out the image's closures as the compiler does. It
// returns the functions they refer to by name.
func (ctxt *Link) imageClosures(syms []imageSym) map[string]loader.Sym {
	funcs := map[string]loader.Sym{}
	var lits map[funcLitKey]*funcLit
	var byName map[string]*imageSym
	for i := range syms {
		s := &syms[i]
		c := s.Closure
		if c == nil {
			continue
		}
		if lits == nil {
			lits = ctxt.funcLits()
			byName = map[string]*imageSym{}
			for j := range syms {
				byName[syms[j].Name] = &syms[j]
			}
		}
		// The compiler's positions saturate.
		p := src.MakePos(nil, uint(c.Line), uint(c.Col))
		lit, ok := lits[funcLitKey{c.Pkg, c.File, p.Line(), p.Col(), c.Shapes}]
		switch {
		case !ok:
			Exitf("init image: no function literal at %s:%d:%d in %s", c.File, c.Line, c.Col, c.Pkg)
		case lit == nil:
			Exitf("init image: function literals share %s:%d:%d in %s", c.File, c.Line, c.Col, c.Pkg)
		}
		dict := slices.IndexFunc(lit.vars, func(cv closureVar) bool { return cv.name == ".dict" })
		if n := len(c.Vars) + min(dict+1, 1); n != len(lit.vars) {
			Exitf("init image: %s captures %d variables, the image %d", lit.name, len(lit.vars), n)
		}
		funcs[lit.name] = lit.sym
		s.Size = lit.size
		s.Data = make([]byte, lit.size)
		s.Relocs = []imageReloc{{Sym: lit.name, Text: true}}
		s.RO = true
		s.Align = int32(ctxt.Arch.PtrSize)
		if dict >= 0 {
			if cv := lit.vars[dict]; !cv.byval || c.Dict == "" {
				Exitf("init image: %s has no dictionary", lit.name)
			}
			s.Relocs = append(s.Relocs, imageReloc{Off: lit.vars[dict].off, Sym: c.Dict})
		}
		for _, v := range c.Vars {
			k := slices.IndexFunc(lit.vars, func(cv closureVar) bool { return cv.name == v.Name })
			if k < 0 {
				Exitf("init image: %s does not capture %s", lit.name, v.Name)
			}
			cv := lit.vars[k]
			if !cv.byval {
				s.Relocs = append(s.Relocs, imageReloc{Off: cv.off, Sym: v.Sym, Add: v.Off})
				continue
			}
			cell := byName[v.Sym]
			end := v.Off + cv.size
			if cell == nil || cell.Closure != nil || end > cell.Size {
				Exitf("init image: %s captures %s by value, which the image does not hold", lit.name, v.Name)
			}
			if v.Off < int64(len(cell.Data)) {
				copy(s.Data[cv.off:cv.off+cv.size], cell.Data[v.Off:min(end, int64(len(cell.Data)))])
			}
			for _, r := range cell.Relocs {
				if v.Off <= r.Off && r.Off < end {
					r.Off += cv.off - v.Off
					s.Relocs = append(s.Relocs, r)
				}
			}
		}
	}
	return funcs
}

// funcLits reads the descriptions of the program's function literals
// (cmd/compile/internal/gc/closureinfo.go) and indexes them by the
// package they are in, their position and, for those in instances of
// generic functions, the instance's shapes, which the package that
// instantiates it has the code for. Those in methods of generic types are
// left out. The functions are content addressable: an R_KEEP relocation,
// not their name, finds them.
func (ctxt *Link) funcLits() map[funcLitKey]*funcLit {
	ldr := ctxt.loader
	lits := map[funcLitKey]*funcLit{}
	for i := loader.Sym(1); i < loader.Sym(ldr.NSym()); i++ {
		name := ldr.SymName(i)
		if !strings.HasSuffix(name, "..closureinfo") {
			continue
		}
		at := map[int32]loader.Sym{}
		relocs := ldr.Relocs(i)
		for k := range relocs.Count() {
			if r := relocs.At(k); r.Type() == objabi.R_KEEP {
				at[r.Off()] = r.Sym()
			}
		}
		off := int32(0)
		for _, line := range strings.Split(string(ldr.Data(i)), "\n") {
			start := off
			off += int32(len(line)) + 1
			if line == "" {
				continue
			}
			num := func(s string) int64 {
				n, err := strconv.ParseInt(s, 10, 64)
				if err != nil {
					Exitf("init image: %s: %q: %v", name, line, err)
				}
				return n
			}
			f := strings.Split(line, "\t")
			if len(f) < 5 {
				Exitf("init image: %s: %q", name, line)
			}
			pkg, shapes, ok := funcLitOf(f[0])
			if !ok {
				continue
			}
			lit := &funcLit{name: f[0], sym: at[start], size: num(f[4])}
			if lit.sym == 0 {
				Exitf("init image: %s: no function at %d", name, start)
			}
			for _, v := range f[5:] {
				p := strings.Split(v, ":")
				if len(p) != 4 {
					Exitf("init image: %s: %q", name, line)
				}
				lit.vars = append(lit.vars, closureVar{name: p[0], byval: p[1] == "true", off: num(p[2]), size: num(p[3])})
			}
			k := funcLitKey{pkg, f[1], uint(num(f[2])), uint(num(f[3])), shapes}
			if l, dup := lits[k]; dup && (l == nil || l.name != lit.name) {
				lit = nil
			} else if dup {
				continue
			}
			lits[k] = lit
		}
	}
	return lits
}

// funcLitOf returns the package of the function literal that has symbol
// name and, if it is in an instance of a generic function, the instance's
// shapes. It reports false for one in a method of a generic type.
func funcLitOf(name string) (pkg, shapes string, ok bool) {
	base, inst, generic := strings.Cut(name, "[")
	pkg = base
	if i := strings.LastIndexByte(pkg, '/'); i >= 0 {
		pkg = pkg[i:]
	}
	dot := strings.IndexByte(pkg, '.')
	if dot < 0 {
		return "", "", false
	}
	pkg = base[:len(base)-len(pkg)+dot]
	if !generic {
		return pkg, "", true
	}
	if strings.Contains(base, "(") {
		return "", "", false
	}
	depth := 1
	for i := range len(inst) {
		switch inst[i] {
		case '[':
			depth++
		case ']':
			if depth--; depth == 0 {
				return pkg, inst[:i], true
			}
		}
	}
	return "", "", false
}

// dumpSizes writes, if $GOLINK_SYMSIZES names a file, a line for each
// symbol the link keeps: its name, size, kind, package and address,
// tab-separated. Comparing the lines of two links tells what an init
// image costs or saves for each package, static data the symbol table
// leaves out too, and the addresses show the padding between symbols.
// A capture link writes them to its report's file plus ".syms", with the
// Go type of each global as a sixth field.
func (ctxt *Link) dumpSizes() {
	file := os.Getenv("GOLINK_SYMSIZES")
	capture := *flagInitCapture != ""
	if capture {
		file = *flagInitCapture + ".syms"
	}
	if file == "" {
		return
	}
	ldr := ctxt.loader
	var b strings.Builder
	for s := loader.Sym(1); s < loader.Sym(ldr.NSym()); s++ {
		// A container's size is its members'.
		if !ldr.AttrReachable(s) || ldr.SymSize(s) == 0 || ldr.OuterSym(s) == 0 && ldr.SubSym(s) != 0 {
			continue
		}
		if capture && ldr.SymType(s).IsDWARF() {
			continue
		}
		if o := ldr.OuterSym(s); capture && o != 0 {
			// Some carriers' members, go:func.*'s, hold no address.
			if v, ov := ldr.SymValue(s), ldr.SymValue(o); v < ov || v >= ov+ldr.SymSize(o) {
				continue
			}
		}
		b.WriteString(ldr.SymName(s))
		b.WriteByte('\t')
		b.WriteString(strconv.FormatInt(ldr.SymSize(s), 10))
		b.WriteByte('\t')
		b.WriteString(ldr.SymType(s).String())
		b.WriteByte('\t')
		b.WriteString(ldr.SymPkg(s))
		b.WriteByte('\t')
		b.WriteString(strconv.FormatInt(ldr.SymValue(s), 10))
		if capture {
			b.WriteByte('\t')
			if t := ldr.SymGoType(s); t != 0 {
				b.WriteString(ldr.SymName(t))
			} else {
				b.WriteByte('-')
			}
		}
		b.WriteByte('\n')
	}
	if err := os.WriteFile(file, []byte(b.String()), 0o666); err != nil {
		Exitf("%v", err)
	}
}
