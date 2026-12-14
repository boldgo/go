// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package flow writes, for each function, a summary of how values that can
// carry a dynamic type (interfaces, funcs, template sets, containers of
// those) and strings move through it. The linker solves the summaries of
// the reachable functions to find which methods reflection can call.
//
// A summary is a list of ops over the function's nodes. Nodes 0 to n-1 are
// the receiver, params and results, in order; then the closure variables;
// then locals and temporaries. Struct fields are field-based (one node per
// field of a struct type, keyed by the type), slices, maps and channels are
// objects per allocation site, arrays are their elements, and a pointer to
// a tracked non-struct value stands for what it points to. Anything the
// summary cannot follow becomes an unknown source (any value, or any
// string) or an escape (a sink the linker treats as reaching anywhere).
package flow

import (
	"encoding/binary"
	"fmt"
	"internal/abi"
	"slices"
	"strings"

	"cmd/compile/internal/base"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/reflectdata"
	"cmd/compile/internal/staticdata"
	"cmd/compile/internal/typecheck"
	"cmd/compile/internal/types"
	"cmd/internal/flowsum"
	"cmd/internal/obj"
	"cmd/internal/objabi"
)

// Mode is base.Debug.FlowSum: 0 off, 1 dynamic types only, 2 also strings.
func Mode() int { return base.Debug.FlowSum }

// Funcs writes the summaries of fns.
func Funcs(fns []*ir.Func) {
	if Mode() == 0 {
		return
	}
	for _, fn := range fns {
		Func(fn)
	}
}

// initBodies holds the bodies of package init functions as they were
// before static initialization moved assignments into data.
var initBodies = map[*ir.Func][]ir.Node{}

// StaticInit records the body of the package init function fn before
// static initialization, so that its summary covers the assignments that
// become data.
func StaticInit(fn *ir.Func, body []ir.Node) {
	if Mode() != 0 {
		initBodies[fn] = body
	}
}

// Func makes fn's summary, which the object writer emits as an aux symbol
// of fn's text symbol.
func Func(fn *ir.Func) {
	if fn.Nname == nil || ir.IsBlank(fn.Nname) || len(fn.Body) == 0 {
		return
	}
	s := &fsum{fn: fn, nodes: map[*ir.Name]int32{}, symIdx: map[*obj.LSym]int{}, strIdx: map[string]int{}, track: map[*types.Type]bool{}}
	s.init()
	body, ok := initBodies[fn]
	if !ok {
		body = fn.Body
	}
	s.findConstStrs(body)
	s.stmts(body)
	// An ABI wrapper has the symbol of what it wraps; its own is by ABI.
	lsym := fn.LinksymABI(fn.ABI)
	sum := s.finish()
	if base.Ctxt.FlowSyms == nil {
		base.Ctxt.FlowSyms = map[*obj.LSym]*obj.LSym{}
	}
	base.Ctxt.FlowSyms[lsym] = sum
	if Mode() >= 3 {
		s.dump(lsym, sum)
	}
}

func (s *fsum) dump(fn, sum *obj.LSym) {
	d, err := flowsum.Decode(sum.P)
	if err != nil {
		base.Fatalf("flow: %v: %v", fn.Name, err)
	}
	fmt.Printf("flow %s: %d params, %d closure vars, %d nodes, %d ops, %d bytes\n", fn.Name, d.NParam, d.NClosure, d.NNodes, len(d.Ops), len(sum.P))
	for _, op := range d.Ops {
		fmt.Printf("\t%s\n", d.Format(op, func(i int64) string { return s.syms[i].Name }))
	}
}

type fsum struct {
	fn     *ir.Func
	byrefs []int
	nodes  map[*ir.Name]int32
	next   int32
	nparam int
	inRefl int // depth of bodies inlined from reflect

	ops    []byte
	nops   int
	syms   []*obj.LSym
	symIdx map[*obj.LSym]int
	strs   []string
	strIdx map[string]int
	track  map[*types.Type]bool

	keyCopies map[*ir.AssignStmt]int32 // see findKeyCopies
	funcBox   map[int32]bool           // the nodes of funcs converted to interfaces
	constStrs map[*ir.Name][]string    // see findConstStrs
	keyStrs   map[*ir.Name][]string    // the strings a range gives these, its values
}

func (s *fsum) init() {
	for _, f := range s.fn.Type().RecvParamsResults() {
		if s.byref(f.Type) {
			s.byrefs = append(s.byrefs, int(s.next))
		}
		if n, ok := f.Nname.(*ir.Name); ok && n != nil && !ir.IsBlank(n) {
			s.nodes[n] = s.next
		}
		s.next++
	}
	s.nparam = int(s.next)
	for _, cv := range s.fn.ClosureVars {
		s.nodes[cv] = s.next
		s.next++
	}
}

// dictOf returns the dictionary x is, or nil: the function's or that of a
// generic function inlined into it. A dictionary is a pointer to an array,
// so that typecheck makes x[i] of it (*x)[i].
func dictOf(x ir.Node) *ir.Name {
	if x.Op() == ir.ODEREF {
		x = x.(*ir.StarExpr).X
	}
	if n, ok := x.(*ir.Name); ok && isDictVar(n) {
		return n
	}
	return nil
}

func isDictName(n *ir.Name) bool {
	return n.Class != ir.PEXTERN && n.Sym() != nil && n.Sym().Name == typecheck.LocalDictName
}

// isDictVar reports whether n holds a dictionary: the function's, or a
// temporary of the compiler's, such as the one in which the closure made for
// a method value or a go statement in shaped code captures the method's.
func isDictVar(n *ir.Name) bool {
	if isDictName(n) {
		return true
	}
	if n.Class == ir.PEXTERN || n.Class == ir.PFUNC || !n.Canonical().AutoTemp() {
		return false
	}
	return isDictType(n.Type())
}

// isDictType reports whether t is the type of a dictionary.
func isDictType(t *types.Type) bool {
	return t.IsPtr() && t.Elem().IsArray() && t.Elem().Elem().Kind() == types.TUINTPTR
}

func (s *fsum) temp() int32 {
	n := s.next
	s.next++
	return n
}

// node returns n's node, or -1 if n is a global or a func.
func (s *fsum) node(n *ir.Name) int32 {
	if n.Class == ir.PEXTERN || n.Class == ir.PFUNC {
		return -1
	}
	if id, ok := s.nodes[n]; ok {
		return id
	}
	id := s.temp()
	s.nodes[n] = id
	return id
}

// Tracked reports whether values of type t can carry labels.
func (s *fsum) tracked(t *types.Type) bool {
	if t == nil {
		return false
	}
	if r, ok := s.track[t]; ok {
		return r
	}
	s.track[t] = false // recursive types
	r := false
	switch t.Kind() {
	case types.TINTER, types.TFUNC:
		r = true
	case types.TSTRING:
		r = Mode() >= 2
	case types.TSTRUCT:
		r = handle(t)
	case types.TPTR:
		e := t.Elem()
		r = isTemplate(t) || (e.Kind() != types.TSTRUCT || handle(e)) && s.tracked(e) || e.IsShape() && e.HasPointers()
	case types.TSLICE, types.TARRAY, types.TCHAN:
		r = s.tracked(t.Elem())
	case types.TMAP:
		r = s.tracked(t.Key()) || s.tracked(t.Elem())
	}
	if !r && t.IsShape() && t.HasPointers() {
		r = true
	}
	s.track[t] = r
	return r
}

// isReflPkg reports whether path is reflect or internal/reflectlite.
func isReflPkg(path string) bool {
	return path == "reflect" || path == "internal/reflectlite"
}

// reflHandle reports whether t is a reflect.Value, a reflect.MapIter or
// an internal/reflectlite.Value, or a type defined as one of the Values,
// or their shape, or reflection's descriptor type rtype, whose labels are
// the descriptors. Outside the reflect packages, a value of such a type is
// tracked as a handle: its labels are what it refers to.
func reflHandle(t *types.Type) bool {
	return !isReflPkg(base.Ctxt.Pkgpath) && reflHandleType(t)
}

// reflHandleType reports whether t is a type reflHandle reports outside
// the reflect packages.
func reflHandleType(t *types.Type) bool {
	if t.Kind() != types.TSTRUCT {
		return false
	}
	if sym := t.Sym(); sym != nil && sym.Pkg != nil && isReflPkg(sym.Pkg.Path) && (sym.Name == "Value" || sym.Name == "rtype" || sym.Name == "MapIter" && sym.Pkg.Path == "reflect") {
		return true
	}
	fs := t.Fields()
	if len(fs) != 3 || fs[2].Embedded == 0 {
		return false
	}
	f := fs[2].Type.Sym()
	return f != nil && f.Name == "flag" && f.Pkg != nil && isReflPkg(f.Pkg.Path)
}

// handle reports whether a value of the struct type t is tracked as a
// handle: a reflHandle, or a wrapper of one or of a StructField's Type.
func handle(t *types.Type) bool {
	return reflHandle(t) || wrapField(t) >= 0
}

// wrapField returns the index of the field of the struct type t that is a
// handle and t's only field with pointers, which makes t a wrapper of it,
// tracked as it is; or -1. The field's key holds what it does as well, for
// reflection and unsafe code, which read it there. A reflect.StructField
// is a wrapper of its Type, whose node the linker gives the descriptors
// of the fields the call that made it describes; its other fields are
// their keys'.
func wrapField(t *types.Type) int {
	if t.Kind() != types.TSTRUCT || isReflPkg(base.Ctxt.Pkgpath) || reflHandle(t) {
		return -1
	}
	if sym := t.Sym(); sym != nil && sym.Pkg != nil && isReflPkg(sym.Pkg.Path) {
		if sym.Pkg.Path == "reflect" && sym.Name == "StructField" {
			for i, f := range t.Fields() {
				if f.Sym.Name == "Type" {
					return i
				}
			}
		}
		return -1
	}
	w := -1
	for i, f := range t.Fields() {
		if !f.Type.HasPointers() {
			continue
		}
		if w >= 0 || !handle(f.Type) {
			return -1
		}
		w = i
	}
	return w
}

// wrapSel reports whether sel selects the handle a wrapper is tracked as.
func wrapSel(sel *ir.SelectorExpr) bool {
	t := sel.X.Type()
	if t.IsPtr() {
		t = t.Elem()
	}
	i := wrapField(t)
	return i >= 0 && t.Field(i) == sel.Selection
}

// isTemplate reports whether t is *text/template.Template or
// *html/template.Template.
func isTemplate(t *types.Type) bool {
	if !t.IsPtr() {
		return false
	}
	e := t.Elem()
	if e.Sym() == nil || e.Sym().Name != "Template" || e.Sym().Pkg == nil {
		return false
	}
	p := e.Sym().Pkg.Path
	return p == "text/template" || p == "html/template"
}

// inTemplatePkg reports whether the package being compiled is
// text/template or html/template. Outside them, a template not made by
// their funcs is of an unknown set.
func inTemplatePkg() bool {
	p := base.Ctxt.Pkgpath
	return p == "text/template" || p == "html/template"
}

func (s *fsum) container(t *types.Type) bool {
	switch t.Kind() {
	case types.TSLICE, types.TMAP, types.TCHAN:
		return s.tracked(t)
	}
	return false
}

// Encoding.

func (s *fsum) op(code int, args ...int64) {
	// Code inlined from reflect is reflection's own: its unsafe pointers,
	// and the values it makes that the summary cannot follow, are values
	// reflection holds, as in reflect itself.
	switch {
	case code == flowsum.OpUnsafe:
		args = append(args, int64(min(s.inRefl, 1)))
	case code == flowsum.OpUnknown && s.inRefl > 0:
		code, args = flowsum.OpUnsafe, []int64{args[0] + 1, 0, 1}
	}
	if f := flowsum.Formats[code]; !strings.Contains(f, "L") && len(f) != len(args) {
		base.Fatalf("flow: op %d has %d operands, want %d", code, len(args), len(f))
	}
	s.nops++
	s.ops = binary.AppendUvarint(s.ops, uint64(code))
	for _, a := range args {
		s.ops = binary.AppendUvarint(s.ops, uint64(a))
	}
}

func (s *fsum) sym(l *obj.LSym) int64 {
	if i, ok := s.symIdx[l]; ok {
		return int64(i)
	}
	i := len(s.syms)
	s.syms = append(s.syms, l)
	s.symIdx[l] = i
	return int64(i)
}

func (s *fsum) str(v string) int64 {
	if i, ok := s.strIdx[v]; ok {
		return int64(i)
	}
	i := len(s.strs)
	s.strs = append(s.strs, v)
	s.strIdx[v] = i
	return int64(i)
}

// typeSym is t's type symbol, without asking for its descriptor.
func typeSym(t *types.Type) *obj.LSym { return types.TypeSym(t).Linksym() }

// objSym names the containers made with type t for the linker, which
// keeps one label per name: a named map type by its own name, so that a
// FuncMap is not one with every map[string]any, and other containers by
// their underlying type.
func objSym(t *types.Type) *obj.LSym {
	if t.IsMap() && t.Sym() != nil && !t.HasShape() {
		return typeSym(t)
	}
	return typeSym(t.Underlying())
}

// fieldKey names the struct type t for field nodes: its type symbol name,
// the generic type's name without type arguments for an instantiated one,
// or the names and kinds of its fields for an unnamed one, so that shaped
// and concrete code share the nodes.
func (s *fsum) fieldKey(t *types.Type) (int64, bool) {
	if t.IsPtr() {
		t = t.Elem()
	}
	if t.Sym() != nil {
		if name := t.Sym().Name; strings.IndexByte(name, '[') >= 0 {
			return s.str("generic:" + t.Sym().Pkg.Prefix + "." + name[:strings.IndexByte(name, '[')]), true
		}
	} else if t.IsStruct() {
		fs := t.Fields()
		return s.str(flowsum.AnonKey(len(fs), func(i int) (string, abi.Kind) {
			return fs[i].Sym.Name, reflectdata.ABIKindOfType(fs[i].Type)
		})), true
	}
	if t.HasShape() {
		return 0, false
	}
	return s.str(types.TypeSymName(t)), true
}

func opt(n int32) int64 { return int64(n) + 1 }

// exactStr reports whether the node of string expression n holds only the
// strings the summary gives it, not also the zero string a variable can.
func exactStr(n ir.Node) bool {
	switch n.Op() {
	case ir.OLITERAL, ir.OSLICESTR, ir.OADDSTR:
		return true
	}
	return false
}

// substrBound encodes bound b of a slice of the string x as
// flowsum.SubstrBound decodes it, or returns missing if there is no b.
func substrBound(x, b ir.Node, missing int64) int64 {
	if b == nil {
		return missing
	}
	if ir.IsSmallIntConst(b) && ir.Int64Val(b) >= 0 {
		return 2*ir.Int64Val(b) + 1
	}
	k := int64(0)
	if b.Op() == ir.OSUB {
		sub := b.(*ir.BinaryExpr)
		if !ir.IsSmallIntConst(sub.Y) || ir.Int64Val(sub.Y) < 0 {
			return 0
		}
		k, b = ir.Int64Val(sub.Y), sub.X
	}
	if b.Op() == ir.OLEN && ir.SameSafeExpr(b.(*ir.UnaryExpr).X, x) {
		return 2*k + 2
	}
	return 0
}

// resultClass returns the flowsum result class of type t.
func resultClass(t *types.Type) uint64 {
	switch {
	case t.IsString():
		return flowsum.ResString
	case !t.HasPointers():
		return flowsum.ResNone
	case t.IsInterface() && t.Sym() != nil && t.Sym().Name == "Type" && t.Sym().Pkg != nil && isReflPkg(t.Sym().Pkg.Path):
		return flowsum.ResReflType
	case t.IsStruct() && !t.HasShape() && !handle(t) && !reflHandleType(t):
		// Its fields are its key's.
		return flowsum.ResNone
	}
	return flowsum.ResAny
}

func (s *fsum) finish() *obj.LSym {
	var b []byte
	b = binary.AppendUvarint(b, flowsum.Version)
	b = binary.AppendUvarint(b, uint64(s.nparam))
	b = binary.AppendUvarint(b, uint64(s.fn.Type().NumResults()))
	b = binary.AppendUvarint(b, uint64(len(s.fn.ClosureVars)))
	b = binary.AppendUvarint(b, uint64(s.next))
	var flags uint64
	if s.fn.Wrapper() && s.fn.Type().Recv() != nil {
		flags |= flowsum.FlagWrapper
	}
	b = binary.AppendUvarint(b, flags)
	b = binary.AppendUvarint(b, uint64(len(s.byrefs)))
	for _, i := range s.byrefs {
		b = binary.AppendUvarint(b, uint64(i))
	}
	for _, f := range s.fn.Type().Results() {
		b = binary.AppendUvarint(b, resultClass(f.Type))
	}
	b = binary.AppendUvarint(b, uint64(len(s.strs)))
	for _, v := range s.strs {
		b = binary.AppendUvarint(b, uint64(len(v)))
		b = append(b, v...)
	}
	b = binary.AppendUvarint(b, uint64(s.nops))
	b = append(b, s.ops...)
	b = binary.AppendUvarint(b, uint64(len(s.syms)))
	off := len(b)
	b = append(b, make([]byte, len(s.syms))...)
	l := &obj.LSym{Type: objabi.SNOPTRDATA, Align: 1}
	l.Set(obj.AttrContentAddressable, true)
	l.WriteBytes(base.Ctxt, 0, b)
	for i, t := range s.syms {
		l.AddRel(base.Ctxt, obj.Reloc{Type: objabi.R_KEEP, Off: int32(off + i), Sym: t})
	}
	base.Ctxt.Data = append(base.Ctxt.Data, l)
	return l
}

// Statements.

func (s *fsum) stmts(l ir.Nodes) {
	for _, n := range l {
		s.stmt(n)
	}
}

func (s *fsum) stmt(n ir.Node) {
	if n == nil {
		return
	}
	s.stmts(n.Init())
	switch n.Op() {
	case ir.OFALL, ir.OINLMARK, ir.OBREAK, ir.OCONTINUE, ir.OGOTO, ir.OLABEL, ir.ODCL:
	case ir.OBLOCK:
		s.stmts(n.(*ir.BlockStmt).List)
	case ir.OIF:
		n := n.(*ir.IfStmt)
		s.discard(n.Cond)
		s.stmts(n.Body)
		s.stmts(n.Else)
	case ir.OCHECKNIL:
		s.discard(n.(*ir.UnaryExpr).X)
	case ir.OFOR:
		n := n.(*ir.ForStmt)
		s.discard(n.Cond)
		s.stmt(n.Post)
		s.stmts(n.Body)
	case ir.ORANGE:
		s.rangeStmt(n.(*ir.RangeStmt))
	case ir.OSWITCH:
		n := n.(*ir.SwitchStmt)
		if guard, ok := n.Tag.(*ir.TypeSwitchGuard); ok {
			x := s.expr(guard.X)
			for _, cas := range n.Cases {
				if v := cas.Var; v != nil && s.tracked(v.Type()) {
					src, st := x, guard.X.Type()
					if !types.Identical(v.Type(), st) {
						src, st = s.assert(x, v.Type()), v.Type()
					}
					s.assignNode(v, src, st)
				}
			}
		} else {
			s.discard(n.Tag)
		}
		for _, cas := range n.Cases {
			s.stmts(cas.Init())
			for _, e := range cas.List {
				s.discard(e)
			}
			s.stmts(cas.Body)
		}
	case ir.OSELECT:
		for _, cas := range n.(*ir.SelectStmt).Cases {
			s.stmt(cas.Comm)
			s.stmts(cas.Body)
		}
	case ir.ORECV:
		s.discardSkipInit(n)
	case ir.OSEND:
		n := n.(*ir.SendStmt)
		ch := s.expr(n.Chan)
		v := s.expr(n.Value)
		s.storeElem(ch, flowsum.PartElem, v, n.Value.Type(), n.Chan.Type().Elem())
	case ir.OAS:
		n := n.(*ir.AssignStmt)
		if x, ok := s.keyCopies[n]; ok {
			s.keyCopy(n, x)
			break
		}
		s.assign(n.X, n.Y)
	case ir.OASOP:
		n := n.(*ir.AssignOpStmt)
		if n.AsOp == ir.OADD && n.X.Type().IsString() {
			x, y := s.expr(n.X), s.expr(n.Y)
			lits := uint64(0)
			if exactStr(n.Y) {
				lits = 2
			}
			t := s.temp()
			s.op(flowsum.OpConcat, int64(t), int64(lits), 2, opt(x), opt(y))
			s.store(n.X, t, n.X.Type())
			break
		}
		s.discard(n.Y)
		if s.tracked(n.X.Type()) {
			s.store(n.X, s.unknown(n.X.Type()), n.X.Type())
		} else {
			s.discard(n.X)
		}
	case ir.OAS2:
		n := n.(*ir.AssignListStmt)
		srcs := make([]int32, len(n.Rhs))
		for i, r := range n.Rhs {
			srcs[i] = s.expr(r)
		}
		for i, l := range n.Lhs {
			s.store(l, srcs[i], n.Rhs[i].Type())
		}
	case ir.OAS2DOTTYPE, ir.OAS2MAPR, ir.OAS2RECV, ir.OSELRECV2:
		n := n.(*ir.AssignListStmt)
		r := n.Rhs[0]
		v := s.expr(r)
		s.store(n.Lhs[0], v, r.Type())
		s.store(n.Lhs[1], -1, nil)
	case ir.OAS2FUNC:
		n := n.(*ir.AssignListStmt)
		s.stmts(n.Rhs[0].Init())
		res := s.callSkipInit(n.Rhs[0])
		results := n.Rhs[0].Type().Fields()
		for i, l := range n.Lhs {
			var r int32 = -1
			if i < len(res) {
				r = res[i]
			}
			s.store(l, r, results[i].Type)
		}
	case ir.ORETURN:
		n := n.(*ir.ReturnStmt)
		results := s.fn.Type().Results()
		for i, r := range n.Results {
			v := s.expr(r)
			res, _ := results[i].Nname.(*ir.Name)
			if res != nil && v >= 0 {
				s.assignNode(res, v, r.Type())
			}
		}
	case ir.OCALLFUNC, ir.OCALLMETH, ir.OCALLINTER, ir.OINLCALL:
		s.callSkipInit(n)
	case ir.OCLEAR, ir.OCLOSE, ir.ODELETE, ir.OPRINT, ir.OPRINTLN, ir.ORECOVER, ir.OCOPY, ir.OPANIC:
		s.exprSkipInit(n)
	case ir.OGO, ir.ODEFER:
		s.callSkipInit(n.(*ir.GoDeferStmt).Call)
	case ir.OTAILCALL:
		s.callSkipInit(n.(*ir.TailCallStmt).Call)
	default:
		base.FatalfAt(n.Pos(), "flow: unexpected stmt %v", n.Op())
	}
}

func (s *fsum) rangeStmt(n *ir.RangeStmt) {
	xt := n.X.Type()
	x := s.expr(n.X)
	var kt, vt *types.Type
	k, v := int32(-1), int32(-1)
	switch {
	case xt.IsArray() || xt.IsPtr() && xt.Elem().IsArray():
		vt = xt
		if xt.IsPtr() {
			vt = xt.Elem()
		}
		vt = vt.Elem()
		if s.tracked(vt) {
			v = x
		}
	case xt.IsSlice():
		vt = xt.Elem()
		v = s.loadElem(x, flowsum.PartElem, vt)
		strs, ok := s.rangeStrs(n.X)
		if val, isName := n.Value.(*ir.Name); ok && n.Def && isName && !val.Addrtaken() && !assigns(n.Body, val) {
			if s.keyStrs == nil {
				s.keyStrs = map[*ir.Name][]string{}
			}
			s.keyStrs[val] = strs
		}
	case xt.IsMap():
		kt, vt = xt.Key(), xt.Elem()
		k = s.loadElem(x, flowsum.PartKey, kt)
		v = s.loadElem(x, flowsum.PartVal, vt)
		s.findKeyCopies(n, x)
	case xt.IsChan():
		kt = xt.Elem()
		k = s.loadElem(x, flowsum.PartElem, kt)
	}
	if n.Key != nil && !ir.IsBlank(n.Key) {
		s.store(n.Key, k, kt)
	}
	if n.Value != nil && !ir.IsBlank(n.Value) {
		s.store(n.Value, v, vt)
	}
	s.stmts(n.Body)
}

// findConstStrs finds the locals of body that are a slice literal of
// constant strings only ranged over, whose elements are those strings.
func (s *fsum) findConstStrs(body ir.Nodes) {
	lits := map[*ir.Name][]string{}
	refs := map[*ir.Name]int{}
	ok := map[*ir.Name]int{}
	ir.VisitList(body, func(n ir.Node) {
		switch n.Op() {
		case ir.ONAME:
			refs[n.(*ir.Name)]++
		case ir.ODCL:
			ok[n.(*ir.Decl).X]++
		case ir.OAS:
			n := n.(*ir.AssignStmt)
			if x, isName := n.X.(*ir.Name); isName {
				if strs, isLit := constStrs(n.Y); isLit {
					if _, dup := lits[x]; dup {
						strs = nil
					}
					lits[x] = strs
					ok[x]++
				}
			}
		case ir.ORANGE:
			if x, isName := n.(*ir.RangeStmt).X.(*ir.Name); isName {
				ok[x]++
			}
		case ir.OCLOSURE:
			for _, cv := range n.(*ir.ClosureExpr).Func.ClosureVars {
				refs[cv.Canonical()]++
			}
		}
	})
	for x, strs := range lits {
		if strs != nil && x.Class == ir.PAUTO && !x.Addrtaken() && refs[x] == ok[x] {
			if s.constStrs == nil {
				s.constStrs = map[*ir.Name][]string{}
			}
			s.constStrs[x] = strs
		}
	}
}

// constStrs returns the strings of n if it is a slice literal of constant
// strings.
func constStrs(n ir.Node) ([]string, bool) {
	if n == nil || n.Op() != ir.OSLICELIT || !n.Type().Elem().IsString() {
		return nil, false
	}
	var strs []string
	for _, e := range n.(*ir.CompLitExpr).List {
		if e.Op() != ir.OLITERAL {
			return nil, false
		}
		strs = append(strs, ir.StringVal(e))
	}
	return strs, true
}

// rangeStrs returns the strings a range over x gives, if they are known.
func (s *fsum) rangeStrs(x ir.Node) ([]string, bool) {
	if x, isName := x.(*ir.Name); isName {
		strs, ok := s.constStrs[x]
		return strs, ok
	}
	return constStrs(x)
}

// keyedMap reports whether the values of map type t are also kept by key:
// see flowsum.OpKeyStore.
func keyedMap(t *types.Type) bool {
	return t.IsMap() && t.Key().IsString() && (t.Elem().IsInterface() || t.Elem().Kind() == types.TFUNC)
}

// findKeyCopies finds the stores m[k] = v in the body of n, a range with k
// and v over the map at node x, that copy each key with its value.
func (s *fsum) findKeyCopies(n *ir.RangeStmt, x int32) {
	k, ok := n.Key.(*ir.Name)
	v, ok2 := n.Value.(*ir.Name)
	if x < 0 || !ok || !ok2 || k.Addrtaken() || v.Addrtaken() {
		return
	}
	if assigns(n.Body, k, v) {
		return
	}
	var copies []*ir.AssignStmt
	ir.VisitList(n.Body, func(y ir.Node) {
		a, ok := y.(*ir.AssignStmt)
		if !ok || a.Op() != ir.OAS || a.Y != ir.Node(v) || a.X.Op() != ir.OINDEXMAP {
			return
		}
		m := a.X.(*ir.IndexExpr)
		if m.Index == ir.Node(k) && keyedMap(m.X.Type()) && types.Identical(m.X.Type().Elem(), v.Type()) {
			copies = append(copies, a)
		}
	})
	if s.keyCopies == nil {
		s.keyCopies = map[*ir.AssignStmt]int32{}
	}
	for _, c := range copies {
		s.keyCopies[c] = x
	}
}

// assigns reports whether body may assign to one of names: it does, or
// has a closure.
func assigns(body ir.Nodes, names ...*ir.Name) bool {
	sets := func(l ir.Node) bool {
		x, ok := l.(*ir.Name)
		return ok && slices.Contains(names, x)
	}
	return slices.ContainsFunc(body, func(n ir.Node) bool {
		return ir.Any(n, func(y ir.Node) bool {
			switch y.Op() {
			case ir.OCLOSURE:
				return true
			case ir.OAS:
				return sets(y.(*ir.AssignStmt).X)
			case ir.OASOP:
				return sets(y.(*ir.AssignOpStmt).X)
			case ir.OAS2, ir.OAS2DOTTYPE, ir.OAS2FUNC, ir.OAS2MAPR, ir.OAS2RECV, ir.OSELRECV2:
				return slices.ContainsFunc(y.(*ir.AssignListStmt).Lhs, sets)
			case ir.ORANGE:
				y := y.(*ir.RangeStmt)
				return sets(y.Key) || sets(y.Value)
			}
			return false
		})
	})
}

func (s *fsum) keyCopy(n *ir.AssignStmt, x int32) {
	m := n.X.(*ir.IndexExpr)
	d := s.expr(m.X)
	if d < 0 {
		s.escape(s.expr(m.Index))
		s.escape(s.expr(n.Y))
		return
	}
	s.op(flowsum.OpKeyCopy, int64(d), int64(x))
}

// Assignment.

func (s *fsum) assign(lhs, rhs ir.Node) {
	if rhs == nil {
		// Zeroing.
		s.store(lhs, -1, nil)
		return
	}
	s.store(lhs, s.expr(rhs), rhs.Type())
}

// assignNode flows src, a value of type st, into the variable n.
func (s *fsum) assignNode(n *ir.Name, src int32, st *types.Type) {
	if n.Class == ir.PEXTERN {
		s.storeGlobal(n, src, st)
		return
	}
	if !s.tracked(n.Type()) && !isDictVar(n) {
		return
	}
	dst := s.node(n)
	s.conv(dst, src, st, n.Type())
}

// conv flows src, of type st, into dst, of type dt, with the implicit
// conversion to an interface the assignment makes.
// convStore is conv for a store into memory: a string stored there holds
// only strings, whatever else the flow gives its node.
func (s *fsum) convStore(dst, src int32, st, dt *types.Type) {
	if dst >= 0 && src >= 0 && dt.IsString() {
		s.op(flowsum.OpStrConv, int64(dst), int64(src))
		return
	}
	s.conv(dst, src, st, dt)
}

func (s *fsum) conv(dst, src int32, st, dt *types.Type) {
	if dst < 0 {
		return
	}
	switch {
	case src < 0:
	case st != nil && st.IsString() && dt.IsInterface():
		s.op(flowsum.OpStrConv, int64(dst), int64(src))
	case s.byref(dt):
		s.op(flowsum.OpAlias, int64(dst), int64(src))
	case dt.IsInterface() && st != nil && !st.IsInterface() && s.byref(st):
		// Only its box: what it stands for is what the box points to.
	default:
		s.op(flowsum.OpCopy, int64(dst), int64(src))
	}
	if st != nil && dt.IsInterface() && !st.IsInterface() && st.Kind() != types.TNIL && !st.IsUntyped() {
		if src >= 0 && s.byref(st) {
			s.op(flowsum.OpBox, int64(dst), int64(src))
		}
		if st.HasShape() {
			s.op(flowsum.OpUnknown, int64(dst))
		} else {
			s.op(flowsum.OpType, int64(dst), s.sym(typeSym(st)))
		}
	}
}

// byref reports whether a value of type t stands for what it points to,
// so that its copies alias.
func (s *fsum) byref(t *types.Type) bool {
	switch {
	case t.IsShape():
		// As for the types it stands for: only a pointer or what holds one
		// in place, not a string or a reference type, which copies.
		switch t.Kind() {
		case types.TSTRING, types.TSLICE, types.TMAP, types.TCHAN, types.TFUNC, types.TINTER:
			return false
		}
		return t.HasPointers()
	case t.IsPtr():
		return !isTemplate(t) && s.tracked(t)
	case t.IsArray():
		return s.byref(t.Elem())
	}
	return false
}

// dictType returns a node for the type the dictionary slot n reads, or
// -1 if n is not a read of a slot.
func (s *fsum) dictType(n ir.Node) int32 {
	for n != nil && n.Op() == ir.OCONVNOP {
		n = n.(*ir.ConvExpr).X
	}
	if n == nil || n.Op() != ir.OINDEX {
		return -1
	}
	x := n.(*ir.IndexExpr)
	d := dictOf(x.X)
	if d == nil || x.Index.Op() != ir.OLITERAL {
		return -1
	}
	t := s.temp()
	s.op(flowsum.OpDictSlot, int64(t), int64(s.node(d)), ir.Int64Val(x.Index))
	return t
}

// assert returns a node for the interface x asserted to type t, which
// holds only the dynamic types that pass the assertion.
func (s *fsum) assert(x int32, t *types.Type) int32 {
	if x < 0 {
		return x
	}
	if t.HasShape() || s.byref(t) {
		return s.unbox(x)
	}
	d := s.temp()
	s.op(flowsum.OpAssert, int64(d), int64(x), s.sym(typeSym(t)))
	return d
}

// unbox returns a node aliasing the interface x that holds what the
// pointers its boxes hold point to, as a value that stands for what it
// points to does.
func (s *fsum) unbox(x int32) int32 {
	d := s.temp()
	s.op(flowsum.OpUnbox, int64(d), int64(x))
	return d
}

// fieldNode returns a node for the field key.i of type ft: a load of it,
// or a node aliasing it if ft is byref.
func (s *fsum) fieldNode(key, i int64, ft *types.Type) int32 {
	t := s.temp()
	if s.byref(ft) {
		s.op(flowsum.OpAliasField, int64(t), key, i)
	} else {
		s.op(flowsum.OpLoadField, int64(t), key, i)
	}
	return t
}

func (s *fsum) storeField(key, i int64, src int32, st, ft *types.Type) {
	t := s.temp()
	if s.byref(ft) {
		s.op(flowsum.OpAliasField, int64(t), key, i)
		s.conv(t, src, st, ft)
		return
	}
	s.convStore(t, src, st, ft)
	s.op(flowsum.OpStoreField, key, i, int64(t))
}

// globalNode returns a node for the global n: a load of it, or a node
// aliasing it if its type is byref.
func (s *fsum) globalNode(n *ir.Name) int32 {
	t := s.temp()
	g := s.sym(n.Linksym())
	s.op(flowsum.OpLoadGlobal, int64(t), g)
	if s.byref(n.Type()) {
		s.op(flowsum.OpStoreGlobal, g, int64(t))
	}
	return t
}

// store flows src, a value of type st, into the location lhs.
func (s *fsum) store(lhs ir.Node, src int32, st *types.Type) {
	if lhs == nil || ir.IsBlank(lhs) {
		return
	}
	switch lhs.Op() {
	case ir.ONAME:
		s.assignNode(lhs.(*ir.Name), src, st)
	case ir.ODOT, ir.ODOTPTR:
		lhs := lhs.(*ir.SelectorExpr)
		wrap := wrapSel(lhs)
		if !wrap {
			s.discardSkipInit(lhs.X)
		}
		if !s.tracked(lhs.Type()) {
			return
		}
		key, i, ok := s.field(lhs)
		if !ok {
			s.escape(src)
		} else {
			s.storeField(key, i, src, st, lhs.Type())
		}
		if !wrap {
			return
		}
		// A store to the handle a wrapper is tracked as is one to the
		// wrapper.
		if lhs.Op() == ir.ODOT {
			s.store(lhs.X, src, st)
			return
		}
		if p := s.expr(lhs.X); p >= 0 {
			s.conv(p, src, st, lhs.Type())
		} else {
			s.escape(src)
		}
	case ir.OINDEX:
		lhs := lhs.(*ir.IndexExpr)
		s.discard(lhs.Index)
		if lhs.X.Type().IsArray() {
			s.store(lhs.X, src, st)
			return
		}
		if lhs.X.Type().IsString() {
			return
		}
		c := s.expr(lhs.X)
		s.storeElem(c, flowsum.PartElem, src, st, lhs.Type())
	case ir.OINDEXMAP:
		lhs := lhs.(*ir.IndexExpr)
		m := s.expr(lhs.X)
		k := s.expr(lhs.Index)
		mt := lhs.X.Type()
		s.storeElem(m, flowsum.PartKey, k, lhs.Index.Type(), mt.Key())
		if keyedMap(mt) {
			s.keyStore(m, lhs.Index, src, st, mt.Elem())
			return
		}
		s.storeElem(m, flowsum.PartVal, src, st, mt.Elem())
	case ir.ODEREF:
		lhs := lhs.(*ir.StarExpr)
		p := s.expr(lhs.X)
		if s.tracked(lhs.Type()) {
			if p < 0 {
				s.escape(src)
				return
			}
			s.conv(p, src, st, lhs.Type())
		}
	case ir.OCONVNOP:
		s.store(lhs.(*ir.ConvExpr).X, src, st)
	default:
		s.discard(lhs)
		s.escape(src)
	}
}

func (s *fsum) storeGlobal(n *ir.Name, src int32, st *types.Type) {
	if !s.tracked(n.Type()) {
		return
	}
	if s.byref(n.Type()) {
		s.conv(s.globalNode(n), src, st, n.Type())
		return
	}
	t := s.temp()
	s.convStore(t, src, st, n.Type())
	s.op(flowsum.OpStoreGlobal, s.sym(n.Linksym()), int64(t))
}

func (s *fsum) storeElem(c int32, part int, src int32, st, et *types.Type) {
	if !s.tracked(et) {
		return
	}
	if c < 0 {
		s.escape(src)
		return
	}
	t := s.temp()
	if s.byref(et) {
		s.op(flowsum.OpAliasElem, int64(t), int64(c), int64(part), s.typeName(et))
		s.conv(t, src, st, et)
		return
	}
	s.convStore(t, src, st, et)
	s.op(flowsum.OpStoreElem, int64(c), int64(part), int64(t), s.typeName(et))
}

// keyStore stores src, of type st, under key in the maps at c, of values
// of type et: by key if key is a constant and src a func.
func (s *fsum) keyStore(c int32, key ir.Node, src int32, st, et *types.Type) {
	fn := st != nil && st.Kind() == types.TFUNC || s.funcBox[src]
	if !fn || key.Op() != ir.OLITERAL {
		s.storeElem(c, flowsum.PartVal, src, st, et)
		return
	}
	if !s.tracked(et) {
		return
	}
	if c < 0 {
		s.escape(src)
		return
	}
	t := s.temp()
	s.convStore(t, src, st, et)
	s.op(flowsum.OpKeyStore, int64(c), s.str(ir.StringVal(key)), int64(t), s.typeName(et))
}

// keyLoad loads what is under key in the maps at c, of values of type et:
// by key if the strings key can be are known.
func (s *fsum) keyLoad(c int32, key ir.Node, et *types.Type) int32 {
	var keys []string
	switch {
	case key.Op() == ir.OLITERAL:
		keys = []string{ir.StringVal(key)}
	case key.Op() == ir.ONAME:
		keys = s.keyStrs[key.(*ir.Name)]
	}
	if keys == nil || c < 0 {
		return s.loadElem(c, flowsum.PartVal, et)
	}
	t := s.temp()
	for _, k := range keys {
		s.op(flowsum.OpKeyLoad, int64(t), int64(c), s.str(k), s.typeName(et))
	}
	return t
}

func (s *fsum) loadElem(c int32, part int, et *types.Type) int32 {
	if !s.tracked(et) {
		return -1
	}
	t := s.temp()
	if c < 0 {
		s.unknownInto(t, et)
		return t
	}
	if s.byref(et) {
		s.op(flowsum.OpAliasElem, int64(t), int64(c), int64(part), s.typeName(et))
	} else {
		s.op(flowsum.OpLoadElem, int64(t), int64(c), int64(part), s.typeName(et))
	}
	return t
}

// typeName returns the type operand for t: its link string, or absent for
// a shape.
func (s *fsum) typeName(t *types.Type) int64 {
	if t == nil || t.HasShape() {
		return 0
	}
	return s.str(t.LinkString()) + 1
}

func (s *fsum) escape(src int32) {
	if src >= 0 {
		s.op(flowsum.OpEscape, int64(src))
	}
}

// field returns the key and index of the field sel selects.
func (s *fsum) field(sel *ir.SelectorExpr) (int64, int64, bool) {
	st := sel.X.Type()
	if st.IsPtr() {
		st = st.Elem()
	}
	key, ok := s.fieldKey(st)
	if !ok {
		return 0, 0, false
	}
	for i, f := range st.Fields() {
		if f == sel.Selection {
			return key, int64(i), true
		}
	}
	return 0, 0, false
}

// Expressions.

func (s *fsum) discard(n ir.Node) {
	if n == nil {
		return
	}
	s.stmts(n.Init())
	s.discardSkipInit(n)
}

func (s *fsum) discardSkipInit(n ir.Node) {
	s.exprSkipInit(n)
}

// expr evaluates n and returns the node holding its value, or -1 if it
// carries no label.
func (s *fsum) expr(n ir.Node) int32 {
	if n == nil {
		return -1
	}
	s.stmts(n.Init())
	return s.exprSkipInit(n)
}

// unknown returns a node holding any value of type t: any string if t is
// a string type.
func (s *fsum) unknown(t *types.Type) int32 {
	n := s.temp()
	s.unknownInto(n, t)
	return n
}

func (s *fsum) unknownInto(n int32, t *types.Type) {
	if t != nil && t.IsString() {
		s.op(flowsum.OpStrUnknown, int64(n))
		return
	}
	s.op(flowsum.OpUnknown, int64(n))
}

func (s *fsum) exprSkipInit(n ir.Node) int32 {
	if n == nil {
		return -1
	}
	tracked := s.tracked(n.Type())
	switch n.Op() {
	case ir.OLITERAL:
		if tracked && n.Type().IsString() {
			t := s.temp()
			s.op(flowsum.OpString, int64(t), s.sym(staticdata.StringSym(n.Pos(), ir.StringVal(n))))
			return t
		}
		return -1
	case ir.ONIL, ir.OGETG, ir.OGETCALLERSP, ir.OTYPE, ir.ODYNAMICTYPE:
		return -1
	case ir.OLINKSYMOFFSET:
		n := n.(*ir.LinksymOffsetExpr)
		if strings.Contains(n.Linksym.Name, "..dict.") {
			t := s.temp()
			s.op(flowsum.OpDict, int64(t), s.sym(n.Linksym))
			return t
		}
		return -1
	case ir.ONAME:
		n := n.(*ir.Name)
		switch n.Class {
		case ir.PFUNC:
			if !tracked {
				return -1
			}
			t := s.temp()
			s.op(flowsum.OpFunc, int64(t), s.sym(n.Linksym()))
			return t
		case ir.PEXTERN:
			if !tracked {
				return -1
			}
			return s.globalNode(n)
		}
		if !tracked && !isDictVar(n) {
			return -1
		}
		return s.node(n)
	case ir.OMETHEXPR:
		n := n.(*ir.SelectorExpr)
		if !tracked {
			return -1
		}
		t := s.temp()
		if n.X.Type().IsInterface() {
			s.op(flowsum.OpUnknown, int64(t))
			return t
		}
		s.op(flowsum.OpFunc, int64(t), s.sym(ir.MethodExprName(n).Linksym()))
		return t
	case ir.OPLUS, ir.ONEG, ir.OBITNOT, ir.ONOT:
		s.discard(n.(*ir.UnaryExpr).X)
		return -1
	case ir.OADD, ir.OSUB, ir.OOR, ir.OXOR, ir.OMUL, ir.ODIV, ir.OMOD, ir.OLSH, ir.ORSH, ir.OAND, ir.OANDNOT, ir.OEQ, ir.ONE, ir.OLT, ir.OLE, ir.OGT, ir.OGE:
		n := n.(*ir.BinaryExpr)
		s.discard(n.X)
		s.discard(n.Y)
		if tracked {
			return s.unknown(n.Type())
		}
		return -1
	case ir.OANDAND, ir.OOROR:
		n := n.(*ir.LogicalExpr)
		s.discard(n.X)
		s.discard(n.Y)
		return -1
	case ir.OADDR:
		return s.addr(n.(*ir.AddrExpr).X)
	case ir.ODEREF:
		n := n.(*ir.StarExpr)
		p := s.expr(n.X)
		if !tracked {
			return -1
		}
		if p < 0 {
			return s.unknown(n.Type())
		}
		return p
	case ir.ODOT, ir.ODOTPTR:
		n := n.(*ir.SelectorExpr)
		if wrapSel(n) {
			// The handle a wrapper is tracked as is the wrapper, or what
			// a pointer to it stands for.
			if x := s.expr(n.X); x >= 0 {
				return x
			}
		} else {
			s.discard(n.X)
		}
		if !tracked {
			return -1
		}
		key, i, ok := s.field(n)
		if !ok {
			return s.unknown(n.Type())
		}
		return s.fieldNode(key, i, n.Type())
	case ir.ODOTTYPE, ir.ODOTTYPE2:
		n := n.(*ir.TypeAssertExpr)
		x := s.expr(n.X)
		if !tracked {
			return -1
		}
		return s.assert(x, n.Type())
	case ir.ODYNAMICDOTTYPE, ir.ODYNAMICDOTTYPE2:
		n := n.(*ir.DynamicTypeAssertExpr)
		x := s.expr(n.X)
		typ := n.RType
		if typ == nil {
			// From a non-empty interface to a concrete type there is
			// only the itab, whose type is the asserted one.
			typ = n.ITab
		}
		rt := s.dictType(typ)
		for _, e := range []ir.Node{n.RType, n.ITab} {
			if e != nil && (e != typ || rt < 0) {
				s.discard(e)
			}
		}
		if !tracked {
			return -1
		}
		if x < 0 {
			return x
		}
		if rt < 0 {
			return s.unbox(x)
		}
		d := s.temp()
		s.op(flowsum.OpAssertDyn, int64(d), int64(x), int64(rt))
		return d
	case ir.OINDEX:
		n := n.(*ir.IndexExpr)
		if d := dictOf(n.X); d != nil {
			s.discard(n.Index)
			if !ir.IsConst(n.Index, 0) && n.Index.Op() != ir.OLITERAL {
				return s.unknown(n.Type())
			}
			t := s.temp()
			s.op(flowsum.OpDictSlot, int64(t), int64(s.node(d)), ir.Int64Val(n.Index))
			return t
		}
		xt := n.X.Type()
		x := s.expr(n.X)
		s.discard(n.Index)
		if !tracked {
			return -1
		}
		switch {
		case xt.IsArray():
			if x < 0 {
				return s.unknown(n.Type())
			}
			return x
		case xt.IsPtr() && xt.Elem().IsArray():
			if x < 0 {
				return s.unknown(n.Type())
			}
			return x
		case xt.IsSlice():
			return s.loadElem(x, flowsum.PartElem, n.Type())
		}
		return s.unknown(n.Type())
	case ir.OINDEXMAP:
		n := n.(*ir.IndexExpr)
		m := s.expr(n.X)
		s.discard(n.Index)
		if tracked && keyedMap(n.X.Type()) {
			return s.keyLoad(m, n.Index, n.Type())
		}
		if !tracked {
			return -1
		}
		return s.loadElem(m, flowsum.PartVal, n.Type())
	case ir.OSLICE, ir.OSLICEARR, ir.OSLICE3, ir.OSLICE3ARR, ir.OSLICESTR:
		n := n.(*ir.SliceExpr)
		x := s.expr(n.X)
		s.discard(n.Low)
		s.discard(n.High)
		s.discard(n.Max)
		if !tracked {
			return -1
		}
		if n.Op() == ir.OSLICESTR {
			t := s.temp()
			s.op(flowsum.OpSubstr, int64(t), opt(x), substrBound(n.X, n.Low, 1), substrBound(n.X, n.High, 2))
			return t
		}
		xt := n.X.Type()
		if xt.IsPtr() && xt.Elem().IsArray() || xt.IsArray() {
			t := s.temp()
			if x < 0 {
				x = s.unknown(xt)
			}
			s.op(flowsum.OpArraySlice, int64(t), int64(x))
			return t
		}
		return x
	case ir.OCONV, ir.OCONVNOP:
		n := n.(*ir.ConvExpr)
		if isDictType(n.Type()) {
			if d, i, ok := s.dictIndex(n); ok {
				t := s.temp()
				s.op(flowsum.OpDictSlot, int64(t), int64(s.node(d)), i)
				return t
			}
		}
		x := s.expr(n.X)
		from, to := n.X.Type(), n.Type()
		if to.IsUnsafePtr() || from.IsUnsafePtr() {
			p, pt := x, from
			var t int32 = -1
			if from.IsUnsafePtr() {
				pt = to
				if tracked {
					t = s.temp()
					p = t
				}
			}
			if pt.IsPtr() {
				key := int64(-1)
				if e := pt.Elem(); e.IsStruct() || e.IsArray() {
					if k, ok := s.fieldKey(e); ok {
						key = k
					}
				}
				s.op(flowsum.OpUnsafe, opt(p), key+1)
			}
			if t >= 0 {
				return t
			}
			if tracked {
				return s.unknown(n.Type())
			}
			return -1
		}
		if from.IsStruct() && to.IsStruct() && !types.Identical(from, to) {
			fk, ok1 := s.fieldKey(from)
			tk, ok2 := s.fieldKey(to)
			if ok1 && ok2 {
				s.op(flowsum.OpStructConv, fk, tk)
			}
		}
		switch {
		case !tracked:
			return -1
		case x >= 0, from.IsUntyped(), from.Kind() == types.TNIL, s.tracked(from):
			return x
		case to.HasShape() && !from.HasShape():
			// A value of an untracked type has no labels, as when a
			// call passes it for a parameter of a shape type.
			return -1
		}
		return s.unknown(n.Type())
	case ir.OCONVIFACE:
		n := n.(*ir.ConvExpr)
		x := s.expr(n.X)
		t := s.temp()
		switch xt := n.X.Type(); {
		case x < 0:
		case xt.IsString():
			s.op(flowsum.OpStrConv, int64(t), int64(x))
		case !xt.IsInterface() && s.byref(xt):
		default:
			s.op(flowsum.OpCopy, int64(t), int64(x))
		}
		if !n.X.Type().IsInterface() {
			if x >= 0 && s.byref(n.X.Type()) {
				s.op(flowsum.OpBox, int64(t), int64(x))
			}
			s.typeWord(t, n)
		}
		if n.X.Type().Kind() == types.TFUNC {
			if s.funcBox == nil {
				s.funcBox = map[int32]bool{}
			}
			s.funcBox[t] = true
		}
		return t
	case ir.OMAKEFACE, ir.OITAB, ir.OIDATA, ir.OSPTR:
		s.discardChildren(n)
		if tracked {
			return s.unknown(n.Type())
		}
		return -1
	case ir.OSLICE2ARR:
		n := n.(*ir.ConvExpr)
		x := s.expr(n.X)
		if !tracked {
			return -1
		}
		return s.loadElem(x, flowsum.PartElem, n.Type().Elem())
	case ir.OSLICE2ARRPTR:
		n := n.(*ir.ConvExpr)
		x := s.expr(n.X)
		if !tracked {
			return -1
		}
		t := s.temp()
		if x < 0 {
			s.op(flowsum.OpUnknown, int64(t))
			return t
		}
		s.op(flowsum.OpAliasElem, int64(t), int64(x), flowsum.PartElem, s.typeName(n.X.Type().Elem()))
		return t
	case ir.ORECV:
		n := n.(*ir.UnaryExpr)
		ch := s.expr(n.X)
		if !tracked {
			return -1
		}
		return s.loadElem(ch, flowsum.PartElem, n.Type())
	case ir.OCALLFUNC, ir.OCALLMETH, ir.OCALLINTER, ir.OINLCALL:
		res := s.callSkipInit(n)
		if len(res) > 0 {
			return res[0]
		}
		return -1
	case ir.OLEN, ir.OCAP, ir.OREAL, ir.OIMAG, ir.OCLOSE:
		s.discard(n.(*ir.UnaryExpr).X)
		return -1
	case ir.OCOMPLEX:
		n := n.(*ir.BinaryExpr)
		s.discard(n.X)
		s.discard(n.Y)
		return -1
	case ir.OMIN, ir.OMAX:
		n := n.(*ir.CallExpr)
		var t int32 = -1
		if tracked {
			t = s.temp()
		}
		for _, a := range n.Args {
			x := s.expr(a)
			if t >= 0 && x >= 0 {
				s.op(flowsum.OpCopy, int64(t), int64(x))
			}
		}
		return t
	case ir.OAPPEND:
		return s.appendExpr(n.(*ir.CallExpr))
	case ir.OCOPY:
		n := n.(*ir.BinaryExpr)
		d := s.expr(n.X)
		x := s.expr(n.Y)
		if s.tracked(n.X.Type()) && n.Y.Type().IsSlice() {
			switch {
			case d >= 0 && x >= 0:
				s.op(flowsum.OpCopyElems, int64(d), int64(x))
			case d >= 0:
				t := s.unknown(n.X.Type().Elem())
				s.op(flowsum.OpStoreElem, int64(d), flowsum.PartElem, int64(t), s.typeName(n.X.Type().Elem()))
			}
		}
		return -1
	case ir.ORECOVER:
		if !tracked {
			return -1
		}
		t := s.temp()
		s.op(flowsum.OpRecover, int64(t))
		return t
	case ir.OPANIC:
		x := s.expr(n.(*ir.UnaryExpr).X)
		if x >= 0 {
			s.op(flowsum.OpPanic, int64(x))
		}
		return -1
	case ir.OCLEAR, ir.ODELETE, ir.OPRINT, ir.OPRINTLN:
		s.discardChildren(n)
		return -1
	case ir.OUNSAFEADD, ir.OUNSAFESLICE, ir.OUNSAFESTRING, ir.OUNSAFESTRINGDATA, ir.OUNSAFESLICEDATA:
		s.discardChildren(n)
		if !tracked {
			return -1
		}
		t := s.temp()
		s.op(flowsum.OpUnsafe, opt(t), 0)
		return t
	case ir.ONEW:
		if !tracked {
			return -1
		}
		if isTemplate(n.Type()) && !inTemplatePkg() {
			return s.unknown(n.Type())
		}
		return s.temp()
	case ir.OMAKESLICE, ir.OMAKEMAP, ir.OMAKECHAN:
		n := n.(*ir.MakeExpr)
		s.discard(n.Len)
		s.discard(n.Cap)
		if !s.container(n.Type()) {
			return -1
		}
		t := s.temp()
		s.op(flowsum.OpObj, int64(t), s.sym(objSym(n.Type())))
		return t
	case ir.OMETHVALUE:
		n := n.(*ir.SelectorExpr)
		x := s.expr(n.X)
		t := s.temp()
		if n.X.Type().IsInterface() {
			if x < 0 {
				x = s.unknown(n.X.Type())
			}
			s.op(flowsum.OpIfaceMethodValue, int64(t), int64(x), s.str(methodName(n.Sel)))
			return t
		}
		if x < 0 {
			x = s.temp()
			s.conv(x, -1, n.X.Type(), types.Types[types.TINTER])
		}
		s.op(flowsum.OpMethodValue, int64(t), int64(x), s.sym(ir.MethodExprName(n).Linksym()))
		return t
	case ir.OPTRLIT:
		n := n.(*ir.AddrExpr)
		x := s.expr(n.X)
		if !tracked {
			return -1
		}
		if isTemplate(n.Type()) && !inTemplatePkg() {
			return s.unknown(n.Type())
		}
		if x < 0 {
			return s.temp()
		}
		return x
	case ir.OARRAYLIT:
		n := n.(*ir.CompLitExpr)
		var t int32 = -1
		if tracked {
			t = s.temp()
		}
		for _, elt := range n.List {
			if elt.Op() == ir.OKEY {
				k := elt.(*ir.KeyExpr)
				s.discard(k.Key)
				elt = k.Value
			}
			x := s.expr(elt)
			if t >= 0 {
				s.conv(t, x, elt.Type(), n.Type().Elem())
			}
		}
		return t
	case ir.OSLICELIT:
		n := n.(*ir.CompLitExpr)
		var t int32 = -1
		if tracked {
			t = s.temp()
			s.op(flowsum.OpObj, int64(t), s.sym(objSym(n.Type())))
		}
		for _, elt := range n.List {
			if elt.Op() == ir.OKEY {
				k := elt.(*ir.KeyExpr)
				s.discard(k.Key)
				elt = k.Value
			}
			x := s.expr(elt)
			if t >= 0 {
				s.storeElem(t, flowsum.PartElem, x, elt.Type(), n.Type().Elem())
			}
		}
		return t
	case ir.OSTRUCTLIT:
		n := n.(*ir.CompLitExpr)
		key, ok := s.fieldKey(n.Type())
		w := wrapField(n.Type())
		var t int32 = -1
		for _, elt := range n.List {
			sk := elt.(*ir.StructKeyExpr)
			x := s.expr(sk.Value)
			f := sk.Field
			if !s.tracked(f.Type) {
				continue
			}
			if w >= 0 && f == n.Type().Field(w) && x >= 0 {
				t = s.temp()
				s.conv(t, x, sk.Value.Type(), f.Type)
			}
			if !ok {
				s.escape(x)
				continue
			}
			for i, g := range n.Type().Fields() {
				if g == f {
					s.storeField(key, int64(i), x, sk.Value.Type(), f.Type)
					break
				}
			}
		}
		return t
	case ir.OMAPLIT:
		n := n.(*ir.CompLitExpr)
		var t int32 = -1
		if tracked {
			t = s.temp()
			s.op(flowsum.OpObj, int64(t), s.sym(objSym(n.Type())))
		}
		for _, elt := range n.List {
			kv := elt.(*ir.KeyExpr)
			k := s.expr(kv.Key)
			v := s.expr(kv.Value)
			if t < 0 {
				continue
			}
			s.storeElem(t, flowsum.PartKey, k, kv.Key.Type(), n.Type().Key())
			if keyedMap(n.Type()) {
				s.keyStore(t, kv.Key, v, kv.Value.Type(), n.Type().Elem())
			} else {
				s.storeElem(t, flowsum.PartVal, v, kv.Value.Type(), n.Type().Elem())
			}
		}
		return t
	case ir.OCLOSURE:
		return s.closure(n.(*ir.ClosureExpr))
	case ir.ORUNES2STR, ir.OBYTES2STR, ir.OBYTES2STRTMP, ir.ORUNESTR:
		s.discard(n.(*ir.ConvExpr).X)
		if tracked {
			return s.unknown(n.Type())
		}
		return -1
	case ir.OSTR2BYTES, ir.OSTR2BYTESTMP, ir.OSTR2RUNES:
		s.discard(n.(*ir.ConvExpr).X)
		return -1
	case ir.OADDSTR:
		n := n.(*ir.AddStringExpr)
		parts := make([]int64, 0, len(n.List))
		var lits uint64
		for i, x := range n.List {
			if exactStr(x) && i < 64 {
				lits |= 1 << i
			}
			parts = append(parts, opt(s.expr(x)))
		}
		if !tracked {
			return -1
		}
		t := s.temp()
		s.op(flowsum.OpConcat, append([]int64{int64(t), int64(lits), int64(len(parts))}, parts...)...)
		return t
	case ir.OMOVE2HEAP:
		return s.expr(n.(*ir.MoveToHeapExpr).Slice)
	}
	base.FatalfAt(n.Pos(), "flow: unexpected expr %v", n.Op())
	return -1
}

// discardChildren evaluates the operands of n for their effects.
func (s *fsum) discardChildren(n ir.Node) {
	ir.DoChildren(n, func(x ir.Node) bool {
		s.discard(x)
		return false
	})
}

// typeWord labels t with the dynamic type the conversion n gives its
// operand: n's static operand type, or the dictionary slot its type word
// comes from in shaped code.
func (s *fsum) typeWord(t int32, n *ir.ConvExpr) {
	xt := n.X.Type()
	if !xt.HasShape() {
		s.op(flowsum.OpType, int64(t), s.sym(typeSym(xt)))
		return
	}
	if d, i, ok := s.dictIndex(n.TypeWord); ok {
		s.op(flowsum.OpDictSlot, int64(t), int64(s.node(d)), i)
		return
	}
	s.op(flowsum.OpUnknown, int64(t))
}

// dictIndex returns the dictionary and the index of its word that n loads,
// if it loads one.
func (s *fsum) dictIndex(n ir.Node) (*ir.Name, int64, bool) {
	for n != nil && n.Op() == ir.OCONVNOP {
		n = n.(*ir.ConvExpr).X
	}
	if n != nil && n.Op() == ir.OINDEX {
		n := n.(*ir.IndexExpr)
		if d := dictOf(n.X); d != nil && n.Index.Op() == ir.OLITERAL {
			return d, ir.Int64Val(n.Index), true
		}
	}
	return nil, 0, false
}

// addr returns the node standing for &x, or -1.
func (s *fsum) addr(x ir.Node) int32 {
	tracked := s.tracked(x.Type())
	switch x.Op() {
	case ir.ONAME:
		x := x.(*ir.Name)
		if x.Class == ir.PEXTERN {
			if strings.HasPrefix(x.Sym().Name, objabi.GlobalDictPrefix+".") {
				t := s.temp()
				s.op(flowsum.OpDict, int64(t), s.sym(x.Linksym()))
				return t
			}
			if !tracked {
				return -1
			}
			t := s.temp()
			g := s.sym(x.Linksym())
			s.op(flowsum.OpLoadGlobal, int64(t), g)
			s.op(flowsum.OpStoreGlobal, g, int64(t))
			return t
		}
		if !tracked {
			return -1
		}
		return s.node(x)
	case ir.ODOT, ir.ODOTPTR:
		x := x.(*ir.SelectorExpr)
		key, i, ok := s.field(x)
		if wrapSel(x) {
			// The address of the handle a wrapper is tracked as is the
			// wrapper's, and what is written through it the field's key
			// holds too.
			var p int32
			if x.Op() == ir.ODOT {
				p = s.addr(x.X)
			} else {
				p = s.expr(x.X)
			}
			if p >= 0 {
				if ok {
					s.storeField(key, i, p, x.Type(), x.Type())
				}
				return p
			}
		} else {
			s.discard(x.X)
		}
		if !tracked {
			return -1
		}
		t := s.temp()
		if !ok {
			s.op(flowsum.OpUnsafe, opt(t), 0)
			return t
		}
		s.op(flowsum.OpAliasField, int64(t), key, i)
		return t
	case ir.OINDEX:
		x := x.(*ir.IndexExpr)
		s.discard(x.Index)
		if x.X.Type().IsArray() {
			return s.addr(x.X)
		}
		c := s.expr(x.X)
		if !tracked {
			return -1
		}
		t := s.temp()
		if c < 0 {
			s.op(flowsum.OpUnsafe, opt(t), 0)
			return t
		}
		s.op(flowsum.OpAliasElem, int64(t), int64(c), flowsum.PartElem, s.typeName(x.Type()))
		return t
	case ir.ODEREF:
		return s.expr(x.(*ir.StarExpr).X)
	case ir.OCONVNOP:
		return s.addr(x.(*ir.ConvExpr).X)
	}
	v := s.expr(x)
	if !tracked {
		return -1
	}
	return v
}

func (s *fsum) closure(n *ir.ClosureExpr) int32 {
	fn := n.Func
	t := s.temp()
	s.op(flowsum.OpFunc, int64(t), s.sym(fn.Linksym()))
	for i, cv := range fn.ClosureVars {
		dict := isDictVar(cv)
		if !s.tracked(cv.Type()) && !dict {
			continue
		}
		outer := cv.Outer
		var src int32 = -1
		if outer != nil {
			src = s.expr(outer)
		}
		if src < 0 && dict {
			src = s.unknown(nil)
		}
		if src < 0 {
			continue
		}
		byref := int64(1)
		if cv.Byval() && !s.byref(cv.Type()) {
			byref = 0
		}
		s.op(flowsum.OpCapture, s.sym(fn.Linksym()), int64(i), int64(src), byref)
	}
	return t
}

func (s *fsum) appendExpr(n *ir.CallExpr) int32 {
	args := n.Args
	sl := s.expr(args[0])
	tracked := s.tracked(n.Type())
	var t int32 = -1
	if tracked {
		t = s.temp()
		if sl < 0 {
			// A nil slice: what is appended is all the result holds.
			sl = s.temp()
		}
	}
	if n.IsDDD {
		x := s.expr(args[1])
		if t >= 0 {
			if x < 0 {
				// A string's bytes or a nil slice: nothing tracked.
				s.op(flowsum.OpAppend, int64(t), s.sym(typeSym(n.Type().Underlying())), int64(sl), 0)
				return t
			}
			s.op(flowsum.OpAppendSlice, int64(t), s.sym(typeSym(n.Type().Underlying())), int64(sl), int64(x))
		}
		return t
	}
	vals := make([]int64, 0, len(args)-1)
	for _, a := range args[1:] {
		x := s.expr(a)
		if t >= 0 {
			v := s.temp()
			s.convStore(v, x, a.Type(), n.Type().Elem())
			vals = append(vals, opt(v))
		}
	}
	if t >= 0 {
		s.op(flowsum.OpAppend, append([]int64{int64(t), s.sym(typeSym(n.Type().Underlying())), int64(sl), int64(len(vals))}, vals...)...)
	}
	return t
}

// Calls.

func methodName(sym *types.Sym) string {
	if types.IsExported(sym.Name) || sym.Pkg == nil {
		return sym.Name
	}
	return sym.Pkg.Prefix + "." + sym.Name
}

// inlinedReflect reports whether n is the inlined body of a function of
// reflect or internal/reflectlite.
func inlinedReflect(n *ir.InlinedCallExpr) bool {
	for _, st := range n.Init() {
		if m, ok := st.(*ir.InlineMarkStmt); ok {
			p := base.Ctxt.InlTree.InlinedFuncPkg(int(m.Index))
			return p == "reflect" || p == "internal/reflectlite"
		}
	}
	return false
}

// inlinedReflCall summarizes n, the inlined body of a function of reflect
// or reflectlite, as the call it replaced: the linker models the reflect
// API, and the body is reflection's own code.
func (s *fsum) inlinedReflCall(n *ir.InlinedCallExpr) ([]int32, bool) {
	var params []ir.Node
	var fn *obj.LSym
	for _, st := range n.Init() {
		switch st := st.(type) {
		case *ir.AssignListStmt:
			if st.Op() == ir.OAS2 && st.Def {
				params = st.Lhs
			}
		case *ir.InlineMarkStmt:
			fn = base.Ctxt.InlTree.InlinedFunction(int(st.Index))
		}
	}
	if fn == nil {
		return nil, false
	}
	ops := []int64{s.sym(fn), int64(len(params))}
	for _, p := range params {
		x := int32(-1)
		if p, ok := p.(*ir.Name); ok && !ir.IsBlank(p) && s.tracked(p.Type()) {
			x = s.node(p)
		}
		ops = append(ops, opt(x))
	}
	res := make([]int32, len(n.ReturnVars))
	ops = append(ops, int64(len(res)))
	for i, r := range n.ReturnVars {
		res[i] = -1
		if r, ok := r.(*ir.Name); ok && s.tracked(r.Type()) {
			res[i] = s.node(r)
		}
		ops = append(ops, opt(res[i]))
	}
	s.op(flowsum.OpCall, ops...)
	for i, r := range n.ReturnVars {
		if res[i] >= 0 && r.Type().Kind() == types.TFUNC && !reflAssert(fn.Name) {
			s.op(flowsum.OpUnknown, int64(res[i]))
		}
	}
	return res, true
}

// structPtrs reports whether t is a pointer to a struct, or a slice or an
// array of them.
func structPtrs(t *types.Type) bool {
	for t.IsSlice() || t.IsArray() {
		t = t.Elem()
	}
	return t.IsPtr() && t.Elem().IsStruct()
}

// reflAssert reports whether the reflect function name is TypeAssert,
// whose func result is one that reflection holds, not one it makes.
func reflAssert(name string) bool {
	return strings.Contains(name, ".TypeAssert[")
}

// setsOwnZero reports whether callee called with args is reflect's
// v.Set(x) where x is Zero(v.Type()), New(v.Type()).Elem() or
// New(v.Type().Elem()), or v is a clone of x (see cloneOf). The third is
// assignable only where v is a pointer, and a pointer carries nothing or
// stands for what it points to: none of them writes anything a label says.
func setsOwnZero(callee *ir.Name, args []ir.Node) bool {
	if isReflPkg(base.Ctxt.Pkgpath) || len(args) != 2 || callee.Linksym().Name != "reflect.Value.Set" {
		return false
	}
	v := args[0]
	if x := cloneOf(ir.StaticValue(v)); x != nil && sameRead(x, args[1]) {
		return true
	}
	name, a := reflCallOf(args[1])
	if len(a) != 1 {
		return false
	}
	switch name {
	case "Zero":
		return typeOf(a[0], v)
	case "Value.Elem":
		name, a = reflCallOf(a[0])
		return name == "New" && len(a) == 1 && typeOf(a[0], v)
	case "New":
		name, a = reflCallOf(a[0])
		return name == "Type.Elem" && len(a) == 1 && typeOf(a[0], v)
	}
	return false
}

// cloneOf returns x if n is reflect.New(x.Type()).Elem() and x a read of a
// variable or of a field of one, or nil. Of x's type and holding nothing,
// the new value is summarized as x, which stands for all values its
// variable has: what is written to the new value is then in what they
// refer to, and setting it to x writes nothing they do not hold.
func cloneOf(n ir.Node) ir.Node {
	name, a := reflCallOf(n)
	if name != "Value.Elem" || len(a) != 1 {
		return nil
	}
	if name, a = reflCallOf(a[0]); name != "New" || len(a) != 1 {
		return nil
	}
	if name, a = reflCallOf(a[0]); name != "Value.Type" || len(a) != 1 || !pureRead(a[0]) {
		return nil
	}
	return a[0]
}

// pureRead reports whether n reads a variable or a field of one.
func pureRead(n ir.Node) bool {
	switch n = skipConvNop(n); n.Op() {
	case ir.ONAME:
		return true
	case ir.ODOT, ir.ODOTPTR:
		return pureRead(n.(*ir.SelectorExpr).X)
	}
	return false
}

// typeOf reports whether t is v.Type().
func typeOf(t, v ir.Node) bool {
	name, a := reflCallOf(t)
	return name == "Value.Type" && len(a) == 1 && sameRead(a[0], v)
}

// sameRead reports whether a and b read the same variable or the same
// field of it, which nothing between them in one expression writes.
func sameRead(a, b ir.Node) bool {
	a, b = skipConvNop(a), skipConvNop(b)
	if a.Op() != b.Op() {
		return false
	}
	switch a.Op() {
	case ir.ONAME:
		return a == b
	case ir.ODOT, ir.ODOTPTR:
		a, b := a.(*ir.SelectorExpr), b.(*ir.SelectorExpr)
		return a.Sel == b.Sel && a.Offset() == b.Offset() && sameRead(a.X, b.X)
	}
	return false
}

func skipConvNop(n ir.Node) ir.Node {
	for n.Op() == ir.OCONVNOP {
		n = n.(*ir.ConvExpr).X
	}
	return n
}

// reflCallOf returns, if n is a call of a function of reflect, inlined
// or not, or of a method of reflect.Type, its name without the package and
// its args. An arg that is a temp the call's init gives is what it gives:
// the init is evaluated with the call.
func reflCallOf(n ir.Node) (string, []ir.Node) {
	n = skipConvNop(n)
	var name string
	var args []ir.Node
	switch n.Op() {
	case ir.OCALLFUNC:
		n := n.(*ir.CallExpr)
		fn := ir.StaticCalleeName(ir.StaticValue(n.Fun))
		if fn == nil || fn.Sym().Pkg == nil || fn.Sym().Pkg.Path != "reflect" {
			return "", nil
		}
		name, args = fn.Linksym().Name, n.Args
	case ir.OCALLINTER:
		n := n.(*ir.CallExpr)
		sel := n.Fun.(*ir.SelectorExpr)
		if t := sel.X.Type().Sym(); t != nil && t.Pkg != nil && t.Pkg.Path == "reflect" && t.Name == "Type" {
			return "Type." + sel.Sel.Name, []ir.Node{sel.X}
		}
		return "", nil
	case ir.OINLCALL:
		var fn *obj.LSym
		for _, st := range n.Init() {
			switch st := st.(type) {
			case *ir.AssignListStmt:
				if st.Op() == ir.OAS2 && st.Def && args == nil {
					args = st.Rhs
				}
			case *ir.InlineMarkStmt:
				if fn == nil {
					fn = base.Ctxt.InlTree.InlinedFunction(int(st.Index))
				}
			}
		}
		if fn == nil {
			return "", nil
		}
		name = fn.Name
	default:
		return "", nil
	}
	name, ok := strings.CutPrefix(name, "reflect.")
	if !ok {
		return "", nil
	}
	tmps := map[*ir.Name]ir.Node{}
	for _, st := range n.Init() {
		if st, ok := st.(*ir.AssignStmt); ok && st.Op() == ir.OAS && st.Y != nil {
			if x, ok := st.X.(*ir.Name); ok && x.AutoTemp() {
				tmps[x] = st.Y
			}
		}
	}
	args = slices.Clone(args)
	if m, ok := strings.CutPrefix(name, "(*rtype)."); ok && len(args) > 0 {
		// A devirtualized method of Type: its receiver is asserted.
		if x := skipConvNop(args[0]); x.Op() == ir.ODOTTYPE {
			name, args[0] = "Type."+m, x.(*ir.TypeAssertExpr).X
		}
	}
	for i, a := range args {
		if x, ok := skipConvNop(a).(*ir.Name); ok && tmps[x] != nil {
			args[i] = tmps[x]
		}
	}
	return name, args
}

// reflFuncResults gives the func results of a call of reflect any func:
// the iterators reflect makes call what they are given with values the
// summaries do not see.
func (s *fsum) reflFuncResults(res []int32, sig *types.Type) {
	if isReflPkg(base.Ctxt.Pkgpath) {
		return
	}
	for i, r := range sig.Results() {
		if res[i] >= 0 && r.Type.Kind() == types.TFUNC {
			s.op(flowsum.OpUnknown, int64(res[i]))
		}
	}
}

// callSkipInit evaluates the call n and returns the nodes of its results
// (-1 for results that carry no label).
func (s *fsum) callSkipInit(n ir.Node) []int32 {
	if !isReflPkg(base.Ctxt.Pkgpath) {
		if x := cloneOf(n); x != nil {
			return []int32{s.expr(x)}
		}
	}
	switch n.Op() {
	case ir.OINLCALL:
		n := n.(*ir.InlinedCallExpr)
		refl := inlinedReflect(n)
		if refl && s.inRefl == 0 && !isReflPkg(base.Ctxt.Pkgpath) {
			if res, ok := s.inlinedReflCall(n); ok {
				return res
			}
		}
		if refl {
			s.inRefl++
		}
		s.stmts(n.Body)
		res := make([]int32, len(n.ReturnVars))
		for i, r := range n.ReturnVars {
			res[i] = s.expr(r)
			if res[i] < 0 && len(res) == 1 && structPtrs(r.Type()) && !s.tracked(r.Type()) && s.tracked(n.Type()) {
				// In shaped code, struct pointers, which carry nothing,
				// as a shape's values.
				res[i] = s.temp()
			}
		}
		if refl {
			s.inRefl--
		}
		return res
	case ir.OCALLFUNC, ir.OCALLINTER:
	default:
		return []int32{s.exprSkipInit(n)}
	}
	call := n.(*ir.CallExpr)
	sig := call.Fun.Type()
	var recv int32 = -1
	var method string
	var callee *ir.Name
	var fnode int32 = -1
	if call.Op() == ir.OCALLINTER {
		sel := call.Fun.(*ir.SelectorExpr)
		recv = s.expr(sel.X)
		if recv < 0 {
			recv = s.unknown(sel.X.Type())
		}
		method = methodName(sel.Sel)
	} else {
		v := ir.StaticValue(call.Fun)
		callee = ir.StaticCalleeName(v)
		switch {
		case callee != nil && v.Op() == ir.OCLOSURE:
			s.closure(v.(*ir.ClosureExpr))
			s.discardIfNot(call.Fun, v)
		case callee != nil:
			s.discardIfNot(call.Fun, v)
		default:
			fnode = s.expr(call.Fun)
			if fnode < 0 {
				fnode = s.unknown(call.Fun.Type())
			}
		}
	}
	args := make([]int64, 0, len(call.Args))
	live := recv >= 0 || fnode >= 0
	var params []*types.Field
	if callee != nil {
		params = callee.Type().RecvParams()
	} else {
		params = sig.Params()
	}
	for i, a := range call.Args {
		x := s.expr(a)
		dict := i < len(params) && params[i].Sym != nil && params[i].Sym.Name == ".dict"
		switch {
		case dict && x < 0:
			if d, i, ok := s.dictIndex(a); ok {
				x = s.temp()
				s.op(flowsum.OpDictSlot, int64(x), int64(s.node(d)), i)
			} else {
				x = s.unknown(nil)
			}
		case x >= 0 && i < len(params) && !s.tracked(params[i].Type) && !dict:
			if a.Op() != ir.OLINKSYMOFFSET && a.Op() != ir.OINDEX {
				x = -1
			}
		}
		if x >= 0 {
			live = true
		}
		args = append(args, opt(x))
	}
	if callee != nil && setsOwnZero(callee, call.Args) {
		return nil
	}
	results := sig.Results()
	res := make([]int32, len(results))
	resArgs := make([]int64, len(results))
	for i, r := range results {
		res[i] = -1
		if s.tracked(r.Type) {
			res[i] = s.temp()
			live = true
		}
		resArgs[i] = opt(res[i])
	}
	if !live {
		return res
	}
	var ops []int64
	switch {
	case recv >= 0:
		ops = []int64{int64(recv), s.str(method)}
		ops = append(ops, int64(len(args)))
		ops = append(ops, args...)
		ops = append(ops, int64(len(resArgs)))
		ops = append(ops, resArgs...)
		s.op(flowsum.OpCallIface, ops...)
	case callee != nil:
		ops = []int64{s.sym(callee.Linksym()), int64(len(args))}
		ops = append(ops, args...)
		ops = append(ops, int64(len(resArgs)))
		ops = append(ops, resArgs...)
		s.op(flowsum.OpCall, ops...)
		if callee.Sym().Pkg != nil && isReflPkg(callee.Sym().Pkg.Path) && !reflAssert(callee.Linksym().Name) {
			s.reflFuncResults(res, sig)
		}
	default:
		ops = []int64{int64(fnode), int64(len(args))}
		ops = append(ops, args...)
		ops = append(ops, int64(len(resArgs)))
		ops = append(ops, resArgs...)
		s.op(flowsum.OpCallFunc, ops...)
	}
	return res
}

// discardIfNot evaluates n for effects unless it is v itself.
func (s *fsum) discardIfNot(n, v ir.Node) {
	if n != v && n.Op() != ir.ONAME && n.Op() != ir.OMETHEXPR {
		s.discard(n)
	}
}
