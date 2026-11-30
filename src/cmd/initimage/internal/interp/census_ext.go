// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// Models of functions the census cannot interpret (assembly, runtime
// linknames, unsafe) whose effect is pure and known.

import (
	"bytes"
	"crypto/sha256"
	"go/token"
	"go/types"
	"math"
	"path"
	"sort"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// wtail checks and records the cells of s's spare capacity that appending
// n elements overwrites.
func wtail(s []value, n int) {
	if len(s)+n <= cap(s) {
		t := s[len(s) : len(s)+n]
		for k := range t {
			wcell(&t[k])
		}
	}
}

// forbidden reports why fn may not be interpreted, if it may not.
func forbidden(fn *ssa.Function) string {
	// Instances of generic functions are in no package.
	if o := fn.Origin(); o != nil {
		fn = o
	}
	switch {
	case isPkg(fn, "reflect", "internal/reflectlite"):
		return "reflection is not modeled"
	case isPkg(fn, "runtime", "internal/runtime/"):
		return "runtime internals"
	}
	return ""
}

func fieldIndex(t types.Type, name string) int {
	st := t.Underlying().(*types.Struct)
	for k := range st.NumFields() {
		if st.Field(k).Name() == name {
			return k
		}
	}
	panic("no field " + name)
}

func recvStruct(fr *frame) types.Type {
	return fr.fn.Signature.Recv().Type().(*types.Pointer).Elem()
}

func bytesOf(v value) []byte {
	s := v.([]value)
	b := make([]byte, len(s))
	for k := range s {
		b[k] = s[k].(byte)
	}
	return b
}

func init() {
	for _, op := range []string{"Load", "Store", "Swap", "CompareAndSwap", "Add", "And", "Or"} {
		for _, t := range []string{"Int32", "Int64", "Uint32", "Uint64", "Uintptr", "Pointer"} {
			op := op
			externals["sync/atomic."+op+t] = func(fr *frame, args []value) value { return atomicOp(op, args) }
		}
	}
	externals["(*sync.Pool).Get"] = func(fr *frame, args []value) value {
		p := args[0].(*value)
		k := fieldIndex(recvStruct(fr), "New")
		rcell(&(*p).(structure)[k])
		nw := (*p).(structure)[k]
		if f, ok := nw.(*ssa.Function); ok && f == nil {
			return iface{}
		}
		return call(fr.i, fr, token.NoPos, nw, nil)
	}
	externals["(*sync.Pool).Put"] = func(fr *frame, args []value) value { return nil }
	externals["(*sync/atomic.Value).Load"] = func(fr *frame, args []value) value {
		p := args[0].(*value)
		rcell(p)
		return (*p).(structure)[0]
	}
	externals["(*sync/atomic.Value).Store"] = func(fr *frame, args []value) value {
		atomicValueSwap(args[0].(*value), args[1].(iface))
		return nil
	}
	externals["(*sync/atomic.Value).Swap"] = func(fr *frame, args []value) value {
		return atomicValueSwap(args[0].(*value), args[1].(iface))
	}
	externals["(*sync/atomic.Value).CompareAndSwap"] = func(fr *frame, args []value) value {
		p := args[0].(*value)
		rcell(p)
		cur := (*p).(structure)[0].(iface)
		if !cur.eq(nil, args[1]) {
			return false
		}
		atomicValueSwap(p, args[2].(iface))
		return true
	}
	externals["sync.runtime_registerPoolCleanup"] = residual("sync.runtime_registerPoolCleanup")
	// The runtime checks that sync's notifyList is its size, as it is.
	externals["sync.runtime_notifyListCheck"] = func(fr *frame, args []value) value { return nil }
	externals["internal/abi.NoEscape"] = func(fr *frame, args []value) value { return args[0] }
	externals["runtime.KeepAlive"] = func(fr *frame, args []value) value { return nil }
	externals["runtime.GC"] = func(fr *frame, args []value) value { return nil }
	// The image records the runtime.Version initializers read, for the
	// linker to check.
	externals["runtime.Version"] = func(fr *frame, args []value) value {
		if RuntimeVersion == "" {
			abortf("calls runtime.Version, which is not known")
		}
		imageVersion = RuntimeVersion
		return RuntimeVersion
	}
	externals["runtime.Gosched"] = func(fr *frame, args []value) value { return nil }
	externals["(*strings.Builder).String"] = func(fr *frame, args []value) value {
		p := args[0].(*value)
		rcell(p)
		return string(bytesOf((*p).(structure)[fieldIndex(recvStruct(fr), "buf")]))
	}
	externals["internal/bytealg.MakeNoZero"] = func(fr *frame, args []value) value {
		s := make([]value, args[0].(int))
		for k := range s {
			s[k] = byte(0)
		}
		return s
	}
	externals["internal/bytealg.Free"] = func(fr *frame, args []value) value { return nil }
	externals["internal/bytealg.Grow"] = func(fr *frame, args []value) value {
		p := args[0].(*value)
		rcell(p)
		old := (*p).([]value)
		n := args[1].(int)
		c := 2 * cap(old)
		if c < len(old)+n {
			c = len(old) + n
		}
		s := make([]value, len(old), c)
		copy(s, old)
		for k := len(s); k < c; k++ {
			s[:c][k] = byte(0)
		}
		if args[2].(bool) {
			wcell(p)
			*p = []value(nil)
		}
		return s
	}
	externals["internal/bytealg.IndexByte"] = func(fr *frame, args []value) value {
		return bytes.IndexByte(bytesOf(args[0]), args[1].(byte))
	}
	externals["internal/bytealg.IndexByteString"] = func(fr *frame, args []value) value {
		return strings.IndexByte(args[0].(string), args[1].(byte))
	}
	externals["internal/bytealg.Count"] = func(fr *frame, args []value) value {
		return bytes.Count(bytesOf(args[0]), []byte{args[1].(byte)})
	}
	externals["internal/bytealg.CountString"] = func(fr *frame, args []value) value {
		return strings.Count(args[0].(string), string([]byte{args[1].(byte)}))
	}
	externals["internal/bytealg.Compare"] = func(fr *frame, args []value) value {
		return bytes.Compare(bytesOf(args[0]), bytesOf(args[1]))
	}
	externals["internal/bytealg.Index"] = func(fr *frame, args []value) value {
		return bytes.Index(bytesOf(args[0]), bytesOf(args[1]))
	}
	externals["internal/bytealg.IndexString"] = func(fr *frame, args []value) value {
		return strings.Index(args[0].(string), args[1].(string))
	}
	externals["bytes.Index"] = func(fr *frame, args []value) value {
		return bytes.Index(bytesOf(args[0]), bytesOf(args[1]))
	}
	externals["bytes.Count"] = func(fr *frame, args []value) value {
		return bytes.Count(bytesOf(args[0]), bytesOf(args[1]))
	}
	f1 := map[string]func(float64) float64{
		"archExp": math.Exp, "archExp2": math.Exp2, "archFloor": math.Floor,
		"archCeil": math.Ceil, "archTrunc": math.Trunc, "archLog": math.Log,
	}
	for n, f := range f1 {
		f := f
		externals["math."+n] = func(fr *frame, args []value) value { return f(args[0].(float64)) }
	}
	f2 := map[string]func(float64, float64) float64{
		"archMax": math.Max, "archMin": math.Min, "archHypot": math.Hypot,
	}
	for n, f := range f2 {
		f := f
		externals["math."+n] = func(fr *frame, args []value) value {
			return f(args[0].(float64), args[1].(float64))
		}
	}
}

// residual models a call whose only effect is outside the program's
// memory and which can be made at startup with the same arguments.
func residual(name string) externalFn {
	return func(fr *frame, args []value) value {
		cs.resid = append(cs.resid, name)
		return nil
	}
}

func atomicValueSwap(p *value, v iface) value {
	if v.t == nil {
		panic(targetError("sync/atomic: store of nil value into Value"))
	}
	rcell(p)
	st := (*p).(structure)
	old := st[0].(iface)
	if old.t != nil && !types.Identical(old.t, v.t) {
		panic(targetError("sync/atomic: store of inconsistently typed value into Value"))
	}
	wcell(&st[0])
	st[0] = v
	return old
}

func atomicOp(op string, args []value) value {
	p := args[0].(*value)
	if p == nil {
		panic(targetError("invalid memory address or nil pointer dereference"))
	}
	rcell(p)
	old := *p
	switch op {
	case "Load":
		return old
	case "Store":
		wcell(p)
		*p = args[1]
		return nil
	case "Swap":
		wcell(p)
		*p = args[1]
		return old
	case "CompareAndSwap":
		if !equals(nil, old, args[1]) {
			return false
		}
		wcell(p)
		*p = args[2]
		return true
	}
	var nw value
	switch x := old.(type) {
	case int32:
		nw = arith(op, x, args[1].(int32))
	case int64:
		nw = arith(op, x, args[1].(int64))
	case uint32:
		nw = arith(op, x, args[1].(uint32))
	case uint64:
		nw = arith(op, x, args[1].(uint64))
	case uintptr:
		nw = arith(op, x, args[1].(uintptr))
	default:
		panic("atomic " + op + " on a non-integer")
	}
	wcell(p)
	*p = nw
	if op == "Add" {
		return nw
	}
	return old
}

func arith[T int32 | int64 | uint32 | uint64 | uintptr](op string, x, y T) T {
	switch op {
	case "Add":
		return x + y
	case "And":
		return x & y
	}
	return x | y
}

func mustDeref(t types.Type) types.Type {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		return p.Elem()
	}
	panic("not a pointer: " + t.String())
}

// EmbedFile is a file of a //go:embed variable, named relative to its
// package's directory.
type EmbedFile struct {
	Name, Data string
}

// SetEmbed gives g the value the compiler gives a //go:embed variable.
func (c *Census) SetEmbed(g *ssa.Global, files []EmbedFile) {
	t := mustDeref(g.Type())
	cell := c.i.globals[g]
	switch t.Underlying().(type) {
	case *types.Basic:
		if len(files) > 0 {
			*cell = files[0].Data
		}
		return
	case *types.Slice:
		if len(files) > 0 {
			s := make([]value, len(files[0].Data))
			for k := range s {
				s[k] = files[0].Data[k]
			}
			*cell = s
		}
		return
	case *types.Struct:
		// embed.FS{files *[]file}: files and their directories, in
		// the order embed's lookup searches.
		have := map[string]bool{}
		data := map[string]string{}
		var names []string
		for _, f := range files {
			if !have[f.Name] {
				have[f.Name] = true
				names = append(names, f.Name)
				data[f.Name] = f.Data
			}
			for dir := path.Dir(f.Name); dir != "." && !have[dir+"/"]; dir = path.Dir(dir) {
				have[dir+"/"] = true
				names = append(names, dir+"/")
			}
		}
		sort.Slice(names, func(a, b int) bool { return embedLess(names[a], names[b]) })
		list := make([]value, len(names))
		for k, n := range names {
			var h array = make(array, 16)
			for j := range h {
				h[j] = uint8(0)
			}
			if !strings.HasSuffix(n, "/") {
				sum := sha256.Sum256([]byte(data[n]))
				for j := range h {
					h[j] = sum[j]
				}
			}
			list[k] = structure{n, data[n], h}
		}
		var lv value = list
		*cell = structure{&lv}
	}
}

func embedSplit(name string) (dir, elem string) {
	name = strings.TrimSuffix(name, "/")
	i := strings.LastIndexByte(name, '/')
	if i < 0 {
		return ".", name
	}
	return name[:i], name[i+1:]
}

func embedLess(x, y string) bool {
	xd, xe := embedSplit(x)
	yd, ye := embedSplit(y)
	return xd < yd || xd == yd && xe < ye
}

// Show prints the value of g.
func (c *Census) Show(g *ssa.Global) string {
	return toString(load(mustDeref(g.Type()), c.i.globals[g]))
}
