// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package flowsum is the format of the flow summaries the compiler writes
// for each function (cmd/compile/internal/flow) and the linker reads.
//
// A summary is the data of the function's AuxFlow symbol:
//
//	version nparam nresult nclosure nnodes
//	nbyref slot...
//	nstrs (len bytes)...
//	nops op...
//	nsyms, then one zero byte per symbol
//
// The symbols are the relocations of the AuxFlow symbol, one at each of
// the trailing bytes. An op is its code followed by its operands, all
// unsigned varints, laid out by the op's format. The byref slots are the
// params and results whose values stand for what they point to: a call
// aliases them with its arguments and results instead of copying.
package flowsum

import (
	"encoding/binary"
	"errors"
	"fmt"
	"internal/abi"
	"strings"
)

const Version = 8

// Ops; see Formats for their operands.
const (
	OpCopy             = iota + 1 // dst src
	OpAlias                       // a b: both ways
	OpType                        // dst type: a value of that concrete type
	OpFunc                        // dst func: that func value
	OpObj                         // dst type: a new slice, map or chan of that type
	OpLoadField                   // dst key index
	OpStoreField                  // key index src
	OpAliasField                  // dst key index: dst stands for the field
	OpLoadGlobal                  // dst global
	OpStoreGlobal                 // global src
	OpLoadElem                    // dst container part type
	OpStoreElem                   // container part src type
	OpAliasElem                   // dst container part type: dst stands for the part
	OpArraySlice                  // dst array: a slice of the array's storage
	OpCall                        // func args results
	OpCallIface                   // recv method args results
	OpCallFunc                    // fn args results
	OpCapture                     // closure index src byref
	OpMethodValue                 // dst recv method
	OpIfaceMethodValue            // dst recv method
	OpDict                        // dst dict: a dictionary's address
	OpDictSlot                    // dst dict slot: what the dictionaries at dict hold at slot
	OpAppend                      // dst type slice vals: append of type
	OpAppendSlice                 // dst type slice slice2
	OpCopyElems                   // dst src: copy(dst, src)
	OpPanic                       // src
	OpRecover                     // dst
	OpUnknown                     // dst: any value
	OpStrUnknown                  // dst: any string
	OpEscape                      // src: reaches anywhere
	OpString                      // dst sym: a constant string, the data of sym
	OpUnsafe                      // node elemkey refl: a pointer converted to or from unsafe.Pointer, by reflection's own code if refl is 1
	OpStructConv                  // fromkey tokey: a conversion between struct types
	OpBox                         // dst ptr: an interface holding ptr, which stands for what it points to
	OpConcat                      // dst lits parts: the concatenation of strings; bit i of lits is set if part i holds only the strings ops give it, not also the zero string
	OpAssert                      // dst src type: src asserted to type
	OpStrConv                     // dst src: src, a string, as an interface or stored: only its strings
	OpAssertDyn                   // dst src rtype: src asserted to the types at node rtype
	OpUnbox                       // dst src: dst aliases src, an interface, and holds what its boxes point to
	OpSubstr                      // dst src lo hi: a slice of the string src; see SubstrBound
	OpKeyStore                    // map key src type: src stored under the constant key
	OpKeyLoad                     // dst map key type: what is under the constant key
	OpKeyCopy                     // dst src: each key of map src stored with its value in map dst
	NumOps
)

// Container parts, the operand of the element ops. The type operand of
// those ops is the part's type, as its link string, if known: a container
// of another part type does not hold it.
const (
	PartElem = iota
	PartKey
	PartVal
)

// Formats gives each op's operands: n a node, o a node or absent (n+1, 0
// for none), s a symbol, t a string, T a string or absent, i an integer,
// L a count followed by that many o.
var Formats = [NumOps]string{
	OpCopy:             "nn",
	OpAlias:            "nn",
	OpType:             "ns",
	OpFunc:             "ns",
	OpObj:              "ns",
	OpLoadField:        "nti",
	OpStoreField:       "tin",
	OpAliasField:       "nti",
	OpLoadGlobal:       "ns",
	OpStoreGlobal:      "sn",
	OpLoadElem:         "nniT",
	OpStoreElem:        "ninT",
	OpAliasElem:        "nniT",
	OpArraySlice:       "nn",
	OpCall:             "sLL",
	OpCallIface:        "ntLL",
	OpCallFunc:         "nLL",
	OpCapture:          "sini",
	OpMethodValue:      "nns",
	OpIfaceMethodValue: "nnt",
	OpDict:             "ns",
	OpDictSlot:         "nni",
	OpAppend:           "nsnL",
	OpAppendSlice:      "nsnn",
	OpCopyElems:        "nn",
	OpPanic:            "n",
	OpRecover:          "n",
	OpUnknown:          "n",
	OpStrUnknown:       "n",
	OpEscape:           "n",
	OpString:           "ns",
	OpUnsafe:           "oTi",
	OpStructConv:       "tt",
	OpBox:              "nn",
	OpConcat:           "niL",
	OpAssert:           "nns",
	OpStrConv:          "nn",
	OpAssertDyn:        "nnn",
	OpUnbox:            "nn",
	OpSubstr:           "noii",
	OpKeyStore:         "ntnT",
	OpKeyLoad:          "nntT",
	OpKeyCopy:          "nn",
}

var names = [NumOps]string{
	OpCopy: "copy", OpAlias: "alias", OpType: "type", OpFunc: "func", OpObj: "obj",
	OpLoadField: "loadfield", OpStoreField: "storefield", OpAliasField: "aliasfield",
	OpLoadGlobal: "loadglobal", OpStoreGlobal: "storeglobal",
	OpLoadElem: "loadelem", OpStoreElem: "storeelem", OpAliasElem: "aliaselem",
	OpArraySlice: "arrayslice", OpCall: "call", OpCallIface: "calliface", OpCallFunc: "callfunc",
	OpCapture: "capture", OpMethodValue: "methodvalue", OpIfaceMethodValue: "ifacemethodvalue",
	OpDict: "dict", OpDictSlot: "dictslot", OpAppend: "append", OpAppendSlice: "appendslice",
	OpCopyElems: "copyelems", OpPanic: "panic", OpRecover: "recover", OpUnknown: "unknown", OpStrUnknown: "strunknown",
	OpEscape: "escape", OpString: "string", OpUnsafe: "unsafe", OpStructConv: "structconv", OpBox: "box", OpConcat: "concat", OpAssert: "assert",
	OpStrConv: "strconv", OpAssertDyn: "assertdyn", OpUnbox: "unbox", OpSubstr: "substr",
	OpKeyStore: "keystore", OpKeyLoad: "keyload", OpKeyCopy: "keycopy",
}

// An Op is a decoded op. Args holds its operands as encoded, a list as
// its count followed by its items.
type Op struct {
	Code int
	Args []int64
}

// A Summary is a decoded summary.
type Summary struct {
	NParam   int // receiver, params and results
	NResult  int // results, the last of the params
	NClosure int // closure variables, the nodes after the params
	NNodes   int
	Wrapper  bool    // a method wrapper the compiler made
	Byref    []int   // param and result slots that alias
	Results  []uint8 // the class of each result: ResAny and the like
	Strs     []string
	Ops      []Op
	NSyms    int
}

// Lists returns the two lists of a call op: its args and its results, as
// nodes or -1.
func (op Op) Lists() (args, results []int32) {
	i := strings.IndexByte(Formats[op.Code], 'L')
	n := int(op.Args[i])
	for _, a := range op.Args[i+1 : i+1+n] {
		args = append(args, int32(a)-1)
	}
	j := i + 1 + n
	if j < len(op.Args) {
		m := int(op.Args[j])
		for _, a := range op.Args[j+1 : j+1+m] {
			results = append(results, int32(a)-1)
		}
	}
	return args, results
}

// SubstrBound returns the index bound b of OpSubstr gives in a string of
// length n. A bound is 2k+1 for k and 2k+2 for n-k, or 0 if not known.
func SubstrBound(b int64, n int) int {
	if b%2 == 1 {
		return int(b / 2)
	}
	return n - int(b/2-1)
}

var errBad = errors.New("flowsum: malformed summary")

// Summary flags.
const FlagWrapper = 1 << 0

// Result classes: what the labels of a result of its type can be.
const (
	ResAny      = iota // any
	ResString          // strings
	ResNone            // none: it holds no pointers, or is a struct that is not a handle
	ResReflType        // a reflect.Type: a type descriptor of reflection's own
)

// AnonKey returns the field key of an unnamed struct type with n fields,
// field giving the name and kind of each. Shaped code and the code of its
// instances agree on these, though not on the field types.
func AnonKey(n int, field func(i int) (string, abi.Kind)) string {
	var b strings.Builder
	b.WriteString("anon:")
	for i := range n {
		name, k := field(i)
		fmt.Fprintf(&b, "%s %d;", name, k)
	}
	return b.String()
}

// Decode decodes a summary.
func Decode(data []byte) (*Summary, error) {
	d := decoder{data: data}
	if v := d.uint(); v != Version {
		return nil, fmt.Errorf("flowsum: version %d, want %d", v, Version)
	}
	s := &Summary{NParam: int(d.uint()), NResult: int(d.uint()), NClosure: int(d.uint()), NNodes: int(d.uint())}
	if s.NResult > s.NParam || s.NParam+s.NClosure > s.NNodes {
		return nil, errBad
	}
	s.Wrapper = d.uint()&FlagWrapper != 0
	nb := d.uint()
	if nb > uint64(s.NParam) {
		return nil, errBad
	}
	for range nb {
		s.Byref = append(s.Byref, int(d.uint()))
	}
	for range s.NResult {
		s.Results = append(s.Results, uint8(d.uint()))
	}
	ns := d.uint()
	if ns > uint64(len(data)) {
		return nil, errBad
	}
	s.Strs = make([]string, ns)
	for i := range s.Strs {
		n := d.uint()
		if n > uint64(len(d.data)) {
			return nil, errBad
		}
		s.Strs[i] = string(d.data[:n])
		d.data = d.data[n:]
	}
	nops := d.uint()
	if nops > uint64(len(data)) {
		return nil, errBad
	}
	s.Ops = make([]Op, 0, nops)
	for range nops {
		code := int(d.uint())
		if code <= 0 || code >= NumOps {
			return nil, errBad
		}
		op := Op{Code: code}
		for _, f := range Formats[code] {
			if f != 'L' {
				op.Args = append(op.Args, int64(d.uint()))
				continue
			}
			n := d.uint()
			if n > uint64(len(data)) {
				return nil, errBad
			}
			op.Args = append(op.Args, int64(n))
			for range n {
				op.Args = append(op.Args, int64(d.uint()))
			}
		}
		s.Ops = append(s.Ops, op)
	}
	s.NSyms = int(d.uint())
	if d.err || len(d.data) != s.NSyms {
		return nil, errBad
	}
	return s, nil
}

type decoder struct {
	data []byte
	err  bool
}

func (d *decoder) uint() uint64 {
	v, n := binary.Uvarint(d.data)
	if n <= 0 {
		d.err = true
		d.data = nil
		return 0
	}
	d.data = d.data[n:]
	return v
}

// Format prints op, naming symbols with sym.
func (s *Summary) Format(op Op, sym func(int64) string) string {
	var b strings.Builder
	b.WriteString(names[op.Code])
	str := func(i int64) string {
		if i >= 0 && i < int64(len(s.Strs)) {
			return fmt.Sprintf("%q", s.Strs[i])
		}
		return fmt.Sprintf("str%d?", i)
	}
	i := 0
	for _, f := range Formats[op.Code] {
		a := op.Args[i]
		i++
		switch f {
		case 'n':
			fmt.Fprintf(&b, " n%d", a)
		case 'o':
			if a == 0 {
				b.WriteString(" -")
			} else {
				fmt.Fprintf(&b, " n%d", a-1)
			}
		case 's':
			b.WriteString(" " + sym(a))
		case 't':
			b.WriteString(" " + str(a))
		case 'T':
			if a == 0 {
				b.WriteString(" -")
			} else {
				b.WriteString(" " + str(a-1))
			}
		case 'i':
			fmt.Fprintf(&b, " %d", a)
		case 'L':
			b.WriteString(" (")
			for j := int64(0); j < a; j++ {
				if j > 0 {
					b.WriteString(" ")
				}
				if v := op.Args[i]; v == 0 {
					b.WriteString("-")
				} else {
					fmt.Fprintf(&b, "n%d", v-1)
				}
				i++
			}
			b.WriteString(")")
		}
	}
	return b.String()
}
