// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package native

import (
	"bufio"
	"cmd/internal/effsum"
	"crypto/sha256"
	"encoding/gob"
	"fmt"
	"io"
	"os"
)

// The capture runs of a build link the same code, and the composition of
// its summaries depends on nothing else: on them, the graph and the code
// of the functions without one. So a run keeps what the need walk uses of
// it in a file that the build's later runs read instead of composing.

const composedVersion = "initimage composed 1"

type composedFile struct {
	Version  string
	Key      [2][sha256.Size]byte // of the summaries and the graph
	ReadOnly []composedRO
	Funcs    []composedFunc
	Nodes    []composedNode
}

type composedRO struct {
	ID uint32
	RO bool
}

type composedFunc struct {
	ID     uint32
	GE, NE []composedEff
	ST     []composedStore
}

type composedEff struct {
	ID uint32
	W  effsum.Depths
	E  int
}

type composedStore struct {
	K     uint64
	G     uint32
	Depth int
	Rel   effsum.Rel
}

type composedNode struct {
	Name  string
	Sets  []uint32
	Edges []composedEdge
}

type composedEdge struct {
	K   uint64
	Rel effsum.Rel
}

// composeEffects reads the summaries in file and composes them. With
// opt.Composed set, it reads the composition from there instead if an
// earlier run made it of the same summaries and graph, and writes it
// there otherwise.
func (c *conv) composeEffects(file, graph string) (*effects, error) {
	saved := c.opt.Composed
	var key [2][sha256.Size]byte
	if saved != "" {
		for i, name := range []string{file, graph} {
			h, err := hashFile(name)
			if err != nil {
				return nil, err
			}
			key[i] = h
		}
		if cf, err := readComposed(saved); err == nil && cf.Key == key && c.sameReadOnly(cf) {
			return c.reuse(cf), nil
		}
	}
	x, err := c.readEffects(file)
	if err != nil {
		return nil, err
	}
	if saved == "" && c.opt.Log != nil {
		return x, nil
	}
	cf := x.composed()
	cf.Key = key
	if saved != "" {
		if err := writeComposed(saved, cf); err != nil {
			return nil, err
		}
	}
	if c.opt.Log != nil {
		// The log explains writes from the whole composition.
		return x, nil
	}
	return c.reuse(cf), nil
}

func hashFile(name string) ([sha256.Size]byte, error) {
	var sum [sha256.Size]byte
	f, err := os.Open(name)
	if err != nil {
		return sum, err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return sum, err
	}
	h.Sum(sum[:0])
	return sum, nil
}

func readComposed(name string) (*composedFile, error) {
	f, err := os.Open(name)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var cf composedFile
	if err := gob.NewDecoder(bufio.NewReader(f)).Decode(&cf); err != nil {
		return nil, err
	}
	if cf.Version != composedVersion {
		return nil, fmt.Errorf("%s: %s, not %s", name, cf.Version, composedVersion)
	}
	return &cf, nil
}

func writeComposed(name string, cf *composedFile) error {
	f, err := os.Create(name)
	if err != nil {
		return err
	}
	w := bufio.NewWriter(f)
	err = gob.NewEncoder(w).Encode(cf)
	if err == nil {
		err = w.Flush()
	}
	if cerr := f.Close(); err == nil {
		err = cerr
	}
	return err
}

// sameReadOnly reports whether the code of each function without a
// summary that the composition read still reads as it did.
func (c *conv) sameReadOnly(cf *composedFile) bool {
	for _, r := range cf.ReadOnly {
		if int(r.ID) >= len(c.graph.syms) || c.codeReadOnly(c.graph.syms[r.ID].name) != r.RO {
			return false
		}
	}
	return true
}

// composed returns what the need walk uses of x.
func (x *effects) composed() *composedFile {
	cf := &composedFile{Version: composedVersion}
	for id, ro := range x.readOnly {
		cf.ReadOnly = append(cf.ReadOnly, composedRO{id, ro})
	}
	for _, f := range x.list {
		if f.s == nil {
			continue
		}
		cfn := composedFunc{ID: f.id}
		for id, e := range f.ge {
			cfn.GE = append(cfn.GE, composedEff{id, e.w, e.e})
		}
		for id, e := range f.ne {
			cfn.NE = append(cfn.NE, composedEff{id, e.w, e.e})
		}
		for k, m := range f.st {
			for t, r := range m {
				cfn.ST = append(cfn.ST, composedStore{k, t.g, t.depth, r})
			}
		}
		cf.Funcs = append(cf.Funcs, cfn)
	}
	// What a node points to can be nodes not made yet.
	for i := 0; i < len(x.nodes); i++ {
		o := x.nodeOut(uint32(i))
		n := composedNode{Name: x.nodeName(uint32(i)), Sets: o.sets}
		for _, e := range o.edges {
			n.Edges = append(n.Edges, composedEdge{e.k, e.rel})
		}
		cf.Nodes = append(cf.Nodes, n)
	}
	return cf
}

// reuse returns the composition cf holds.
func (c *conv) reuse(cf *composedFile) *effects {
	x := &effects{c: c, funcs: make(map[uint32]*fxFunc, len(cf.Funcs)), reused: true}
	for _, cfn := range cf.Funcs {
		f := &fxFunc{id: cfn.ID, ge: make(map[uint32]fxEff, len(cfn.GE))}
		for _, e := range cfn.GE {
			f.ge[e.ID] = fxEff{e.W, e.E}
		}
		if len(cfn.NE) > 0 {
			f.ne = make(map[uint32]fxEff, len(cfn.NE))
			for _, e := range cfn.NE {
				f.ne[e.ID] = fxEff{e.W, e.E}
			}
		}
		if len(cfn.ST) > 0 {
			f.st = map[uint64]map[stKey]effsum.Rel{}
			for _, s := range cfn.ST {
				m := f.st[s.K]
				if m == nil {
					m = map[stKey]effsum.Rel{}
					f.st[s.K] = m
				}
				m[stKey{s.G, s.Depth}] = s.Rel
			}
		}
		x.funcs[cfn.ID] = f
	}
	x.outs = make([]*nodeOut, len(cf.Nodes))
	x.names = make([]string, len(cf.Nodes))
	for i, n := range cf.Nodes {
		o := &nodeOut{sets: n.Sets}
		for _, e := range n.Edges {
			o.edges = append(o.edges, nodeEdge{e.K, e.Rel})
		}
		x.outs[i] = o
		x.names[i] = n.Name
	}
	return x
}
