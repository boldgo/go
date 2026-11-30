// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package interp

// sync.Map: the interpreter keeps a Map's entries in a hashmap beside it,
// by the address of its first cell, which the census owns as it owns the
// Map. An image holds a Map that is empty, or that is one of syncCaches,
// caches of what a pure function computes, whose entries it drops.

import (
	"go/token"
	"go/types"
	"slices"
)

var syncCaches = []string{
	"encoding/xml.tinfoMap",
	"encoding/json.fieldCache",
	"encoding/json.encoderCache",
}

type syncMap struct {
	h     *hashmap
	cache bool
}

var (
	syncMaps   map[*value]*syncMap
	cacheCells map[*value]bool
	anyType    = types.NewInterfaceType(nil, nil)
)

func syncMapInit(i *interpreter) {
	syncMaps = map[*value]*syncMap{}
	cacheCells = map[*value]bool{}
	for g, cell := range i.globals {
		if g.Pkg != nil && slices.Contains(syncCaches, g.Pkg.Pkg.Path()+"."+g.Name()) {
			cacheCells[cell] = true
		}
	}
}

// syncTable returns the entries of the Map that p points to.
func syncTable(p *value) *syncMap {
	key := &(*p).(structure)[0]
	t := syncMaps[key]
	if t == nil {
		t = &syncMap{h: makeMap(anyType, 0).(*hashmap), cache: cacheCells[p]}
		syncMaps[key] = t
		if cs == nil || t.cache {
			return t
		}
		if o, ok := cs.ownerOf(key); ok {
			cs.maps[mapPtr(t.h)] = o
		}
	}
	return t
}

// syncEntries returns the entries of Map st, or nil.
func syncEntries(st structure) *syncMap {
	if len(st) == 0 {
		return nil
	}
	return syncMaps[&st[0]]
}

func init() {
	ms := map[string]func(fr *frame, h *hashmap, args []value) value{
		"Load": func(_ *frame, h *hashmap, args []value) value {
			rmap(h)
			if v := h.lookup(args[0].(hashable)); v != nil {
				return tuple{v, true}
			}
			return tuple{iface{}, false}
		},
		"Store": func(_ *frame, h *hashmap, args []value) value {
			wmap(h, args[0])
			h.insert(args[0].(hashable), args[1])
			return nil
		},
		"LoadOrStore": func(_ *frame, h *hashmap, args []value) value {
			rmap(h)
			if v := h.lookup(args[0].(hashable)); v != nil {
				return tuple{v, true}
			}
			wmap(h, args[0])
			h.insert(args[0].(hashable), args[1])
			return tuple{args[1], false}
		},
		"LoadAndDelete": func(_ *frame, h *hashmap, args []value) value {
			rmap(h)
			v := h.lookup(args[0].(hashable))
			if v == nil {
				return tuple{iface{}, false}
			}
			wmap(h, args[0])
			h.delete(args[0].(hashable))
			return tuple{v, true}
		},
		"Delete": func(_ *frame, h *hashmap, args []value) value {
			rmap(h)
			if h.lookup(args[0].(hashable)) != nil {
				wmap(h, args[0])
				h.delete(args[0].(hashable))
			}
			return nil
		},
		"Swap": func(_ *frame, h *hashmap, args []value) value {
			rmap(h)
			v := h.lookup(args[0].(hashable))
			wmap(h, args[0])
			h.insert(args[0].(hashable), args[1])
			if v == nil {
				return tuple{iface{}, false}
			}
			return tuple{v, true}
		},
		"CompareAndSwap": func(_ *frame, h *hashmap, args []value) value {
			rmap(h)
			v := h.lookup(args[0].(hashable))
			if v == nil || !equals(anyType, v, args[1]) {
				return false
			}
			wmap(h, args[0])
			h.insert(args[0].(hashable), args[2])
			return true
		},
		"CompareAndDelete": func(_ *frame, h *hashmap, args []value) value {
			rmap(h)
			v := h.lookup(args[0].(hashable))
			if v == nil || !equals(anyType, v, args[1]) {
				return false
			}
			wmap(h, args[0])
			h.delete(args[0].(hashable))
			return true
		},
		"Range": func(fr *frame, h *hashmap, args []value) value {
			rmap(h)
			if cs != nil {
				cs.mapit = true
			}
			keys, ok := mapKeys(h)
			if !ok {
				abortf("ranges over a sync.Map whose keys have no order fixed at build time")
			}
			var kv []value
			for _, k := range keys {
				kv = append(kv, k, h.lookup(k.(hashable)))
			}
			for k := 0; k < len(kv); k += 2 {
				if !call(fr.i, fr, token.NoPos, args[0], kv[k:k+2:k+2]).(bool) {
					break
				}
			}
			return nil
		},
		"Clear": func(_ *frame, h *hashmap, _ []value) value {
			for _, e := range h.entries() {
				for ; e != nil; e = e.next {
					wmap(h, e.key)
				}
			}
			h.table = map[int]*entry{}
			h.length = 0
			return nil
		},
	}
	for name, m := range ms {
		externals["(*sync.Map)."+name] = func(fr *frame, args []value) value {
			return m(fr, syncTable(args[0].(*value)).h, args[1:])
		}
	}
}
