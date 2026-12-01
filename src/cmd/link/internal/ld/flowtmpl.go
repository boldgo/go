// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import "text/template/parse"

// templateNames adds to names the field and method names the template
// text, with delimiters l and r, can look up, and to withArgs those it can
// call with arguments. The evaluator passes arguments, and a piped value,
// only to the last name of a command's first word; any other call of a
// method that has parameters fails before it is made.
func templateNames(text, l, r string, names, withArgs map[string]bool) {
	t := parse.New("x")
	t.Mode = parse.SkipFuncCheck | parse.ParseComments
	set := map[string]*parse.Tree{}
	if _, err := t.Parse(text, l, r, set); err != nil {
		return
	}
	w := tmplWalk{names, withArgs}
	for _, tr := range set {
		w.walk(tr.Root)
	}
}

type tmplWalk struct {
	names, withArgs map[string]bool
}

func (w tmplWalk) walk(n parse.Node) {
	switch n := n.(type) {
	case *parse.ListNode:
		if n == nil {
			return
		}
		for _, x := range n.Nodes {
			w.walk(x)
		}
	case *parse.ActionNode:
		w.walk(n.Pipe)
	case *parse.PipeNode:
		if n == nil {
			return
		}
		for _, v := range n.Decl {
			w.walk(v)
		}
		for i, c := range n.Cmds {
			if i > 0 || len(c.Args) > 1 {
				w.called(c.Args[0])
			}
			w.walk(c)
		}
	case *parse.CommandNode:
		for _, a := range n.Args {
			w.walk(a)
		}
	case *parse.FieldNode:
		w.add(n.Ident)
	case *parse.ChainNode:
		w.walk(n.Node)
		w.add(n.Field)
	case *parse.VariableNode:
		w.add(n.Ident[1:])
	case *parse.IfNode:
		w.branch(&n.BranchNode)
	case *parse.RangeNode:
		w.branch(&n.BranchNode)
	case *parse.WithNode:
		w.branch(&n.BranchNode)
	case *parse.TemplateNode:
		w.walk(n.Pipe)
	}
}

func (w tmplWalk) add(ids []string) {
	for _, s := range ids {
		w.names[s] = true
	}
}

// called notes the name that the first word of a command with arguments
// calls.
func (w tmplWalk) called(n parse.Node) {
	var ids []string
	switch n := n.(type) {
	case *parse.FieldNode:
		ids = n.Ident
	case *parse.ChainNode:
		ids = n.Field
	case *parse.VariableNode:
		ids = n.Ident[1:]
	}
	if len(ids) > 0 {
		w.withArgs[ids[len(ids)-1]] = true
	}
}

func (w tmplWalk) branch(b *parse.BranchNode) {
	w.walk(b.Pipe)
	w.walk(b.List)
	w.walk(b.ElseList)
}
