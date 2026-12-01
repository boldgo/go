// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ld

import "text/template/parse"

// templateNames adds to names the field and method names the template
// text, with delimiters l and r, can look up.
func templateNames(text, l, r string, names map[string]bool) {
	t := parse.New("x")
	t.Mode = parse.SkipFuncCheck | parse.ParseComments
	set := map[string]*parse.Tree{}
	if _, err := t.Parse(text, l, r, set); err != nil {
		return
	}
	for _, tr := range set {
		walkTemplate(tr.Root, names)
	}
}

func walkTemplate(n parse.Node, names map[string]bool) {
	switch n := n.(type) {
	case *parse.ListNode:
		if n == nil {
			return
		}
		for _, x := range n.Nodes {
			walkTemplate(x, names)
		}
	case *parse.ActionNode:
		walkTemplate(n.Pipe, names)
	case *parse.PipeNode:
		if n == nil {
			return
		}
		for _, v := range n.Decl {
			walkTemplate(v, names)
		}
		for _, c := range n.Cmds {
			walkTemplate(c, names)
		}
	case *parse.CommandNode:
		for _, a := range n.Args {
			walkTemplate(a, names)
		}
	case *parse.FieldNode:
		for _, s := range n.Ident {
			names[s] = true
		}
	case *parse.ChainNode:
		walkTemplate(n.Node, names)
		for _, s := range n.Field {
			names[s] = true
		}
	case *parse.VariableNode:
		for _, s := range n.Ident[1:] {
			names[s] = true
		}
	case *parse.IfNode:
		walkBranch(&n.BranchNode, names)
	case *parse.RangeNode:
		walkBranch(&n.BranchNode, names)
	case *parse.WithNode:
		walkBranch(&n.BranchNode, names)
	case *parse.TemplateNode:
		walkTemplate(n.Pipe, names)
	}
}

func walkBranch(b *parse.BranchNode, names map[string]bool) {
	walkTemplate(b.Pipe, names)
	walkTemplate(b.List, names)
	walkTemplate(b.ElseList, names)
}
