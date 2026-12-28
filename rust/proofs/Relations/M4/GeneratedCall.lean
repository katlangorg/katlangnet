import Relations.M4.Spread

/-! A selected application preserves the edge. Invocation of a member
is still a dot, with its receiver, member, identifier extent and fallback.
The call receives the original site, whole extent and source origin. -/

namespace RustM4.Spread

open Aeneas.Std katlang_kernel

def invokedTerm (n : graph.Node) (args : graph.Rows) : graph.Term → graph.Term
  | .Dot receiver member site _ fallback => .Dot receiver member site (some args) fallback
  | _ => .Call n args

def copied (k : graph.Node) (p : overlay.Place) : overlay.Place :=
  {fresh k p.origin with route := p.route, fallback := p.fallback}

structure Inserted (g h : graph.Graph) (m u : overlay.Map)
    (n : graph.Node) (e : graph.Expression) (p : overlay.Place)
    (args : graph.Rows) (k : graph.Node) : Prop where
  address : k.val = g.nodes.val.length
  paired : k.val = m.places.val.length
  term : h.nodes.val = g.nodes.val ++ [{e with term := invokedTerm n args e.term}]
  origin : u.places.val = m.places.val ++ [copied k p]
  unchanged : {h with nodes := g.nodes} = g
  names : u.named = m.named

end RustM4.Spread
