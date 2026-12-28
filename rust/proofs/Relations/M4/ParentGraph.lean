import Relations.M4.Architecture

/-! First encounter in the parent-first, written edge order, before
identification. Even edges hidden from evaluator preflight by deferral
are inspected for a host token. History contains handles, so copying
the contents of a level never identifies two different levels. -/

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural

structure Network where
  nodes : List Part
  children : Part → List Arc

def destinations (d : Network) (p : Part) := (d.children p).map (·.part)

structure Describes (g : graph.Graph) (d : Network) : Prop where
  capacity : d.nodes.length + 2 ≤ Usize.max
  bounded : ∀ p ∈ d.nodes, (d.children p).length ≤ Usize.max
  read : ∀ p ∈ d.nodes, Children g false p (d.children p)
  closed : ∀ p ∈ d.nodes, ∀ e ∈ d.children p, e.part ∈ d.nodes

inductive Tour (d : Network) : List Part → List Part → List Part → Prop where
  | halt {seen} : Tour d seen [] seen
  | skip {p seen xs out} : p ∈ seen → Tour d seen xs out → Tour d seen (p::xs) out
  | enter {p seen xs out} : p ∉ seen →
    Tour d (seen ++ [p]) (destinations d p ++ xs) out → Tour d seen (p::xs) out

inductive Reached (d : Network) (root : Part) : Part → Prop where
  | here : Reached d root root
  | next {p r} : Reached d root p → r ∈ destinations d p → Reached d root r

def parent : Part → Option graph.Parent
  | .Level k => some k
  | _ => none

def Order (d : Network) (root : Part) (ps : List graph.Parent) :=
  ∃ trace, Tour d [] [root] trace ∧ ps = trace.filterMap parent

end RustM4.ParentGraph
