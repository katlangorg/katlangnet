import Relations.M4.ParentGraph
import Relations.M4.Duplicates

/-! The declaration pass visits each handle at its first occurrence,
with the parent after the level contents. An ownerless parent and a
native algorithm contribute names to the duplicate check. Neither
contributes a written algorithm to the identity comparison. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel Structural ParentGraph

abbrev Step := graph.Instance × graph.Identity

def stored (g : graph.Graph) : Part → Option graph.Instance
  | .Body i => some i
  | .Level k => g.levels.val[k.val]?.map (·.view)
  | _ => none

def group (g : graph.Graph) (p : Part) : List graph.Member :=
  ((stored g p).bind fun i => g.bodies.val[i.val]?).toList.flatMap (·.properties.val)

def site (g : graph.Graph) (i : graph.Member) : Option Duplicate.Site :=
  g.members.val[i.val]?.map fun a => ⟨i,a.name⟩

def sameLevel (g : graph.Graph) (p : Part) : Option graph.Member :=
  Duplicate.candidate ((group g p).filterMap (site g))

def written (g : graph.Graph) : Part → Option Step
  | .Body i => do
    let a ← g.bodies.val[i.val]?
    match a.kind with
    | .Native _ => none
    | _ => some (i,a.identity)
  | _ => none

def stamps (g : graph.Graph) (xs : List Part) :=
  (xs.filterMap (written g)).map Prod.snd

def count (g : graph.Graph) (xs : List Part) := (xs.flatMap (group g)).length

structure ResultOf (g : graph.Graph) (xs : List Part) (s : admission.order.Order) : Prop where
  before : s.before.val = (xs.filterMap (written g)).map Prod.fst
  collision : s.repeated = false ↔ (stamps g xs).Nodup
  duplicate : s.duplicate = xs.findSome? (sameLevel g)

/-- The order used to assign structural classes. Every dependency
already has a class when the enclosing object is visited. -/
inductive Finishes (d : Network) : List Part → Prop where
  | start : Finishes d []
  | next {xs p} : Finishes d xs → (∀ e ∈ d.children p, e.part ∈ xs) →
      Finishes d (xs ++ [p])

structure Sequence (g : graph.Graph) (d : Network) (root : Part) (s : admission.order.Order) : Prop where
  visit : ∃ xs, Tour d [] [root] xs ∧ xs.Nodup ∧ ResultOf g xs s
  post : Finishes d s.after.val
  same : ∀ xs, Tour d [] [root] xs → xs.Perm s.after.val

def total (g : graph.Graph) := (g.bodies.val.flatMap (·.properties.val)).length

structure Space (g : graph.Graph) (d : Network) : Prop where
  parts : 2 * d.nodes.length + 2 ≤ Usize.max
  names : total g ≤ Usize.max

structure Table (g : graph.Graph) (d : Network) : Prop where
  space : Space g d
  direct : ∀ a ∈ g.bodies.val, a.pending = false
  views : ∀ (k : Nat) l, g.levels.val[k]? = some l →
    ∃ a, g.bodies.val[l.view.val]? = some a ∧ a.kind = .Written
  read : ∀ p ∈ d.nodes, Children g true p (d.children p)
  closed : ∀ p ∈ d.nodes, ∀ e ∈ d.children p, e.part ∈ d.nodes
  bounded : ∀ p ∈ d.nodes, (d.children p).length ≤ Usize.max
  distinct : ∀ p ∈ d.nodes, ∀ q ∈ d.nodes, ∀ i, stored g p = some i → stored g q = some i → p = q
  below : ∃ a : Diagram, Layout g .Evaluation a ∧
    ∀ p ∈ d.nodes, p ∈ a.nodes ∧ Below a p 300 ∧ (d.children p).Perm (a.edges p)

end RustM4.Admit.Walk
