import Relations.M4.Families

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

def Keeps {α : Type} (xs ys : List α) : Prop :=
  ∀ (i : Nat) x, xs[i]? = some x → ys[i]? = some x

/-- On the two boundaries of a declaration pass it is possible to name
the same physical scope and all of its original members. In contrast,
classifying the scope may change its head or its deconstruction tag. -/
structure Retained (a b : graph.Algorithm) : Prop where
  identity : b.identity = a.identity
  written : b.written = a.written
  activation : b.parent = a.parent
  module : b.module = a.module
  pending : b.pending = a.pending
  block : b.block = a.block
  opens : b.opens = a.opens
  output : b.output = a.output
  properties : ∀ m ∈ a.properties.val, m ∈ b.properties.val

structure SameHead (a b : graph.Algorithm) : Prop where
  kind : b.kind = a.kind
  parameters : b.parameters = a.parameters
  arms : b.arms = a.arms

structure Retains (g h : graph.Graph) : Prop where
  words : Words.Embeds g.names h.names
  nodes : Keeps g.nodes.val h.nodes.val
  rows : Keeps g.rows.val h.rows.val
  links : Keeps g.links.val h.links.val
  patterns : Keeps g.patterns.val h.patterns.val
  members : Keeps g.members.val h.members.val
  length : g.bodies.val.length ≤ h.bodies.val.length
  bodies : ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a →
    ∃ b, h.bodies.val[i.val]? = some b ∧ Retained a b

def Unchanged (g h : graph.Graph) (touched : List Nat) : Prop :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a → i.val ∉ touched →
    ∃ b, h.bodies.val[i.val]? = some b ∧ SameHead a b

end RustM4.Lowering
