import Relations.M4.Document

/-! Entering a document preserves any preceding body slots and identities.
The same body relation is used before and after the declaration pass.
Names attached to the scope are a separate part of the relation. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

def Fields (r : lower.Region) (s : raw.Scope) (a : graph.Algorithm) : Prop :=
  a.block = s.written_block ∧ Edge r.bundles s.opens a.opens ∧ Edge r.bundles s.output a.output

def Shell (r : lower.Region) (identity : Nat) (s : raw.Scope) (a : graph.Algorithm) : Prop :=
  Fields r s a ∧ a.identity.val = identity ∧ a.written = a.identity ∧
  a.module = none ∧ a.parent = none ∧ a.pending = false

def Empty (a : graph.Algorithm) : Prop :=
  a.kind = .Inferred ∧ a.properties.val = [] ∧ a.arms.val = [] ∧
  a.parameters = 0#usize ∧ a.assignment = none

def Bodies (r : lower.Region) (first : Nat) (tree : raw.Tree) (g : graph.Graph) : Prop :=
  ∀ (i : Nat) s, tree.bodies.val[i]? = some s → ∃ a,
    g.bodies.val[r.bodies.val+i]? = some a ∧ Shell r (first+i) s a

structure FitsBodies (r : lower.Region) (first : Nat) (tree : raw.Tree) : Prop where
  addresses : r.bodies.val + tree.bodies.val.length ≤ Usize.max
  identities : first + tree.bodies.val.length ≤ Usize.max
  edges : ∀ s ∈ tree.bodies.val, Room r.bundles s.opens ∧ Room r.bundles s.output

end RustM4.Lowering
