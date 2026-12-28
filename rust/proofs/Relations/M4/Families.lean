import Relations.M4.Bodies

/-! A family owns the ordered arms. A single plain declaration owns
its own body, with the head's parameter list and an arm recording only
provenance. A family branch is a different body from its owner. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

def targets (r : lower.Region) (xs : List raw.Clause) : List Nat :=
  xs.map (fun x => r.bodies.val + x.body.val)

def Addresses (r : lower.Region) (bound : Nat) (xs : List raw.Clause) : Prop :=
  ∀ c ∈ xs, r.bodies.val + c.body.val < bound ∧
    r.patterns.val + c.parameters.val ≤ Usize.max

def Arms (r : lower.Region) (group : raw.Clauses) (id : graph.Instance)
    (a : graph.Algorithm) : Prop :=
  List.Forall₂ (WrittenArm r) group.branches.val a.arms.val ∧
    match group.grouping with
    | .Ordinary =>
      a.kind = .Written ∧ ∃ x, a.arms.val = [x] ∧ x.body = id ∧ x.patterns = a.parameters
    | .Conditional =>
      a.kind = .Family ∧ a.parameters = 0#usize ∧ ∀ x ∈ a.arms.val, x.body ≠ id

def Marked (r : lower.Region) (g : graph.Graph) (group : raw.Clauses) : Prop :=
  group.grouping = .Conditional →
    ∀ i ∈ targets r group.branches.val, ∃ a, g.bodies.val[i]? = some a ∧ a.kind = .Branch

def Property (g : graph.Graph) (m : graph.Member) (p : graph.Property) : Prop :=
  g.members.val[m.val]? = some p ∧
    ∃ a, g.bodies.val[p.owner.val]? = some a ∧ m ∈ a.properties.val

def Family (r : lower.Region) (t : Slice U16) (g : graph.Graph)
    (owner : graph.Instance) (group : raw.Clauses) (head : raw.Clause) : Prop :=
  ∃ (m : graph.Member) (n : graph.Name) (id : graph.Instance), ∃ a,
    Property g m ⟨owner,n,some ⟨r.unit,head.name⟩,id,group.public,Heads.At r group.marker⟩ ∧
    Words.Spells g.names n (Words.SourceWord t head.name) ∧
    g.bodies.val[id.val]? = some a ∧ Arms r group id a ∧ Marked r g group

end RustM4.Lowering
