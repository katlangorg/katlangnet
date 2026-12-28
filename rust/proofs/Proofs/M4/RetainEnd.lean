import Proofs.M4.RetainStep

/-! Only a completed frame enters the postorder. The preceding
encounter order continues to determine duplicates and identity keys. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}

theorem complete_part (table : Table g d) (t : Tally g d xs s)
    (len : xs.length ≤ d.nodes.length) (left : s.after.val.length < xs.length) (first : p ∈ xs)
    (settled : ∀ e ∈ d.children p, e.part ∈ s.after.val) :
    ∃ v, alloc.vec.Vec.push s.after p = .ok v ∧
      Tally g d xs {s with after := v} ∧ v.val = s.after.val ++ [p] := by
  have space := table.space.parts
  obtain ⟨v,push,eq⟩ := RustM2.push s.after p (by omega)
  exact ⟨v,push,⟨t.ids,⟨t.members.valid,t.members.size,t.members.first,t.members.known⟩,
    t.heads,t.shared,t.holds.close first settled rfl rfl eq⟩,eq⟩

end RustM4.Admit.Walk
