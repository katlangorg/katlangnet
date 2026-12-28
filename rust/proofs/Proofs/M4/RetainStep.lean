import Proofs.M4.Tally
import Proofs.M4.ParentQueue

/-! A repeated handle can add at most one entry to the shared-part index.
This visit leaves the member, identity and postorder tables intact. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}

theorem shared_part (table : Table g d) (here : p ∈ d.nodes) (t : Tally g d xs s) :
    ∃ b j, admission.order.fresh s.shared p = .ok (b,j) ∧ Tally g d xs {s with shared := j} ∧
      (∀ q, Marked j q ↔ Marked s.shared q ∨ q = p) := by
  obtain ⟨prior,track⟩ := t.shared
  have cap := table.space.parts
  rcases mark_space (by omega) track here with ⟨old,used⟩|⟨_,j,put,extend⟩
  · refine ⟨false,s.shared,used,t,fun q => ⟨Or.inl,?_⟩⟩
    rintro (hit|rfl)
    · exact hit
    exact (track.reads _).mpr old
  refine ⟨true,j,put,⟨t.ids,⟨t.members.valid,t.members.size,t.members.first,t.members.known⟩,
    t.heads,⟨_,extend⟩,⟨t.holds.heads,t.holds.names,t.holds.seen,t.holds.inner⟩⟩,
    fun q => ?_⟩
  unfold Marked
  rw [extend.reads,track.reads,List.mem_append,List.mem_singleton]

end RustM4.Admit.Walk
