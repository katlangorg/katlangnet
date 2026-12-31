import Proofs.M4.Edits
import Proofs.Frames

/-! The two writes in clause admission change only an arm's body.
Both return whenever the family exists, even for an absent arm.
An out-of-range ordinal leaves all arms alone. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

theorem attach {g : graph.Graph} {p : scope.Clause} {a : graph.Algorithm}
    (read : g.bodies.val[p.family.val]? = some a) (body : graph.Instance) :
    ∃ arms, materialization.attach g p body =
      .ok (Lowering.put g p.family {a with arms := arms}) ∧
      arms.val.length = a.arms.val.length ∧
      ∀ k, arms.val[k]? = (a.arms.val[k]?).map (fun arm =>
        if k = p.index.val then {arm with body} else arm) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice graph.Arm)
      a.arms.slice p.index = .ok (a.arms.val[p.index.val]?,a.arms.slice.set_opt p.index) :=
    RustM3.update _ _
  rw [materialization.attach,Lowering.edit read,bind_ok,uncurry_apply_pair]
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,access]
  cases hit : a.arms.val[p.index.val]? with
  | none =>
    refine ⟨a.arms,?_,rfl,?_⟩
    · rw [RustM3.Slots.untouched]
    intro k
    by_cases same : k = p.index.val
    · simp [same,hit]
    simp [same]
  | some arm =>
    refine ⟨RustM3.write a.arms p.index {arm with body},rfl,?_,?_⟩
    · simp [RustM3.write_val]
    intro k
    by_cases same : k = p.index.val
    · simp [same,RustM3.write_val,hit,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
    simp [RustM3.write_val,List.getElem?_set_ne (Ne.symm same),same]

end RustM4.Clauses
