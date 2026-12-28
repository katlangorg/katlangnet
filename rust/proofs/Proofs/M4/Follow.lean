import Proofs.M4.Census

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {t : scope.Scopes} {ts xs : Jobs} {x : scope.Task}

theorem Event.forest (ev : Event g p s ts x t xs)
    {h} (ok : Forest s.levels.val h) : ∃ k, Forest t.levels.val k := by
  cases ev with
  | shared | present | last | child => exact ⟨_,ok⟩
  | occurrence _ _ here _ record =>
    obtain ⟨v,_,set⟩ := record.levels
    rw [set]
    exact ⟨_,retained here rfl rfl ok⟩
  | @openLevel e a l outer t jobs slot placed registered =>
    obtain ⟨v,k,cs,_,_,set,_⟩ := registered.placed
    have distinct : e.body.val ≠ (container s e).val := fun h =>
      slot.separate (UScalar.eq_of_val_eq h)
    have here : (s.levels.val.set e.body.val (layer l e a p v k s.earlier outer t.order))[(container s e).val]? =
        some outer := by simp [distinct,slot.ancestor]
    rw [set]
    have atBody := acquire (b := layer l e a p v k s.earlier outer t.order) slot.level slot.unset rfl (seen.mp placed) ok
    exact ⟨_,retained here rfl rfl atBody⟩

theorem following (trace : Prefix g p s xs t ts) {h} (ok : Forest s.levels.val h)
    (eager : ∀ a ∈ g.bodies.val, a.pending = false) :
    (∃ k, Forest t.levels.val k) ∧ t.regions.val = s.regions.val ∧
      t.levels.val.length = s.levels.val.length ∧ t.inferred = s.inferred := by
  induction trace with
  | refl => exact ⟨⟨h,ok⟩,rfl,rfl,rfl⟩
  | next _ ev ih =>
    obtain ⟨⟨_,tree⟩,regions,size,index⟩ := ih
    refine ⟨ev.forest tree,?_⟩
    cases ev with
    | shared | present | last | child => exact ⟨regions,size,index⟩
    | occurrence _ _ _ _ record =>
      obtain ⟨v,_,set⟩ := record.levels
      exact ⟨by rw [record.regions,regions],by simp [set,size],record.promoted.trans index⟩
    | openLevel slot _ registered =>
      obtain ⟨v,k,cs,_,_,set,_⟩ := registered.placed
      have off := eager _ (List.mem_of_getElem? slot.body)
      exact ⟨by simp [registered.regions,off,regions],by simp [set,size],
        registered.unchanged.trans index⟩

end RustM4.Ownership
