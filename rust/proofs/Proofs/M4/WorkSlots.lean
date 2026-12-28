import Proofs.M4.RootSlot
import Proofs.Frames

/-! A property of all allocated slots survives overwriting an inactive
cell, appending to the vector, or popping a task. No spare capacity
assumption is needed for a returned operation. -/

namespace RustM4

open Aeneas.Std katlang_kernel Access.Root RustM2

def HoldsCells {α : Type} (P : α → Prop) (w : walk.Pending α) : Prop :=
  ∀ t ∈ w.slots.val, P t

variable {α : Type} {P : α → Prop} {w u : walk.Pending α} {x : α}

theorem HoldsCells.push (h : HoldsCells P w) (valid : P x)
    (call : walk.Pending.push w x = .ok u) : HoldsCells P u := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      w.slots.slice w.cursor =
      .ok (w.slots.val[w.cursor.val]?,w.slots.slice.set_opt w.cursor) := RustM3.update _ _
  cases get : w.slots.val[w.cursor.val]? with
  | none =>
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,get,RustM3.Slots.untouched] at call
    obtain ⟨v,pushed,call⟩ := returned call
    cases Result.ok_injective call
    intro t hit
    change t ∈ v.val at hit
    rw [appended pushed,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact h t seen
    exact valid
  | some t =>
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,get] at call
    subst u
    intro a hit
    change a ∈ (RustM3.write w.slots w.cursor x).val at hit
    rw [RustM3.write_val] at hit
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
    by_cases eq : w.cursor.val = i
    · subst i
      have lt := (List.getElem?_eq_some_iff.mp get).choose
      simp [lt] at read
      subst a
      exact valid
    simp [eq] at read
    exact h a (List.mem_of_getElem? read)

theorem HoldsCells.pop (h : HoldsCells P w) (call : walk.Pending.pop w = .ok (some x,u)) :
    P x ∧ HoldsCells P u := by
  unfold walk.Pending.pop at call
  split at call
  · simp at call
  simp only [lift,bind_ok,fetch] at call
  obtain ⟨get,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rw [deref_val] at get
  exact ⟨h x (List.mem_of_getElem? get),h⟩

end RustM4
