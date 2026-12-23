import Proofs.Binding

/-! Bounds and slice facts shared by the extraction proofs. -/

namespace RustM2

open Aeneas.Std katlang_kernel

theorem room : 65536 ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]

theorem eqval {ty : UScalarTy} {i j : UScalar ty} : i = j ↔ i.val = j.val :=
  ⟨UScalar.val_eq_of_eq,UScalar.eq_of_val_eq⟩

theorem plusOne (i : Usize) (small : i.val < Usize.max) :
    ∃ j, Usize.checked_add i 1#usize = some j ∧ j.val = i.val + 1 := by
  obtain ⟨j,h,hv⟩ := RustBinder.total (Usize.add_spec (x := i) (y := 1#usize) (by simpa using small))
  exact ⟨j,by simp only [Usize.checked_add, core.num.checked_add_UScalar,h]; rfl,by simpa using hv⟩

abbrev Iter := core.slice.iter.Iter
abbrev Vec := alloc.vec.Vec

def Rest {α : Type} (it : Iter α) (xs : List α) : Prop :=
  it.slice.val.drop it.i = xs

theorem more {α : Type} {it : Iter α} {x : α} {xs : List α} (h : Rest it (x::xs)) :
    ∃ j, core.slice.iter.IteratorSliceIter.next it = .ok (some x,j) ∧ Rest j xs := by
  have lt : it.i < it.slice.val.length := by
    by_contra! h'
    have hz := List.drop_eq_nil_iff.mpr h'
    rw [show it.slice.val.drop it.i = _ from h] at hz
    contradiction
  unfold Rest at h
  rw [List.drop_eq_getElem_cons lt] at h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simpa using lt)]
  exact ⟨_,rfl,rfl⟩

theorem exhausted {α : Type} {it : Iter α} (h : Rest it []) :
    core.slice.iter.IteratorSliceIter.next it = .ok (none,it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (by simpa using List.drop_eq_nil_iff.mp h)]

theorem rest_start {α : Type} (s : Slice α) : Rest ⟨s,0⟩ s.val := by simp [Rest]

theorem push {α : Type} (v : Vec α) (x : α) (lt : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = .ok w ∧ w.val = v.val ++ [x] :=
  RustBinder.total (alloc.vec.Vec.push_spec v x lt)

@[simp] theorem new_val (α : Type) : (alloc.vec.Vec.new α).val = [] := by rfl

end RustM2
