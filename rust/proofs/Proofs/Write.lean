import Proofs.Primitives

/-! Exact effect of a checked mutable slice access. The only models
needed are Vec.deref_mut and SliceIndexUsizeSlice.get_mut. -/

namespace RustM3

open Aeneas.Std katlang_kernel

def write {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) : alloc.vec.Vec α :=
  ⟨v.slice.set_opt i (some x)⟩

theorem write_val {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) :
    (write v i x).val = v.val.set i.val x := by
  change (v.slice.set_opt i (some x)).val = v.slice.val.set _ _
  rw [Slice.set_opt_val_eq]
  generalize v.slice.val = xs, i.val = n
  induction xs generalizing n with
  | nil => simp
  | cons h xs ih => cases n <;> simp [List.set_opt,ih]

theorem update {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.deref_mut v).1 i = .ok (v.val[i.val]?,v.slice.set_opt i) := by
  rfl

end RustM3
