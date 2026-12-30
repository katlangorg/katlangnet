import Proofs.M4.PostedTrack

/-! The two mutable accesses held by the fact table replace an
existing slot. Index validity and the number of summaries persist
for arbitrary replacement values, including unresolved endpoints. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel
open katlang_kernel.«structure»

variable {base f t : Facts} {bound : Nat}

theorem Keys.edit {i x back} (h : Keys f bound) (run : Facts.edit f i = .ok (x,back))
    (v : Summary) : Keys (back v) bound := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  cases read : f.summaries.val[i.val]? with
  | none => simp [Facts.edit,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some a =>
    simp only [Facts.edit,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    cases Result.ok_injective run
    change Keys {f with summaries := RustM3.write f.summaries i v} bound
    exact ⟨by simp [RustM3.write_val,h.size],h.candidates,h.absent,h.branches,
      h.recovered,h.offered,h.provided,h.answers⟩

theorem Keys.reference {i x back} (h : Keys f bound) (run : Facts.at f i = .ok (x,back))
    (v : Reference) : Keys (back v) bound := by
  rw [Facts.at] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some _ =>
    cases Result.ok_injective run
    exact ⟨h.size,h.candidates,h.absent,h.branches,h.recovered,h.offered,h.provided,h.answers⟩

theorem Kept.detect {g s i c scopes changes} (h : Kept base f bound)
    (run : inputs.Facts.detect f g s i c = .ok (t,scopes,changes)) : Kept base t bound := by
  rw [inputs.Facts.detect] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨a,_⟩,editAt,run⟩ := returned run
  obtain ⟨⟨_,b⟩,mark,run⟩ := returned run
  have eq : a = b := by
    split at mark
    · exact (Prod.mk.inj (Result.ok_injective mark)).2
    obtain ⟨_,_,mark⟩ := returned mark
    exact (Prod.mk.inj (Result.ok_injective mark)).2
  subst b
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact h.put editAt _ (by rfl)

theorem Kept.reorder {g s i} (h : Kept base f bound)
    (run : inputs.Facts.reorder_inputs f g s i = .ok t) : Kept base t bound := by
  rw [inputs.Facts.reorder_inputs] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,flag,run⟩ := returned run
  have eq : f = x := by
    split at flag
    · obtain ⟨_,_,flag⟩ := returned flag
      exact (Prod.mk.inj (Result.ok_injective flag)).1
    exact (Prod.mk.inj (Result.ok_injective flag)).1
  subst x
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,editAt,run⟩ := returned run
  cases Result.ok_injective run
  exact h.put editAt _ (by rfl)

theorem Keys.detect {g s i c scopes changes} (h : Keys f bound)
    (run : inputs.Facts.detect f g s i c = .ok (t,scopes,changes)) : Keys t bound :=
  (h.start.detect run).toKeys

theorem Keys.reorder {g s i} (h : Keys f bound)
    (run : inputs.Facts.reorder_inputs f g s i = .ok t) : Keys t bound :=
  (h.start.reorder run).toKeys

end RustM4.Lookup.Census
