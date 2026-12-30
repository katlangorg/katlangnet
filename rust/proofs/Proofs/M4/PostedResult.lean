import Proofs.M4.PostedScan

/-! A successful call on a closed list returns it unchanged.
An active call replaces one summary and adds the listed keys
to the long-lived index. No path or allocation bound is assumed. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t x y : Facts} {id : graph.Instance}

structure Refreshed (before : Facts) (owner : graph.Instance) (after : Facts) : Prop where
  shape : after = {before with
    references := after.references
    summaries := after.summaries
    offers := {before.offers with provided := after.offers.provided}}
  length : after.summaries.val.length = before.summaries.val.length
  aligned : Aligned after.offers.provided
  display : ∃ a : Summary, after.summaries.val[owner.val]? = some a ∧
    (a.providers.val.map Provider.key).Nodup ∧
    (∀ i j, Entry after.offers.provided i j () ↔
      Entry before.offers.provided i j () ∨ i = owner ∧ j ∈ a.providers.val.map Provider.key) ∧
    ∀ k : Nat, k ≠ owner.val → after.summaries.val[k]? = before.summaries.val[k]?

theorem edited {i a back} (step : Facts.edit f i = .ok (a,back)) (v : Summary) :
    f.summaries.val[i.val]? = some a ∧
    back v = {f with summaries := RustM3.write f.summaries i v} := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  cases read : f.summaries.val[i.val]? with
  | none => simp [Facts.edit,lift,alloc.vec.Vec.deref_mut,get,read] at step
  | some _ =>
    simp only [Facts.edit,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at step
    cases Result.ok_injective step
    exact ⟨rfl,rfl⟩

private theorem close {a back ps b} (layout : Added f id x ps)
    (unique : (ps.val.map Provider.key).Nodup) (step : Facts.edit x id = .ok (a,back)) :
    Refreshed f id (back {a with providers := ps,closed := b}) := by
  obtain ⟨get,eq⟩ := edited step {a with providers := ps,closed := b}
  have low := (List.getElem?_eq_some_iff.mp get).choose
  rw [eq]
  constructor
  · rw [layout.shape]
  · simp only [RustM3.write_val,List.length_set]
    rw [layout.shape]
  · exact layout.aligned
  refine ⟨{a with providers := ps,closed := b},?_,unique,layout.pairs,?_⟩
  · simp [RustM3.write_val,low]
  intro k ne
  simp only [RustM3.write_val,List.getElem?_set_ne (Ne.symm ne)]
  rw [layout.shape]

theorem refreshed {g s c r} (valid : Aligned f.offers.provided)
    (run : opens.Facts.providers f g s id c = .ok (t,r)) : t = f ∨ Refreshed f id t := by
  rw [opens.Facts.providers] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact .inl rfl
  obtain ⟨_,fresh,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,i,_,_,_⟩,step,run⟩ := returned run
  obtain ⟨eq,layout,unique⟩ := scan_result valid fresh step
  subst i
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  have final := (Prod.mk.inj (Result.ok_injective run)).1
  rw [←final]
  exact .inr (close layout unique write)

end RustM4.Lookup.Census
