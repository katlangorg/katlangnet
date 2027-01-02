import Proofs.M4.NoticeOccurrence
import Proofs.M4.RewritePlacement

/-! Follow occurrences in reverse row order. The frame from each
actual rewrite supplies the next call's written-signature premises.
Both the stopped and completed rewrites retain an indexed log. -/

namespace RustM4.Reporting.Forward.Flow

open Aeneas.Std katlang_kernel Access.Root Access.Placement

set_option maxHeartbeats 850000 in
theorem bodyLoop (s b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order) :
    ∀ self arena map (meter : budget.Meter) j, Heads arena s → Backed s self →
      Preserves s (rewrite.Rewrites.body_loop1 self arena map s b v v1 i v2 v3 v4 v5 v6 v7 i1 t
        i2 v8 v9 v10 v11 i3 i4 o i5 meter.work meter.reads meter.entries meter.storage
        meter.max_work meter.max_reads meter.max_entries meter.max_storage
        meter.failure meter.cancel_at order j) := by
  intro self arena map meter j
  generalize eq : j.val = k
  induction k generalizing self arena map meter j with
  | zero =>
    have zero : ¬ j > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_right zero]
    intro _ prior
    exact finish _ prior
  | succ k step =>
    have low : 0#usize < j := by simp [UScalar.lt_equiv,eq]
    have dec : (core.num.Usize.saturating_sub j 1#usize).val = k := by
      simp [RustM3.sub_val,eq]
    let j' := core.num.Usize.saturating_sub j 1#usize
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_left low]
    intro heads prior out run
    by_cases live : core.option.Option.is_none meter.failure = true
    · simp only [live,↓reduceIte,lift,bind_ok] at run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact step self arena map meter j' dec heads prior out run
      obtain ⟨⟨mid,g,r,u⟩,write,run⟩ := returned run
      have valid : Backed s mid := occurrence _ _ _ _ _ _ heads prior _ write
      have next : Heads g s := heads.after (Keep.occurrence _ _ _ _ _ _ _ _ write)
      simp only [uncurry_apply_pair] at run
      by_cases fail : core.option.Option.is_some u.failure = true
      · rw [ite_eq_left fail] at run
        exact step {mid with stopped := some (i5,some j')} g r u j' dec next valid out run
      rw [ite_eq_right fail] at run
      exact step mid g r u j' dec next valid out run
    simp only [live] at run
    cases Result.ok_injective run
    exact prior

theorem body {self arena map s choices id meter out g map' meter'}
    (heads : Heads arena s) (prior : Backed s self)
    (call : rewrite.Rewrites.body self arena map s choices id meter = .ok (out,g,map',meter')) :
    Backed s out ∧ Heads g s := by
  refine ⟨?_,heads.after (Keep.rewritten _ _ _ _ _ _ _ _ call)⟩
  rw [rewrite.Rewrites.body] at call
  obtain ⟨⟨mid,prog,paid⟩,start,call⟩ := returned call
  have initialized : Backed s mid := install _ _ _ _ _ prior _ start
  have front : Heads prog s := heads.after (Keep.install _ _ _ _ _ _ start)
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact initialized
  obtain ⟨log,prepare,call⟩ := returned call
  have backed : Backed s log := by
    split at prepare <;> cases Result.ok_injective prepare <;> exact initialized
  obtain ⟨⟨r,_,_,_,_,_,_,_,_,_,_,_,_⟩,loop,call⟩ := returned call
  have valid : Backed s r :=
    bodyLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ log prog map paid _ front backed _ loop
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact valid

end RustM4.Reporting.Forward.Flow
