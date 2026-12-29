import Proofs.M4.NoticeCache

/-! Inspect every insertion made while building a sibling range.
Only an absent name can extend it. A stopped construction retains
earlier faults and has no new cache entry. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

abbrev Batch := Omissions × Usize × Usize × Usize × Usize × Usize × Usize × Usize × Usize ×
  Option budget.Stop × Option Usize × Registry

def registry (b : Batch) : Registry := b.2.2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 650000 in
theorem ordinaryLoop {s parent meter items i t start os} {b : Batch}
    (prior : Collected start os t)
    (call : rewrite.forward.Rewrites.ordinary_loop1 os s parent meter items i t = .ok b) :
    Collected start b.1 (registry b) := by
  generalize tail : items.val.drop i.val = xs
  induction xs generalizing os t meter i with
  | nil =>
    have off : items.val[i.val]? = none := by rw [← List.head?_drop,tail]; rfl
    rw [rewrite.forward.Rewrites.ordinary_loop1] at call
    split at call
    · simp only [RustM4.fetch,off,bind_ok] at call
      cases Result.ok_injective call
      exact prior
    cases Result.ok_injective call
    exact prior
  | cons p xs ih =>
    rw [rewrite.forward.Rewrites.ordinary_loop1] at call
    split at call
    case isFalse =>
      cases Result.ok_injective call
      exact prior
    have read : items.val[i.val]? = some p := by rw [←List.head?_drop,tail]; rfl
    have space := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).choose items.property
    have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
      simpa using RustM3.add_val i 1#usize (by simp; omega)
    simp only [RustM4.fetch,read,lift,bind_ok] at call
    obtain ⟨⟨os',m,t'⟩,step,call⟩ := returned call
    have after : Collected start os' t' := by
      split at step
      case' h_1 =>
        obtain ⟨opt,lookup,step⟩ := returned step
        cases opt with
        | some =>
          simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at step
          cases Result.ok_injective step
          exact prior
        | none =>
          simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte] at step
          obtain ⟨_,_,step⟩ := returned step
          obtain ⟨_,_,step⟩ := returned step
          split at step
          · cases Result.ok_injective step
            exact prior
          obtain ⟨⟨_,_⟩,_,step⟩ := returned step
          obtain ⟨⟨_,_⟩,add,step⟩ := returned step
          cases Result.ok_injective step
          split at add
          · obtain ⟨⟨_,_⟩,store,add⟩ := returned add
            obtain ⟨_,push,add⟩ := returned add
            cases Result.ok_injective add
            exact prior.next lookup store push
          cases Result.ok_injective add
          exact prior
      all_goals
        cases Result.ok_injective step
        exact prior
    exact ih after (i := core.num.Usize.saturating_add i 1#usize) (meter := m) call
      (by rw [next,←List.drop_drop,tail]; rfl)

theorem ordinary {a g s parent ps meter a' meter'} (prior : Backed s a)
    (run : rewrite.forward.Rewrites.ordinary a g s parent ps meter = .ok (a',meter')) :
    Backed s a' := by
  rw [rewrite.forward.Rewrites.ordinary] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case' isTrue =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    case' isTrue =>
      obtain ⟨_,first,run⟩ := returned run
      obtain ⟨⟨v,_,_,_,_,_,_,_,_,_,_,index⟩,loop,run⟩ := returned run
      have ready : Collected a.omissions v index := ordinaryLoop (Collected.empty _ first) loop
      obtain ⟨xs,grow,_⟩ := ready.2
      have ix := prior.1.extend grow
      have stored := prior.2.extend grow
      simp only [uncurry_apply_pair] at run
      split at run
      · cases Result.ok_injective run
        exact ⟨ix,stored⟩
      obtain ⟨⟨_,_⟩,insert,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨ix,stored.store ready.shared insert⟩
  all_goals
    cases Result.ok_injective run
    exact prior

end RustM4.Reporting.Forward
