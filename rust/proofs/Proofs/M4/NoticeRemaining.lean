import Proofs.M4.NoticeSupplied
import Proofs.M4.ChargeStep

/-! Accounting on an ordinary signature. A failed charge cannot reach
the successful end of the walk. The index of supplied names has at
most one entry per processed pattern. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

variable {r : rewrite.forward.Ordinary} {items : Slice graph.Pattern} {keys seen : Names}
  {m endMeter : budget.Meter} {t : Registry} {count j final : Usize}

def walk (r : rewrite.forward.Ordinary) (items : Slice graph.Pattern)
    (m : budget.Meter) (t : Registry) (count j : Usize) :=
  rewrite.forward.Ordinary.remaining_loop r.first r.end r.names items m t count j

private theorem stops (bad : m.failure ≠ none) (call : walk r items m t count j = .ok (final,endMeter))
    (ok : endMeter.failure = none) : False := by
  rw [walk,rewrite.forward.Ordinary.remaining_loop] at call
  have off : core.option.Option.is_none m.failure = false := by
    cases eq : m.failure with
    | none => contradiction
    | some => rfl
  split at call
  · simp only [off,Bool.false_eq_true,↓reduceIte] at call
    cases Result.ok_injective call
    contradiction
  cases Result.ok_injective call
  contradiction

private theorem reorder (xs : List graph.Pattern) (a : graph.Pattern) (seen keys : Names) :
    keys.countP (pending (xs.filterMap Patterns.capture ++ ((Patterns.capture a).toList ++ seen))) =
      keys.countP (pending ((a::xs).filterMap Patterns.capture ++ seen)) := by
  apply List.countP_congr
  intro k _
  cases h : Patterns.capture a <;> simp [h,pending,or_left_comm]

set_option maxHeartbeats 650000 in
theorem remainingLoop {xs : List graph.Pattern} (unique : keys.Nodup)
    (loaded : Tracks r.names (· ∈ keys)) (prior : Seen t keys seen)
    (size : count.val = keys.countP (pending seen)) (few : t.entries.val.length ≤ j.val)
    (tail : items.val.drop j.val = xs)
    (call : walk r items m t count j = .ok (final,endMeter)) (ok : endMeter.failure = none) :
    final.val = keys.countP (pending (xs.filterMap Patterns.capture ++ seen)) := by
  induction xs generalizing j seen t count m with
  | nil =>
    have done : ¬ j < Slice.len items := by
      simpa [UScalar.lt_equiv] using Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp tail)
    rw [walk,rewrite.forward.Ordinary.remaining_loop,ite_eq_right done] at call
    cases Result.ok_injective call
    simpa using size
  | cons a xs ih =>
    by_cases ready : m.failure = none
    case neg => exact (stops ready call ok).elim
    have read : items.val[j.val]? = some a := by rw [← List.head?_drop,tail]; rfl
    have within := (List.getElem?_eq_some_iff.mp read).choose
    have room := Nat.lt_of_lt_of_le within items.property
    have lt : j < Slice.len items := by simpa [UScalar.lt_equiv] using within
    have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
      simpa using RustM3.add_val j 1#usize (by simp; omega)
    rw [walk,rewrite.forward.Ordinary.remaining_loop,ite_eq_left lt] at call
    simp only [ready,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at call
    obtain ⟨⟨paid,m1⟩,spend,call⟩ := returned call
    cases paid with
    | false =>
      simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,lift,bind_ok] at call
      exact (stops (r := r) (Access.stopped spend) call ok).elim
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,RustM4.fetch,read,bind_ok,lift] at call
      obtain ⟨⟨after,seen1,left⟩,step,call⟩ := returned call
      obtain ⟨⟨added,t'⟩,get,step⟩ := returned step
      obtain ⟨found,number,limit⟩ := supplied unique loaded prior (by omega) size get
      have step' : (m1,t',decremented count added) = (after,seen1,left) := by
        cases added <;> simp only [uncurry_apply_pair,↓reduceIte,Bool.false_eq_true,bind_ok] at step <;>
          exact Result.ok_injective step
      rw [← step'] at call
      rw [← reorder]
      apply ih found number (j := core.num.Usize.saturating_add j 1#usize) (m := m1) (by omega)
      · rw [next,←List.drop_drop,tail]; rfl
      exact call

theorem remaining (unique : keys.Nodup) (loaded : Tracks r.names (· ∈ keys))
    (extent : r.first.val + keys.length = r.end.val)
    (call : rewrite.forward.Ordinary.remaining r items m = .ok (final,endMeter))
    (ok : endMeter.failure = none) :
    final.val = keys.countP (pending (items.val.filterMap Patterns.capture)) := by
  rw [rewrite.forward.Ordinary.remaining] at call
  obtain ⟨t,start,call⟩ := returned call
  simp only [lift,bind_ok] at call
  obtain ⟨fresh,empty⟩ := Tracks.empty start
  have nil : Seen t keys [] := fresh.change (by simp)
  have length : (core.num.Usize.saturating_sub r.end r.first).val =
      keys.countP (pending []) := by
    have eq : pending [] = fun _ => true := by funext; simp [pending]
    simp [eq,RustM3.sub_val,← extent]
  simpa using remainingLoop unique loaded nil length (j := 0#usize) (items := items) (m := m)
    (by simp [empty]) (xs := items.val) (by simp) call ok

end RustM4.Reporting.Forward
