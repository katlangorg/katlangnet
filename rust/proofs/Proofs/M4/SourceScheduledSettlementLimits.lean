import Proofs.M4.HostMeasure
import Proofs.M4.SourceScheduledSettlementState

/-! The first storage request bounds every visit. The meter of an opening
has at most 16 MiB of table entries, so the request for the queue leaves at
most four million recorded expressions. The checked size of the program
bounds the rows of opened names in the same way. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership HostRules

variable {g : graph.Graph} {s : scope.Scopes} {d : Nat} {i : graph.Instance}

private theorem divided (x y : Usize) {q : Usize} (some_ : y.val ≠ 0) (run : x / y = .ok q) :
    q.val = x.val / y.val := by
  obtain ⟨z,h,eq⟩ := RustBinder.total (Usize.div_spec x (y := y) some_)
  cases Result.ok_injective (h.symm.trans run)
  exact eq

/-- The limits that a sized meter carries. -/
theorem sized_limits {z : budget.Size} {p : budget.Policy} {m : budget.Meter}
    (run : budget.Meter.sized z p = .ok m) :
    m.max_storage.val ≤ 16777216 ∧ m.storage.val = 0 ∧
      (m.failure = none → z.edges.val ≤ 134217728) := by
  rw [budget.Meter.sized] at run
  obtain ⟨bytes,least,run⟩ := returned run
  have most : budget.MAX_BYTES.val = 1073741824 := by simp [budget.MAX_BYTES]
  have cap : bytes.val ≤ 1073741824 := by
    rw [budget.min] at least
    split at least <;> cases Result.ok_injective least
    · next less => exact (show p.envelope.val < budget.MAX_BYTES.val from less).le.trans most.le
    · exact most.le
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨o,failure⟩,guard,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨top,part,run⟩ := returned run
  cases Result.ok_injective run
  have last := divided _ _ (by simp) part
  rw [show (64#usize : Usize).val = 64 from rfl] at last
  have checked : ∀ {i : Usize}, (if z.nodes > i then .ok (some budget.Stop.Source) else do
      let i1 ← bytes / 8#usize
      if z.edges > i1 then .ok (some budget.Stop.Source) else .ok none) =
        (.ok none : Result (Option budget.Stop)) → z.edges.val ≤ bytes.val / 8 := by
    intro i inner
    split at inner
    · simp at inner
    obtain ⟨q,split_,inner⟩ := returned inner
    have eq := divided _ _ (by simp) split_
    rw [show (8#usize : Usize).val = 8 from rfl] at eq
    split at inner
    · simp at inner
    · next small =>
      have : ¬ z.edges.val > q.val := small
      omega
  refine ⟨by dsimp only; omega,rfl,fun clean => ?_⟩
  dsimp only at clean
  subst clean
  have small : z.edges.val ≤ bytes.val / 8 := by
    cases cancel : p.cancel_at with
    | none =>
      rw [cancel] at guard
      obtain ⟨_,_,guard⟩ := returned guard
      obtain ⟨o1,inner,guard⟩ := returned guard
      cases Result.ok_injective guard
      exact checked inner
    | some c =>
      rw [cancel] at guard
      obtain ⟨o1,inner,guard⟩ := returned guard
      cases Result.ok_injective guard
      split at inner
      · simp at inner
      obtain ⟨_,_,inner⟩ := returned inner
      exact checked inner
  omega

/-- A rejected request leaves a failure, so a granted one was in bounds. -/
theorem stopped {m u : budget.Meter} {why : budget.Stop}
    (run : budget.Meter.stop m why = .ok u) : u.failure ≠ none ∧ u.max_storage = m.max_storage := by
  rw [budget.Meter.stop] at run
  cases failed : m.failure <;> simp [failed] at run <;> subst run <;> simp [failed]

theorem recorded {m u : budget.Meter} {n : Usize}
    (run : budget.Meter.record m n = .ok (true,u)) :
    m.failure = none ∧ u.failure = none ∧ u.max_storage = m.max_storage ∧
      u.storage = m.storage := by
  rw [budget.Meter.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,step,run⟩ := returned run
  have clean : v.failure = none := by
    cases failed : v.failure <;> simp [failed] at run ⊢
  have same : v = u := by
    cases failed : v.failure <;> simp [failed] at run ⊢; exact run
  subst same
  split at step
  · exact ((stopped step).1 clean).elim
  obtain ⟨_,_,step⟩ := returned step
  cases Result.ok_injective step
  exact ⟨clean,clean,rfl,rfl⟩

theorem allocated {m u : budget.Meter} {n : Usize}
    (run : budget.Meter.allocate m n = .ok (true,u)) :
    m.failure = none ∧ u.failure = none ∧ u.max_storage = m.max_storage ∧
      n.val ≤ m.max_storage.val - m.storage.val := by
  rw [budget.Meter.allocate] at run
  obtain ⟨free,sub,run⟩ := returned run
  obtain ⟨v,step,run⟩ := returned run
  have clean : v.failure = none := by
    cases failed : v.failure <;> simp [failed] at run ⊢
  have same : v = u := by
    cases failed : v.failure <;> simp [failed] at run ⊢; exact run
  subst same
  split at step
  · exact ((stopped step).1 clean).elim
  next small =>
  obtain ⟨_,_,step⟩ := returned step
  cases Result.ok_injective step
  cases Result.ok_injective sub
  refine ⟨clean,clean,rfl,?_⟩
  have : ¬ n.val > (core.num.Usize.saturating_sub m.max_storage m.storage).val := small
  rw [RustM3.sub_val] at this
  omega

/-- The meter of an opening measures the opened program. -/
theorem opened_meter {l a old root} (run : katlang_kernel.begin l = .ok (a,old,root))
    (clean : a.meter.failure = none) :
    a.meter.max_storage.val ≤ 16777216 ∧ a.meter.storage.val = 0 ∧
      linkUnits l.program ≤ 134217728 := by
  rw [katlang_kernel.begin] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨m,made,run⟩ := returned run
  obtain ⟨m1,stop,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨m2,_⟩,pick,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  dsimp only at clean ⊢
  have same : m2 = m1 := by
    split at pick
    · cases Result.ok_injective pick; rfl
    obtain ⟨_,_,pick⟩ := returned pick
    cases Result.ok_injective pick
    rfl
  subst same
  have kept : m2 = m := by
    split at stop
    · exact ((stopped stop).1 clean).elim
    · exact (Result.ok_injective stop).symm
  subst kept
  rw [budget.Meter.new] at made
  obtain ⟨z,size,made⟩ := returned made
  obtain ⟨z',size',_,edges⟩ := Cost.measure l.program
  cases Result.ok_injective (size.symm.trans size')
  obtain ⟨top,zero,few⟩ := sized_limits made
  have := few clean
  have : 134217728 < Usize.max := by scalar_tac
  exact ⟨top,zero,by omega⟩

end RustM4.Configured.SourceScheduledSettlement
