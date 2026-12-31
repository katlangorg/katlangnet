import Proofs.M4.SourceReachedSettlementLoop
import Proofs.M4.ActiveEntry

/-! The work limit of an opening. It follows from the counts of the graph
that the meter admitted, so on a 64 bit target it leaves room for every wait
that nobody pays for. On a 32 bit target the limit can fill the counter. -/

namespace RustM4.Configured.SourceReachedSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {m t : budget.Meter} {n : Usize} {b : Bool}

private theorem divided (x y : Usize) {q : Usize} (some_ : y.val ≠ 0) (run : x / y = .ok q) :
    q.val = x.val / y.val := by
  obtain ⟨z,h,eq⟩ := RustBinder.total (Usize.div_spec x (y := y) some_)
  cases Result.ok_injective (h.symm.trans run)
  exact eq

/-- A clean sized meter grants a bounded amount of work. -/
theorem sized_work {z : budget.Size} {p : budget.Policy}
    (run : budget.Meter.sized z p = .ok m) (clean : m.failure = none) :
    m.max_work.val ≤ 171798708224 := by
  rw [budget.Meter.sized] at run
  obtain ⟨bytes,least,run⟩ := returned run
  have most : budget.MAX_BYTES.val = 1073741824 := by simp [budget.MAX_BYTES]
  have cap : bytes.val ≤ 1073741824 := by
    rw [budget.min] at least
    split at least <;> cases Result.ok_injective least
    · next less => exact (show p.envelope.val < budget.MAX_BYTES.val from less).le.trans most.le
    · exact most.le
  obtain ⟨size,sum,run⟩ := returned run
  cases Result.ok_injective sum
  obtain ⟨⟨o,failure⟩,guard,run⟩ := returned run
  obtain ⟨i,grow,run⟩ := returned run
  obtain ⟨i1,more,run⟩ := returned run
  cases Result.ok_injective more
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  dsimp only at clean ⊢
  subst clean
  have checked : (do
      let i ← bytes / 32#usize
      if z.nodes > i then .ok (some budget.Stop.Source) else do
        let i1 ← bytes / 8#usize
        if z.edges > i1 then .ok (some budget.Stop.Source) else .ok none) =
          (.ok none : Result (Option budget.Stop)) →
      z.nodes.val ≤ bytes.val / 32 ∧ z.edges.val ≤ bytes.val / 8 := by
    intro inner
    obtain ⟨p,one,inner⟩ := returned inner
    have left := divided _ _ (by simp) one
    rw [show (32#usize : Usize).val = 32 from rfl] at left
    split at inner
    · simp at inner
    next low =>
    obtain ⟨q,two,inner⟩ := returned inner
    have right := divided _ _ (by simp) two
    rw [show (8#usize : Usize).val = 8 from rfl] at right
    split at inner
    · simp at inner
    next small =>
    have low : ¬ z.nodes.val > p.val := low
    have small : ¬ z.edges.val > q.val := small
    omega
  have few : z.nodes.val ≤ bytes.val / 32 ∧ z.edges.val ≤ bytes.val / 8 := by
    cases cancel : p.cancel_at with
    | none =>
      rw [cancel] at guard
      obtain ⟨j,div_,guard⟩ := returned guard
      obtain ⟨o1,inner,guard⟩ := returned guard
      cases Result.ok_injective guard
      exact checked (by rw [div_,bind_ok]; exact inner)
    | some c =>
      rw [cancel] at guard
      obtain ⟨o1,inner,guard⟩ := returned guard
      cases Result.ok_injective guard
      split at inner
      · simp at inner
      exact checked inner
  obtain ⟨j,again,eq⟩ := HostRules.Cost.scaled
    (core.num.Usize.saturating_add z.nodes z.edges) 1024#usize
  cases Result.ok_injective (again.symm.trans grow)
  have one := Structural.saturated z.nodes z.edges
  have two := Structural.saturated i 16384#usize
  rw [show (1024#usize : Usize).val = 1024 from rfl] at eq
  rw [show (16384#usize : Usize).val = 16384 from rfl] at two
  omega

/-- The work limit of a clean opening. -/
theorem opened_work {l : Loaded} {a : Analysis} {old root}
    (run : katlang_kernel.begin l = .ok (a,old,root)) (clean : a.meter.failure = none) :
    a.meter.max_work.val ≤ 171798708224 := by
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
    · obtain ⟨_,again,_,dead⟩ := finishes (Agreed.halt_runs m budget.Stop.Cancelled)
      cases Result.ok_injective (again.symm.trans stop)
      exact absurd clean dead
    · exact (Result.ok_injective stop).symm
  subst kept
  rw [budget.Meter.new] at made
  obtain ⟨_,_,made⟩ := returned made
  exact sized_work made clean

theorem recorded_work (run : budget.Meter.record m n = .ok (b,t)) : t.max_work = m.max_work := by
  rw [budget.Meter.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,step,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨_,rfl⟩ := last
  split at step
  · obtain ⟨_,again,more,_⟩ := finishes (Agreed.halt_runs m (budget.Stop.Entries m.max_entries))
    cases Result.ok_injective (again.symm.trans step)
    exact more.cap
  obtain ⟨_,_,step⟩ := returned step
  cases Result.ok_injective step
  rfl

theorem allocated_work (run : budget.Meter.allocate m n = .ok (b,t)) :
    t.max_work = m.max_work := by
  rw [budget.Meter.allocate] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,step,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨_,rfl⟩ := last
  split at step
  · obtain ⟨_,again,more,_⟩ := finishes (Agreed.halt_runs m (budget.Stop.Storage m.max_storage))
    cases Result.ok_injective (again.symm.trans step)
    exact more.cap
  obtain ⟨_,_,step⟩ := returned step
  cases Result.ok_injective step
  rfl

/-- A limit below the end of the counter leaves the room, whatever was spent. -/
theorem free_spare {g : graph.Graph} {z : scope.Scopes}
    (free : m.max_work.val + 4194609 ≤ Usize.max)
    (opens : ∀ i ∈ z.order.val, targets g i ≤ 4194305)
    (few : z.order.val.length ≤ 2097152) : Spare g z m := by
  have low : rest m ≤ m.max_work.val := Nat.sub_le _ _
  refine ⟨fun i hit => ?_,?_,?_⟩
  · exact (Nat.add_le_add low (Nat.add_le_add_right (opens i hit) (302+2))).trans
      (by simpa using free)
  · exact (Nat.add_le_add low ((Nat.mul_le_mul_left 2 few).trans (by norm_num))).trans free
  · exact low.trans_lt ((Nat.lt_add_of_pos_right (by norm_num)).trans_le free)

/-- On a 64 bit target every opening has a limit far below that end. -/
theorem wide_limit (wide : Usize.max ≠ 4294967295) (limit : m.max_work.val ≤ 171798708224) :
    m.max_work.val + 4194609 ≤ Usize.max := by
  have big : 171807096832 < Usize.max := by
    rcases Usize.bounds_eq with eq | eq
    · exact absurd (by rw [eq]; simp [U32.max,U32.numBits]) wide
    · rw [eq]
      simp [U64.max,U64.numBits]
  exact (Nat.add_le_add_right limit _).trans (le_trans (by norm_num) big.le)

end RustM4.Configured.SourceReachedSettlement
