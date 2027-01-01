import Proofs.M4.SourceSheetExposureBudget

/-! Exact metering of unit charges under the ordinary policy.
The counters saturate at their own limits. Stopping one walk cannot
be repaired by a later operation. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

structure Effect (m t : budget.Meter) (w r : Nat) : Prop where
  cancel : t.cancel_at = none
  time : t.max_work = m.max_work
  reads : t.max_reads = m.max_reads
  work : t.work.val = min m.max_work.val (m.work.val + w)
  count : t.reads.val = min m.max_reads.val (m.reads.val + r)
  clear : t.failure = none ↔ m.failure = none ∧ m.work.val + w ≤ m.max_work.val ∧
    m.reads.val + r ≤ m.max_reads.val
  sticky : m.failure ≠ none → t.failure = m.failure
  reason : m.failure = none → t.failure ≠ none →
    (t.failure = some (.Work m.max_work) ∧ m.max_work.val < m.work.val + w) ∨
    (t.failure = some (.Reads m.max_reads) ∧ m.max_reads.val < m.reads.val + r)

variable {m t u : budget.Meter} {w r i j : Nat}

theorem Effect.within (h : Effect m t w r) : Within t :=
  ⟨h.cancel,by rw [h.time,h.work]; exact min_le_left _ _,
    by rw [h.reads,h.count]; exact min_le_left _ _⟩

theorem Effect.trans (h : Effect m t w r) (k : Effect t u i j) : Effect m u (w+i) (r+j) := by
  refine ⟨k.cancel,k.time.trans h.time,k.reads.trans h.reads,?_,?_,?_,?_,?_⟩
  · rw [k.work,h.work,h.time]; omega
  · rw [k.count,h.count,h.reads]; omega
  · rw [k.clear,h.clear,h.work,h.count,h.time,h.reads]
    constructor
    · rintro ⟨⟨ok,_,_⟩,_,_⟩; exact ⟨ok,by omega,by omega⟩
    · rintro ⟨ok,_,_⟩; exact ⟨⟨ok,by omega,by omega⟩,by omega,by omega⟩
  · intro prior
    exact (k.sticky ((h.sticky prior).symm ▸ prior)).trans (h.sticky prior)
  · intro before stopped
    by_cases clear : t.failure = none
    · have why := k.reason clear stopped
      rw [h.time,h.reads,h.work,h.count] at why
      rcases why with ⟨eq,_⟩|⟨eq,_⟩
      · exact .inl ⟨eq,by omega⟩
      · exact .inr ⟨eq,by omega⟩
    rw [k.sticky clear]
    rcases h.reason before clear with ⟨eq,_⟩|⟨eq,_⟩
    · exact .inl ⟨eq,by omega⟩
    · exact .inr ⟨eq,by omega⟩

private theorem next {x cap : Usize} (h : ¬ 1#usize > core.num.Usize.saturating_sub cap x) :
    (core.num.Usize.saturating_add x 1#usize).val = x.val + 1 ∧ x.val + 1 ≤ cap.val := by
  have large : cap.val ≤ Usize.max := by scalar_tac
  simp [UScalar.lt_equiv,RustM3.sub_val] at h
  simp [Structural.saturated]
  omega

private theorem full {x cap : Usize} (before : x.val ≤ cap.val)
    (h : 1#usize > core.num.Usize.saturating_sub cap x) : x.val = cap.val := by
  simp [UScalar.lt_equiv,RustM3.sub_val] at h
  omega

private theorem spent {b} (h : Within m) (run : budget.Meter.spend m 1#usize = .ok (b,t)) :
    Effect m t 1 0 := by
  have reads := h.reads
  simp only [budget.Meter.spend,lift,bind_ok,h.cancel] at run
  split at run
  next over =>
    have eq := full h.time over
    cases old : m.failure <;>
      simp [budget.Meter.stop,core.option.Option.is_none,old] at run <;>
      obtain ⟨_,rfl⟩ := run <;> constructor <;> simp [h.cancel,old,eq,reads]
  next ok =>
    obtain ⟨sum,low⟩ := next ok
    rw [bind_ok] at run
    cases Result.ok_injective run
    constructor <;> simp [sum,low,reads]
    exact fun yes no => (no yes).elim

private theorem consulted {b} (h : Within m) (run : budget.Meter.read m 1#usize = .ok (b,t)) :
    Effect m t 0 1 := by
  have time := h.time
  simp only [budget.Meter.read,lift,bind_ok] at run
  split at run
  next over =>
    have eq := full h.reads over
    cases old : m.failure <;>
      simp [budget.Meter.stop,core.option.Option.is_none,old] at run <;>
      obtain ⟨_,rfl⟩ := run <;> constructor <;> simp [h.cancel,old,eq,time]
  next ok =>
    obtain ⟨sum,low⟩ := next ok
    rw [bind_ok] at run
    cases Result.ok_injective run
    constructor <;> simp [h.cancel,sum,low,time]
    exact fun yes no => (no yes).elim

theorem Units.effect (actual : Units m t w r) (h : Within m) : Effect m t w r := by
  induction actual with
  | zero =>
    constructor <;> simp [h.cancel,h.time,h.reads]
    exact fun yes no => (no yes).elim
  | debit run => exact spent h run
  | lookup run => exact consulted h run
  | trans _ _ left right => exact (left h).trans (right (left h).within)

theorem Pays.reserve (h : Pays m t w r) (i j) (room : Room m (w+i) (r+j)) : Room t i j := by
  obtain ⟨x,y,hx,hy,actual⟩ := h
  have small := room.less (Nat.zero_le _) (Nat.zero_le _)
  have bill := actual.effect ⟨room.cancel,small.time,small.reads⟩
  have max₁ := room.time
  have max₂ := room.reads
  refine ⟨bill.clear.mpr ⟨room.clear,by omega,by omega⟩,?_,?_,bill.cancel⟩
  · rw [bill.work,bill.time]; omega
  · rw [bill.count,bill.reads]; omega

theorem Pays.finish (h : Pays m t w r) (room : Room m w r) : t.failure = none :=
  (h.reserve 0 0 room).clear

end RustM4.Sheet.SourceSheetExposure
