import Proofs.M4.SourceChoosingState

/-! The four charges of a meter always return. Limits stay, counters only
grow, and a failure stays. A paid charge fits under its limit. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement

/-- A later state of the same meter. -/
structure Later (m t : budget.Meter) : Prop where
  max_work : t.max_work = m.max_work
  max_reads : t.max_reads = m.max_reads
  max_entries : t.max_entries = m.max_entries
  max_storage : t.max_storage = m.max_storage
  work : m.work.val ≤ t.work.val
  reads : m.reads.val ≤ t.reads.val
  entries : m.entries.val ≤ t.entries.val
  storage : m.storage.val ≤ t.storage.val
  clean : t.failure = none → m.failure = none

theorem Later.refl (m : budget.Meter) : Later m m :=
  ⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,id⟩

theorem Later.trans {m t u : budget.Meter} (a : Later m t) (b : Later t u) : Later m u :=
  ⟨b.max_work.trans a.max_work,b.max_reads.trans a.max_reads,b.max_entries.trans a.max_entries,
    b.max_storage.trans a.max_storage,a.work.trans b.work,a.reads.trans b.reads,
    a.entries.trans b.entries,a.storage.trans b.storage,fun h => a.clean (b.clean h)⟩

private theorem stop_runs (m : budget.Meter) (r : budget.Stop) :
    budget.Meter.stop m r ⦃ t => Later m t ∧ t.failure ≠ none ⦄ := by
  unfold budget.Meter.stop
  cases h : m.failure with
  | none =>
    exact returns (x := {m with failure := some r}) (by simp)
      ⟨⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,fun e => by simp at e⟩,by simp⟩
  | some x => exact returns (x := m) (by simp) ⟨.refl m,by simp [h]⟩

/-- A sum under a limit is exact. -/
private theorem adds {a b c : Usize} (h : ¬b > core.num.Usize.saturating_sub c a) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val ∧
      (b.val ≠ 0 → a.val + b.val ≤ c.val) := by
  have fits : b.val ≤ c.val - a.val := by simpa [UScalar.lt_equiv,RustM3.sub_val] using h
  have top := Nat.le_sub_one_of_lt c.hBounds
  have mine := Nat.le_sub_one_of_lt a.hBounds
  refine ⟨RustM3.add_val _ _ ?_,by omega⟩
  simp only [Usize.max,Usize.numBits]
  omega

/-- The answer of a charge says whether the meter is clean. -/
private theorem answers (o : Option budget.Stop) :
    (core.option.Option.is_none o = true → o = none) ∧ (core.option.Option.is_none o = false → o ≠ none) := by
  cases o <;> simp

theorem allocate_runs (m : budget.Meter) (n : Usize) :
    budget.Meter.allocate m n ⦃ b t => Later m t ∧ (b = true → t.failure = none ∧
      t.storage.val = m.storage.val + n.val ∧ (n.val ≠ 0 → t.storage.val ≤ m.max_storage.val)) ∧
      (b = false → t.failure ≠ none) ⦄ := by
  simp only [budget.Meter.allocate,lift,bind_ok]
  split
  · step with stop_runs as ⟨t,later,failed⟩
    exact ⟨later,fun h => absurd ((answers _).1 h) failed,fun _ => failed⟩
  · rename_i h
    obtain ⟨sum,low⟩ := adds h
    rw [bind_ok]
    refine returns (x := (core.option.Option.is_none m.failure,
      {m with storage := core.num.Usize.saturating_add m.storage n})) rfl ?_
    exact ⟨⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl,le_rfl,by simp [sum],id⟩,
      fun h => ⟨(answers _).1 h,sum,fun ne => sum ▸ low ne⟩,(answers _).2⟩

theorem read_runs (m : budget.Meter) (n : Usize) :
    budget.Meter.read m n ⦃ b t => Later m t ∧ (b = true → t.failure = none ∧
      t.reads.val = m.reads.val + n.val ∧ (n.val ≠ 0 → t.reads.val ≤ m.max_reads.val)) ∧
      (b = false → t.failure ≠ none) ⦄ := by
  simp only [budget.Meter.read,lift,bind_ok]
  split
  · step with stop_runs as ⟨t,later,failed⟩
    exact ⟨later,fun h => absurd ((answers _).1 h) failed,fun _ => failed⟩
  · rename_i h
    obtain ⟨sum,low⟩ := adds h
    rw [bind_ok]
    refine returns (x := (core.option.Option.is_none m.failure,
      {m with reads := core.num.Usize.saturating_add m.reads n})) rfl ?_
    exact ⟨⟨rfl,rfl,rfl,rfl,le_rfl,by simp [sum],le_rfl,le_rfl,id⟩,
      fun h => ⟨(answers _).1 h,sum,fun ne => sum ▸ low ne⟩,(answers _).2⟩

theorem record_runs (m : budget.Meter) (n : Usize) :
    budget.Meter.record m n ⦃ b t => Later m t ∧ (b = true → t.failure = none ∧
      t.entries.val = m.entries.val + n.val ∧ (n.val ≠ 0 → t.entries.val ≤ m.max_entries.val)) ∧
      (b = false → t.failure ≠ none) ⦄ := by
  simp only [budget.Meter.record,lift,bind_ok]
  split
  · step with stop_runs as ⟨t,later,failed⟩
    exact ⟨later,fun h => absurd ((answers _).1 h) failed,fun _ => failed⟩
  · rename_i h
    obtain ⟨sum,low⟩ := adds h
    rw [bind_ok]
    refine returns (x := (core.option.Option.is_none m.failure,
      {m with entries := core.num.Usize.saturating_add m.entries n})) rfl ?_
    exact ⟨⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl,by simp [sum],le_rfl,id⟩,
      fun h => ⟨(answers _).1 h,sum,fun ne => sum ▸ low ne⟩,(answers _).2⟩

theorem spend_runs (m : budget.Meter) (n : Usize) :
    budget.Meter.spend m n ⦃ b t => Later m t ∧ (b = true → t.failure = none ∧
      t.work.val = m.work.val + n.val ∧ (n.val ≠ 0 → t.work.val ≤ m.max_work.val)) ∧
      (b = false → t.failure ≠ none) ⦄ := by
  simp only [budget.Meter.spend,lift,bind_ok]
  split
  · step with stop_runs as ⟨t,later,failed⟩
    exact ⟨later,fun h => absurd ((answers _).1 h) failed,fun _ => failed⟩
  · rename_i h
    obtain ⟨sum,low⟩ := adds h
    have grown : Later m {m with work := core.num.Usize.saturating_add m.work n} :=
      ⟨rfl,rfl,rfl,rfl,by simp [sum],le_rfl,le_rfl,le_rfl,id⟩
    have paid : WP.spec (Result.ok (core.option.Option.is_none m.failure,
        {m with work := core.num.Usize.saturating_add m.work n})) (fun (b,t) => Later m t ∧
        (b = true → t.failure = none ∧ t.work.val = m.work.val + n.val ∧
          (n.val ≠ 0 → t.work.val ≤ m.max_work.val)) ∧ (b = false → t.failure ≠ none)) :=
      returns rfl ⟨grown,fun h => ⟨(answers _).1 h,sum,fun ne => sum ▸ low ne⟩,(answers _).2⟩
    split
    · rw [bind_ok]
      exact paid
    · split
      · step with stop_runs as ⟨t,later,failed⟩
        exact ⟨grown.trans later,fun h => absurd ((answers _).1 h) failed,fun _ => failed⟩
      · rw [bind_ok]
        exact paid

theorem scale_runs (a b : Usize) : budget.scale a b ⦃ _n => True ⦄ := by
  unfold budget.scale
  simp only [lift,bind_ok]
  split <;> exact returns rfl trivial

attribute [scoped step] allocate_runs read_runs record_runs spend_runs scale_runs

end RustM4.Configured.SourceChoosing
