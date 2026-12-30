import Proofs.M4.RootlessOverlong

/-! No parser root. Derive the whole late history from the
meter test. Restoring the parser sink never depends on which
arm of the meter test fired. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Reporting

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem limited_length (failure : Option budget.Stop) : (limited failure).length ≤ 1 := by
  cases failure with
  | none => simp [limited]
  | some stop => cases stop <;> simp [limited]

theorem counted (read : parser.parse t cap profile = .ok d)
    (nil : d.root = none) (fit : CallerTables.Fits ops inputs)
    (run : acquire t d profile ops policy inputs = .ok l)
    (space : ∀ stop, Absent.initialFailure l.program policy = some stop →
      stop ≠ .Cancelled → d.diagnostics.count.val < Usize.max) {early}
    (raw : RustM3.Retains d.diagnostics early (min cap.val 1000)) :
    ∃ z, complete l = .ok z ∧ z.admission = none ∧
      z.meter.failure = Absent.initialFailure l.program policy ∧
      Summary z.reports early (limited z.meter.failure) (min cap.val 1000) := by
  obtain ⟨entry,again,idle⟩ := load read nil fit policy
  have same := Result.ok_injective (again.symm.trans run)
  subst entry
  obtain ⟨r,new,prior⟩ := Reporting.start _ raw
  have eq := Result.ok_injective (new.symm.trans (notices run idle).1)
  subst r
  obtain ⟨z,done,_,_,_,denied,_,caseAt⟩ := rootless_completion read nil fit run
  have actual : z.meter.failure = Absent.initialFailure l.program policy ∧
      Writes l.initial z.reports (limited z.meter.failure) := by
    cases decision : Absent.initialFailure l.program policy with
    | none =>
      simp only [decision] at caseAt
      exact ⟨caseAt.clear,by rw [caseAt.clear,caseAt.reports];exact .keep rfl⟩
    | some stop =>
      simp only [decision] at caseAt
      refine ⟨caseAt.halt,?_⟩
      rw [caseAt.halt]
      simpa [structural] using caseAt.events
  have room : l.initial.count.val + (limited z.meter.failure).length ≤ Usize.max := by
    rw [prior.total,List.length_nil,Nat.add_zero,← raw.total,actual.1]
    have bound : d.diagnostics.count.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt d.diagnostics.count.hBounds
    cases decision : Absent.initialFailure l.program policy with
    | none => simpa [limited] using bound
    | some stop =>
      by_cases yes : stop = .Cancelled
      · simpa [yes,limited] using bound
      have := space stop decision yes
      have small := limited_length (some stop)
      omega
  exact ⟨z,done,denied,actual.1,by simpa using actual.2.summary prior room⟩

theorem rootless_history (read : parser.parse t cap profile = .ok d)
    (nil : d.root = none) (fit : CallerTables.Fits ops inputs)
    (run : acquire t d profile ops policy inputs = .ok l)
    (space : d.diagnostics.count.val < Usize.max) {early}
    (raw : RustM3.Retains d.diagnostics early (min cap.val 1000)) :
    ∃ z, complete l = .ok z ∧ z.admission = none ∧
      z.meter.failure = Absent.initialFailure l.program policy ∧
      Summary z.reports early (limited z.meter.failure) (min cap.val 1000) :=
  counted read nil fit run (fun _ _ _ => space) raw

end RustM4.Configured.Idle
