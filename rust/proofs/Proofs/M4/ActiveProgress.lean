import Proofs.M4.SourceStops
import Proofs.M4.AggregateProgress

/-! Remaining progress obligations. Acquisition without a caller
table is total. Removing an entry-time refusal from the work left
to prove is justified by its actual returned analysis. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def ActiveSource : Prop :=
  ∀ t cap profile ops (policy : budget.Policy), CallerTables.Fits ops none →
    policy.cancel_at ≠ some 0#usize → ∀ d l,
    parser.parse t cap profile = .ok d → acquire t d profile ops policy none = .ok l →
    ¬ Excess l.program policy → ∃ a, complete l = .ok a

def WithTable : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∃ a, with_modules t cap profile ops policy (some table) = .ok a

theorem remaining : Total ↔ ActiveSource ∧ WithTable := by
  constructor
  · intro total
    refine ⟨?_,fun t cap profile ops policy table fit _ => total t cap profile ops policy _ fit⟩
    intro t cap profile ops policy fit _ d l read run _
    obtain ⟨a,ok⟩ := total t cap profile ops policy none fit
    exact ⟨a,by simpa only [with_modules,read,run,bind_ok] using ok⟩
  rintro ⟨active,loaded⟩
  apply regular.mpr
  intro t cap profile ops policy inputs fit within
  cases inputs with
  | some table => exact loaded t cap profile ops policy table fit within
  | none =>
    obtain ⟨d,l,_,read,run,_⟩ := Absent.submission_walk t cap profile fit policy
    cases decision : Absent.initialFailure l.program policy with
    | some stop =>
      obtain ⟨_,z,_,done,_⟩ := Absent.stopped_source read fit run decision
      exact ⟨z,done⟩
    | none =>
      obtain ⟨later,fits⟩ := Absent.clear_iff.mp decision
      obtain ⟨a,ok⟩ := active t cap profile ops policy fit later d l read run fits
      exact ⟨a,by simp [with_modules,read,run,ok]⟩

theorem outstanding : Completion.SourceProgress ↔
    Supports ∧ (ActiveSource ∧ WithTable) ∧ Requests := by
  rw [progress,remaining]

end RustM4.Configured
