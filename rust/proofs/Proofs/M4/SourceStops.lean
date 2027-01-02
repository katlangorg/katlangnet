import Proofs.M4.CancelledSource
import Proofs.M4.SourceEnvelope

/-! Initial source verdict on the acquired graph, for every
diagnostic capacity and both reader profiles. The size comparison
uses the configured byte envelope, with cancellation checked first. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}

def initialFailure (g : graph.Graph) (p : budget.Policy) : Option budget.Stop :=
  rootStop g p false

theorem clear_iff {g} : initialFailure g policy = none ↔
    policy.cancel_at ≠ some 0#usize ∧ ¬ Excess g policy ∧ SourceGraphRoom.Fits g policy := by
  simp only [initialFailure,root_clear,true_and]

theorem clear_limits {g} (h : initialFailure g policy = none) :
    policy.cancel_at ≠ some 0#usize ∧ ¬ Excess g policy :=
  ⟨(clear_iff.mp h).1,(clear_iff.mp h).2.1⟩

theorem stopped_source (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (run : acquire t d profile ops policy none = .ok l)
    {stop} (hit : initialFailure l.program policy = some stop) :
    ∃ reason z, preflight.source l.program l.root l.modules.enabled = .ok reason ∧
      with_modules t cap profile ops policy none = .ok z ∧
      RustM3.Spec RustM3.Grammar.language t cap profile z.document ∧
      Halted l reason stop z := by
  obtain ⟨clock,why,ready⟩ := prepare read fit run
  have terminal : clock.failure = some stop := (source_initial_stop ready.start).trans hit
  have idle := ready.withheld (.inr (.inr (by simp [terminal])))
  have image := no_table_image read fit run
  obtain ⟨z,pass,proof⟩ := stopped_completion (Idle.acquired_catalogue image)
    idle ready terminal (available read fit run).readable
  obtain ⟨_,other,spec⟩ := RustM3.source_parser t cap profile
  cases Result.ok_injective (other.symm.trans read)
  refine ⟨why,z,ready.measured,?_,?_,proof⟩
  · simp [with_modules,read,run,pass]
  rw [proof.written,Route.written run]
  exact spec

theorem source_limit (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (later : policy.cancel_at ≠ some 0#usize) :
    ∃ d l, parser.parse t cap profile = .ok d ∧ acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧
      (Excess l.program policy → ∃ reason z,
        preflight.source l.program l.root l.modules.enabled = .ok reason ∧
        with_modules t cap profile ops policy none = .ok z ∧
        RustM3.Spec RustM3.Grammar.language t cap profile z.document ∧
        Halted l reason .Source z) := by
  obtain ⟨d,l,_,read,run,ok,_⟩ := submission_walk t cap profile fit policy
  exact ⟨d,l,read,run,ok,fun large =>
    stopped_source read fit run (by simp [initialFailure,rootStop,later,large])⟩

end RustM4.Configured.Absent
