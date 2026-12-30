import Proofs.M4.RootlessResult
import Proofs.M4.ActiveRequests

/-! Only a real parsed root can lead to selection or a host join.
Separate the no-root progress cases from the ordinary table path.
Retain arbitrary input units and both profiles on each path. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection

def RootArms : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ a,
      with_modules t cap profile ops policy (some table) = .ok a →
      a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true → Admissible a →
      ∀ body r, Clauses.EnteredArm a body r →
        ∃ b, materialization.select a r table = .ok b ∧
          (b.admission = some .Admitted → ∀ changes host, admission.joining.submit a changes = .ok host →
            host.result = .Admitted → ∃ after,
              admission.joining.Submitted.join host b body r.«import» = .ok after)
theorem root_arms : ArmProgress ↔ RootArms := by
  constructor
  · intro arms t cap profile ops policy table fit within a run _
    exact arms t cap profile ops policy table fit within a run
  intro arms t cap profile ops policy table fit within a run passed published ready body r entered
  by_cases nil : a.document.root = none
  · have no := (Idle.no_requests fit run nil body table).1
    have yes := (Clauses.requested_iff run).mpr ⟨passed,entered⟩
    rw [no] at yes
    cases Result.ok_injective yes
  exact arms t cap profile ops policy table fit within a run nil passed published ready body r entered

def WithoutRoot : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d l,
    parser.parse t cap profile = .ok d → d.root = none →
    acquire t d profile ops policy (some table) = .ok l →
    Absent.initialFailure l.program policy = none → ∃ a, complete l = .ok a

def WithRoot : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d,
    parser.parse t cap profile = .ok d → d.root ≠ none →
    ∃ l a, acquire t d profile ops policy (some table) = .ok l ∧ complete l = .ok a

theorem table_progress : WithTable ↔ WithoutRoot ∧ WithRoot := by
  constructor
  · intro all
    constructor
    · intro t cap profile ops policy table fit within d l read _ run _
      obtain ⟨a,ok⟩ := all t cap profile ops policy table fit within
      rw [Route.normal within,read,bind_ok,run,bind_ok] at ok
      exact ⟨a,ok⟩
    intro t cap profile ops policy table fit within d read _
    obtain ⟨a,ok⟩ := all t cap profile ops policy table fit within
    rw [Route.normal within,read,bind_ok] at ok
    obtain ⟨l,run,done⟩ := returned ok
    exact ⟨l,a,run,done⟩
  rintro ⟨idle,active⟩ t cap profile ops policy table fit within
  obtain ⟨d,read,_⟩ := RustM3.source_parser t cap profile
  rw [Route.normal within,read,bind_ok]
  by_cases nil : d.root = none
  · obtain ⟨l,run,quiet⟩ := Idle.load read nil fit policy
    rw [run,bind_ok]
    cases hit : Absent.initialFailure l.program policy with
    | none => exact idle t cap profile ops policy table fit within d l read nil run hit
    | some stop =>
      obtain ⟨z,done,_⟩ := Idle.stopped read fit run quiet hit
      exact ⟨z,done⟩
  obtain ⟨l,a,run,ok⟩ := active t cap profile ops policy table fit within d read nil
  exact ⟨a,by rw [run,bind_ok,ok]⟩

theorem split_progress : Completion.SourceProgress ↔
    Supports ∧ (ActiveSource ∧ WithoutRoot ∧ WithRoot) ∧ RootArms := by
  rw [source_progress,table_progress,root_arms]

end RustM4.Configured
