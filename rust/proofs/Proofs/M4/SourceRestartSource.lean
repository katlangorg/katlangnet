import Proofs.M4.SourceRestartOrigin
import Proofs.M4.ResolutionPlacement

/-! The cache used during selected loading is justified by the
original run. Publication changes the published bit. The source
and splice records and the interned names remain the same. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported

theorem OneDocument.published_registry (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table policy a v} (fit : CallerTables.Fits ops (some table))
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v) : PriorRegistry table a.modules a.program.names := by
  have within : ¬Loading.Over t (some table) := by
    intro over
    have early := (Route.refused_root call over).stopped
    rw [verdict] at early
    contradiction
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,pub,root,_,_,_,checked⟩ :=
    Access.source_entry call verdict
  obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
  have clean : a.document.diagnostics.errors.val = 0 := by rw [same]; exact ok.1
  have history := one.prior_registry live fit within (Route.entry call within).1 clean load
  have sources := (Route.retains pass).2.2.1
  have names : a.program.names = l.program.names := by
    rw [(Access.admission_gate checked).2.1]
    exact (Access.Placement.checked pass ok).names
  apply history.move
  · rw [same]
    exact congrArg (·.sources) sources
  · rw [same]
    exact congrArg (·.splices) sources
  rw [names]
  exact .refl _

end RustM4.SourceAdmission.SourceBranches
