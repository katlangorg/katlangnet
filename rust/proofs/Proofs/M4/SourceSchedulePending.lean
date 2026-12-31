import Proofs.M4.SourceScheduleEntered
import Proofs.M4.SourceScheduleDirect
import Proofs.M4.SourceWalkReturns
import Proofs.M4.SourceSettledRewrite
import Proofs.M4.SourceWrittenScope

/-! Clauses can still wait for their modules at the root check. They
are branches since acquisition, so no alias is one of them, and the
walk returns on the actual live state. Failed region charges have
already returned. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Structural ParentGraph SourceAdmission Completion
  Host.Storage Clauses RustM3.Projection

theorem acquired_branches (actions : SourceBranches.Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Input l) {a : Analysis} (pass : passes l = .ok a) (ok : Eligible a) :
    SourceBranches.Waiting l.program := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨_,_,_,_,_,_,d,_,fit,legal,read,_,call,image,_⟩ := input
  obtain ⟨_,_,_,_,_,_,_,doc,_⟩ := image
  have clean : d.diagnostics.errors.val = 0 := by
    rw [←doc,←(Route.retains pass).1]
    exact ok.1
  exact (SourceBranches.on_acquire (SourceBranches.supplied_at_declarations single.single live)
    fit legal read clean call).waiting

theorem waiting (actions : SourceBranches.Expansion.ParserJobs.Actions) : Waiting := by
  intro l input a pass yes id root ns eq g rest space _ d r layout start depth active
    nodes edges s scan seq _ _
  obtain ⟨listed,_,tables⟩ := prepared input pass yes root ns g rfl rest
  have facts : Prepared g id (alloc.vec.Vec.len a.program.nodes) empty_access :=
    ⟨by simp [g,eq],by simp [g,eq],listed.1,rfl,fun _ => tables⟩
  have targets := targets_after_passes pass yes
    (before_rewrite (acquired_branches actions input pass yes))
  obtain ⟨keep,marks,_⟩ :=
    source_listing facts rest layout start depth active nodes edges scan
  apply validate_entered _ ⟨keep,fun _ entry => walk_returns facts rest layout start depth
    active nodes edges space.words targets scan marks entry⟩
  intro clock account
  exact Collection.regions listed.1 tables layout start depth active nodes edges
    scan seq space.parts account

end RustM4.Configured.Schedule
