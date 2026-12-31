import Proofs.M4.SourceArmViews
import Proofs.M4.SourceClauseBegin
import Proofs.M4.SourceClauseTail

/-! Initial selection needs no proof for replaying a refusal. Every
request at this boundary is fresh, and even cancellation at entry
returns a sink. The operations that follow the snapshot still have
to return on the copied graph. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection Clauses SourceAdmission
  SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion

def Resumptions : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ a,
      with_modules t cap profile ops policy (some table) = .ok a →
      a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
      Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
        ∀ b, materialization.begin a r = .ok b →
          Origin a.document i b → b.program = a.program → b.modules = a.modules →
          b.deferred = a.deferred → b.facts = a.facts →
          Reporting.Summary b.reports [] [] a.document.diagnostics.capacity.val →
          Ownership.Aligned b.reports.imports → b.reports.imports.entries.val.length ≤ 4 →
            Resume (fun z => Views a z i) r table b

theorem selections_of_resume (resume : Resumptions) : Selections := by
  intro t cap profile ops policy table fit legal a run root admitted published eligible i r entered
  obtain ⟨unused,address⟩ := entered.untried run
  obtain ⟨b,call,orig,program,modules,deferred,facts,sink,aligned,small⟩ := source_clause_begin a r
  rw [address] at orig
  exact resume_selection call unused (resume _ _ _ _ _ _ fit legal _ run root admitted published
    eligible i r entered address unused b call orig program modules deferred facts sink aligned small)

theorem progress_of_resume (examples : Supports) (work : ScheduledRoots)
    (raw : ∀ t cap profile d, parser.parse t cap profile = .ok d →
      ∀ b, d.root = some b → Incoming.LiveUses d b)
    (live : LiveDeclarations)
    (resume : Resumptions) : Completion.SourceProgress :=
  progress_of_views examples work raw live (selections_of_resume resume)

end RustM4.Configured
