import Proofs.M4.SourceRewriteWalk
import Proofs.M4.SourceBranchRounds
import Proofs.M4.SourceBranchVisit
import Proofs.M4.SourceDetectedBranches
import Proofs.M4.SignaturePlacement

/-! Follow a particular pending clause from acquisition to the graph
whose bodies are processed in the ordered rewrite. Its summary is read
at its own handle in the settlement on the acquired graph. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

theorem before_rewrite {l : Loaded} (waiting : SourceBranches.Waiting l.program) :
    BeforeRewrite l := by
  intro initial f blank first meter scopes solved layers budget fields map det picked selected charged
    _ init _ _ run _ detect complete i a get flag
  have settled := settled_branches init run
  have chosen : Access.Placement.SelectionFrame.Same det picked :=
    Access.Placement.SelectionFrame.completed _ _ _ _ _ _ _ complete
  have fieldsAt := congrArg (fun xs => xs[i.val]?)
    (chosen.branches.trans (source_detected_branches detect))
  simp only [List.getElem?_map,get,Option.map_some] at fieldsAt
  obtain ⟨prior,read,eq⟩ := Option.map_eq_some_iff.mp fieldsAt.symm
  obtain ⟨kind,pending⟩ := Prod.mk.inj eq
  have branch := waiting i prior read (pending.trans flag)
  exact ⟨kind.symm.trans branch,settled i prior read branch⟩

end RustM4.SourceAdmission
