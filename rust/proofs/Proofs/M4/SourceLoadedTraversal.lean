import Proofs.M4.SourceLoadedHeads
import Proofs.M4.SourceLoadedCount
import Proofs.M4.SourceRowMount
import Proofs.M4.ScopeInspection

/-! No caller-supplied bound on the number of pattern visits.
Use the actual front of the loader's graph, including reused heads,
then pay for the visits from the admission meter. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Configured.Absent Ownership

variable {l : modules.acquire.Loader} {o : Origin} {g : graph.Graph} {n : reports.Reports}
  {units : List graph.Unit} {tasks : List modules.acquire.Step} {policy : budget.Policy}

theorem Journey.traversal (path : Journey 380 o l g n units tasks)
    (clear : initialFailure g policy = none) : ∃ cost, TraversalSpace g cost := by
  obtain ⟨_,forest⟩ := path.heads
  obtain ⟨cost,heads⟩ := forest.budget clear
  have rows := path.row_bound
  have access := path.access
  have counts := path.distributed
  exact ⟨cost,access.edges,counts,rows.bound clear path.registered.sound counts,
    access.safe.terms,heads⟩

end RustM4.SourceAdmission.SourceBranches
