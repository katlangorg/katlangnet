import Proofs.M4.SourceParserFlow
import Proofs.M4.SourceClauseSelect

/-! The parser obligation can be discharged one action at a time.
The two document cases supply the loader with occurrence counts.
Only the clean case also needs all declaring scopes to be reachable. -/

namespace RustM4.Configured

open SourceAdmission.SourceBranches.Expansion

theorem progress_of_actions (examples : Supports) (work : ScheduledRoots)
    (actions : ParserJobs.Actions) (resume : Resumptions) : Completion.SourceProgress := by
  obtain ⟨clean,blocked,live⟩ := actions.documents
  exact progress_of_documents examples work clean blocked live (selections_of_resume resume)

end RustM4.Configured
