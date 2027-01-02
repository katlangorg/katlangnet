import Proofs.M4.SourceScheduleOpening
import Proofs.M4.SourceScheduleSaves
import Proofs.M4.SourceParserApply

/-! Combine the opening and subsequent stages with the separate
resumption obligation for clauses. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

theorem progress (actions : Expansion.ParserJobs.Actions) (solve : Resolution)
    (check : Validation) (expose : Classification) (root : Checks) (storage : Tables)
    (examples : Supports) (resume : Resumptions) : Completion.SourceProgress :=
  progress_of_actions examples
    (stages (opening actions) solve check expose (publication_of_tables root storage))
    actions resume

end RustM4.Configured.Schedule
