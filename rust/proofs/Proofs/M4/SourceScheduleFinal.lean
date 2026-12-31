import Proofs.M4.SourceScheduleBlock
import Proofs.M4.SourceScheduleAccess
import Proofs.M4.SourceScheduleEntry

/-! No assumption that the check or its subsequent recording succeeds.
The remaining storage and algorithm obligations use only eligible states. -/

namespace RustM4.Configured.Schedule

open SourceAdmission.SourceBranches

theorem publication_of_storage (space : AdmissionSpace) (validate : Validators)
    (read : Addresses) : Publication :=
  publication_of_addresses (checks_of_storage space validate) read

theorem roots (actions : Expansion.ParserJobs.Actions) (solve : Resolution)
    (check : Validation) (expose : Classification) (space : AdmissionSpace)
    (validate : Validators) (read : Addresses) : ScheduledRoots :=
  stages (opening actions) solve check expose (publication_of_storage space validate read)

end RustM4.Configured.Schedule
