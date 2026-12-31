import Proofs.M4.SourceArmOrigins
import Proofs.M4.SourceBlockOrigins
import Proofs.M4.SourceGeneratedHolders
import Proofs.M4.SourceHolderLoad
import Proofs.M4.SourceMemberOrigins

/-! Classify the references written by a declaration pass separately.
For arms the class is determined by the translated clause body, even
when several arms were appended to the same slot. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

theorem appends : Appends := by
  intro g h unit t d cap profile read index fit call
  exact ⟨source_member_origins read index fit call,
    ⟨source_arm_origins read index fit call,source_block_origins read index fit call⟩,
    source_generated_holders index fit call⟩

end RustM4.SourceAdmission.SourceBranches.Placement
