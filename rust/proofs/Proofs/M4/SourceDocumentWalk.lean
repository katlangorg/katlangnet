import Proofs.M4.SourceChildRegions
import Proofs.M4.SourcePreludeHolder

/-! Native declarations are not holders. The remaining questions
concern the edges and storage of a parsed document, before any
child in that document is fetched. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

theorem native_excluded : NativeExcluded := by
  intro g h ops p call
  exact source_prelude_holder call

theorem document_walk (price : SlotPrice) (charge : AppendCharge)
    (access : AppendAccess) (paths : DocumentPaths) (owners : DocumentOwners) :
    WalkPlan 380 :=
  walk_from_documents (separate_root paths) owners native_excluded
    (child_regions price charge access paths)

end RustM4.SourceAdmission.SourceBranches
