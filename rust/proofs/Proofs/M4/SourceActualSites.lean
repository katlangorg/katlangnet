import Proofs.M4.SourceTranslatedSites
import Proofs.M4.SourceAcquiredSites
import Proofs.M4.SourcePreludePlacement

/-! The two installation passes for an entry document use different
writers. The declaration pass can install holders. The prelude adds
neither holders nor references to the original holders. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

theorem installs : Installs := by
  intro g h ops p call
  exact source_prelude_placement call

theorem access_from_documents (lookup : Completion.SourceLookup)
    (examples : Access.Placement.Witnesses)
    (data : Expansion.Documents) (live : LiveDeclarations) :
    Completion.AccessConstruction :=
  access lookup examples appends installs data live

end RustM4.SourceAdmission.SourceBranches.Placement
