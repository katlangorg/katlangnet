import Proofs.M4.SourceAcquiredSites

/-! Combine document placement and prelude installation for the
access obligation. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

theorem access_from_documents (lookup : Completion.SourceLookup)
    (examples : Access.Placement.Witnesses)
    (data : Expansion.Documents) (live : LiveDeclarations) :
    Completion.AccessConstruction :=
  access lookup examples appends installs data live

end RustM4.SourceAdmission.SourceBranches.Placement
