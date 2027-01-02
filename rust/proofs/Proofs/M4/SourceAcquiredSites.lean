import Proofs.M4.SourceDocumentSites
import Proofs.M4.AccessByLookup

/-! Use the deconstruction placement of the acquired program to
reduce the access obligation to the lookup and witness obligations. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported
open RustM3.Projection

theorem access (lookup : Completion.SourceLookup) (examples : Access.Placement.Witnesses)
    (built : Appends) (native : Installs)
    (data : Expansion.Documents) (live : LiveDeclarations) :
    Completion.AccessConstruction := by
  apply Access.Placement.access_by_lookup lookup examples
  intro t cap profile ops policy inputs fit a id l call root ok load _ _
  by_cases over : Loading.Over t inputs
  · cases (Route.refused_root call over).hidden.symm.trans root
  exact Located.complete (acquired_sites built native data.single live fit over
    (Route.entry call over).1 ok.1 load)

end RustM4.SourceAdmission.SourceBranches.Placement
