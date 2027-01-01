import Proofs.M4.SourceSheetResolutionBoundary
import Proofs.M4.SourceSheetResolutionExample
import Proofs.M4.SourceSheetResolutionSource
import Proofs.M4.SourceSheetResolutionFrame
import Proofs.M4.SourceSheetResolutionRoute
import Proofs.M4.SourceSheetResolutionSpine
import Proofs.M4.SourceSheetResolutionReports
import Proofs.M4.SourceSheetResolutionCost
import Proofs.M4.SourceSheetResolutionStorage
import Proofs.M4.SourceSheetResolutionIndex
import Proofs.M4.SourceSheetResolutionMoves
import Proofs.M4.SourceSheetResolutionDetector
import Proofs.M4.SourceSheetResolutionPresentation
import Proofs.M4.SourceSheetResolutionPrelude
import Proofs.M4.SourceSheetResolutionOrdering
import Proofs.M4.SourceSheetResolutionQueue
import Proofs.M4.SourceSheetResolutionTurn
import Proofs.M4.SourceSheetResolutionPasses
import Proofs.M4.SourceSheetResolutionDictionary

/-! Resolution for the historical worksheet.

`not_resolving` refutes the original contract on an admitted worksheet.
The auxiliary graph in `Entered` can lose every word before the call.

The conditional route below carries the scene *before* installation.
It uses exactly the graph built by lowering. No new premise is needed
from the parser, loader, validation, exposure or admission. See
`StagesLeft` for the local estimates and pass invariants still open.
These results concern the Lean extraction with the Aeneas models. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

/-- Use the source and numbering supplied by the actual path. -/
theorem programs_of (left : StagesLeft) (total : Configured.Total) : Programs := by
  intro t p input
  obtain ⟨a,call⟩ := Configured.native total t lexer.MAX_NOTICES .Native
  refine ⟨a,call,fun clean => ?_⟩
  obtain ⟨d,b,g,v,q,l,z,path⟩ := stages input call
  obtain ⟨x,row,c,found⟩ := path.loaded input clean
  have first : Entered t p g l x row c := ⟨input,clean,d,path.read,path.load,found⟩
  obtain ⟨y,n,k,scene,load,_⟩ := original path first
  have entry : Entered t p g l y n k := ⟨input,clean,d,path.read,path.load,load⟩
  have room := SourceSheetBudget.source_sheet_budget entry
  obtain ⟨m,s,start⟩ := path.opened load room
  have solved : ∀ r, resolve s l.root = .ok r → Solved t g l r p.worksheet :=
    fun _ run => (solved_iff left entry start run).mpr (source_dictionary scene)
  have check : Exposing := SourceSheetExposure.source_sheet_exposure_of (source_sheet_reserve_of left.prices)
  exact path.finished input call clean load.keys
    (path.passed load start room solved fun r run => check entry start r run (solved r run))

theorem agreement_of (left : StagesLeft) (total : Configured.Total) : Completion.FragmentAgreement :=
  agreement.mpr (programs_of left total)

end RustM4.Sheet.SourceSheetResolution
