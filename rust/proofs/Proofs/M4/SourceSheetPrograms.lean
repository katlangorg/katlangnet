import Proofs.M4.SourceSheetProgramsBase
import Proofs.M4.SourceSheetProgramsScene
import Proofs.M4.SourceSheetProgramsHeld
import Proofs.M4.SourceSheetProgramsTame
import Proofs.M4.SourceSheetProgramsScan
import Proofs.M4.SourceSheetProgramsLoaded
import Proofs.M4.SourceSheetProgramsSource
import Proofs.M4.SourceSheetProgramsEntry
import Proofs.M4.SourceSheetProgramsFinal
import Proofs.M4.SourceSheetProgramsDepth
import Proofs.M4.SourceSheetProgramsOpening
import Proofs.M4.SourceSheetProgramsOrder
import Proofs.M4.SourceSheetProgramsSites
import Proofs.M4.SourceSheetProgramsCovered
import Proofs.M4.SourceSheetProgramsRules
import Proofs.M4.SourceSheetProgramsPatch
import Proofs.M4.SourceSheetProgramsAdmit
import Proofs.M4.SourceSheetProgramsRegion
import Proofs.M4.SourceSheetProgramsAccept
import Proofs.M4.SourceSheetProgramsChecked
import Proofs.M4.SourceSheetProgramsPasses
import Proofs.M4.FragmentDelivery

/-! The remainder of the fragment agreement. An accepted worksheet is
parsed, lowered and loaded, the first scopes are built and the passes
run to an admitted analysis whose graph presents the worksheet. Three
contracts are still open. They speak about single stages of the
production analyzer on the states that an accepted worksheet reaches.
The validation stage and the verdict of the admission pass are proved and
are not part of them. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2

/-- The state in which the passes start on an accepted worksheet. -/
structure Entered (t : Text) (p : Parsed) (g : graph.Graph) (l : Loaded) (x : graph.Algorithm)
    (row : graph.Node) (c : Option Cast) : Prop where
  input : Input t p
  clean : issueFor p = none
  acquired : ∃ d, parser.parse t lexer.MAX_NOTICES .Native = .ok d ∧
    acquire t d .Native blank ordinary none = .ok l ∧ Loads t p d g l x row c

/-- The loaded program fits the limits of the source meter. -/
def Size : Prop :=
  ∀ {t p g l x row c}, Entered t p g l x row c → Affordable l

/-- Settlement, detection, selection and rewriting keep the worksheet. -/
def Resolving : Prop :=
  ∀ {t p g l x row c}, Entered t p g l x row c → ∀ {m s}, Started l m s →
    ∀ r, resolve s l.root = .ok r → Solved t g l r p.worksheet

/-- The exposure accepts what `resolve` and the validation left. -/
def Exposing : Prop :=
  ∀ {t p g l x row c}, Entered t p g l x row c → ∀ {m s}, Started l m s →
    ∀ r, resolve s l.root = .ok r → Solved t g l r p.worksheet → Exposed r

variable {t : Text} {p : Parsed} {a : Analysis}

private theorem both (size : Size) (solve : Resolving) (check : Exposing) (input : Input t p)
    (call : analyze t lexer.MAX_NOTICES .Native = .ok a) (clean : issueFor p = none) :
    a.admission = some .Admitted ∧
      ∃ id program, a.root = some id ∧ elaboration.elaborate t a id = .ok (.Ok program) := by
  obtain ⟨d,b,g,v,q,l,z,x⟩ := stages input call
  obtain ⟨y,row,c,e⟩ := x.loaded input clean
  have here : Entered t p g l y row c := ⟨input,clean,d,x.read,x.load,e⟩
  obtain ⟨m,s,start⟩ := x.opened e (size here)
  have solved := solve here start
  exact x.finished input call clean e.keys
    (x.passed e start (size here) solved fun r run => check here start r run (solved r run))

theorem source_sheet_admission_of (size : Size) (solve : Resolving) (check : Exposing)
    (input : Input t p) (call : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (clean : issueFor p = none) : a.admission = some .Admitted :=
  (both size solve check input call clean).1

theorem source_sheet_elaboration_of (size : Size) (solve : Resolving) (check : Exposing)
    (input : Input t p) (call : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (clean : issueFor p = none) :
    ∃ id program, a.root = some id ∧ elaboration.elaborate t a id = .ok (.Ok program) :=
  (both size solve check input call clean).2

theorem source_sheet_programs_of (size : Size) (solve : Resolving) (check : Exposing)
    (total : Configured.Total) : Programs := by
  intro t p input
  obtain ⟨a,call⟩ := Configured.native total t lexer.MAX_NOTICES .Native
  exact ⟨a,call,fun clean => both size solve check input call clean⟩

end RustM4.Sheet.SourceSheetPrograms
