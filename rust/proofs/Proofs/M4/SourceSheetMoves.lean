import Proofs.M4.SourceSheetMovesRows
import Proofs.M4.SourceSheetMovesNodes
import Proofs.M4.SourceSheetMovesWalk
import Proofs.M4.SourceSheetMovesBodies
import Proofs.M4.SourceSheetMovesLevels
import Proofs.M4.SourceSheetMovesTree
import Proofs.M4.SourceSheetMovesIndex
import Proofs.M4.SourceSheetMovesParents
import Proofs.M4.SourceSheetMovesOrder
import Proofs.M4.SourceSheetMovesLevelRun
import Proofs.M4.SourceSheetMovesTour
import Proofs.M4.SourceSheetMovesFixed
import Proofs.M4.SourceSheetMovesInitial
import Proofs.M4.SourceSheetMovesVotes
import Proofs.M4.SourceSheetMovesInputs
import Proofs.M4.SourceSheetMovesOutlets
import Proofs.M4.SourceSheetMovesCarries
import Proofs.M4.SourceSheetMovesSpare
import Proofs.M4.SourceSheetMovesPreserve
import Proofs.M4.SourceSheetMovesUnused
import Proofs.M4.SourceSheetMovesScratch
import Proofs.M4.SourceSheetMovesShared
import Proofs.M4.SourceSheetMovesConflict
import Proofs.M4.SourceSheetMovesReceipt
import Proofs.M4.SourceSheetMovesTransfer
import Proofs.M4.SourceSheetMovesWitness
import Proofs.M4.SourceSheetMovesPublished
import Proofs.M4.SourceSheetMovesReadback
import Proofs.M4.SourceSheetMovesOrigins
import Proofs.M4.SourceSheetMovesOccurrences
import Proofs.M4.SourceSheetMovesInstallation
import Proofs.M4.SourceSheetMovesEdition
import Proofs.M4.SourceSheetMovesSeries
import Proofs.M4.SourceSheetMovesLayout
import Proofs.M4.SourceSheetMovesRewriting
import Proofs.M4.SourceSheetMovesSurvey
import Proofs.M4.SourceSheetMovesUnit
import Proofs.M4.SourceSheetMovesBegun
import Proofs.M4.SourceSheetMovesTurn
import Proofs.M4.SourceSheetMovesReplay
import Proofs.M4.SourceSheetMovesFront
import Proofs.M4.SourceSheetMovesSpelling
import Proofs.M4.SourceSheetMovesChecks
import Proofs.M4.SourceSheetMovesAgenda
import Proofs.M4.SourceSheetMovesMonitor
import Proofs.M4.SourceSheetMovesReporting
import Proofs.M4.SourceSheetMovesIngress
import Proofs.M4.SourceSheetMovesEvents
import Proofs.M4.SourceSheetMovesFormation
import Proofs.M4.SourceSheetMovesRegistration
import Proofs.M4.SourceSheetMovesKeys
import Proofs.M4.SourceSheetMovesRound
import Proofs.M4.SourceSheetMovesCells
import Proofs.M4.SourceSheetMovesLocal
import Proofs.M4.SourceSheetMovesSingle
import Proofs.M4.SourceSheetMovesPlain
import Proofs.M4.SourceSheetMovesPartition
import Proofs.M4.SourceSheetMovesRegion
import Proofs.M4.SourceSheetMovesRoles

/-! Moves of the historical worksheet.

The shared argument row prevents Detection. See `obstruction` for the
actual input and `no_carries` for the structural reason. Publication
keeps the edges used by the source scene. The unrestricted rewrite
still transports all of its input addresses.

The hypotheses of `on_source` after projection concern uses,
scheduling, retained edges, undecided lists and marker writes.
All five are input obligations for the indicated passes. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

theorem obstruction : ∃ (o : Opening) (q : Edited o), o.t = Example.sample ∧
    Share o q.a 2 ∧ q.f.settled = true ∧ Answers q.toSettled ∧
    ∀ u, ¬Carries o.l.program q.h u := by
  obtain ⟨o,q,text,shape,room,settled,answers⟩ := Example.reached
  exact ⟨o,q,text,room,settled,answers,no_carries shape (detected q.toDetected room.clear answers)⟩

theorem source_sheet_unit_tables (calls : Tables.CallRoles) : UnitTables :=
  unit_tables_of_isolated (Tables.isolated (Tables.root_reads calls))

theorem source_sheet_replay_tables (calls : Tables.CallRoles) : ReplayTables :=
  replay_tables_of_isolated (Tables.isolated (Tables.root_reads calls))

def SpareMarkers : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u →
    ∀ (n : graph.Node) x, q.sel.system.uses.val[n.val]? = some x →
      ¬Pages.Live q.sel n → x.spread_requires_call = true → x.marker = none

theorem source_sheet_formation_report (calls : Tables.CallRoles) (order : Schedules)
    (spare : SpareMarkers) : FormationReport := by
  apply formation_of_flags order
  intro o q done answers lift
  have simple := (Tables.finished (Tables.isolated (Tables.root_reads calls)) q done answers).2
  exact ⟨fun a mem => (simple a mem).2.1,spare q done answers lift⟩

/-- The actual storage and presentation consumer, using the same
source, prices, summaries and projection as `on_source_of`. -/
theorem on_source (prices : Prices) (summaries : Summaries) (project : Projection)
    (calls : Tables.CallRoles) (order : Schedules) (layout : Retained)
    (lists : Decisions) (spare : SpareMarkers) : OnSource := by
  have unit : UnitTables := source_sheet_unit_tables calls
  have replay : ReplayTables := source_sheet_replay_tables calls
  have detection : DetectionReport := source_sheet_detection_report order lists
  have formation : FormationReport := source_sheet_formation_report calls order spare
  have rewrite : Rewriting := source_sheet_rewriting order layout
  intro o source r run
  obtain ⟨q,seen,done,answers,accepted,plans,two,old⟩ :=
    completed prices summaries project unit replay run
  obtain ⟨zero,ok⟩ := reported detection formation seen done answers plans accepted
  have room := prices.first q.toSettled
  obtain ⟨one,u,first,visits⟩ :=
    source_sheet_detection_on_source q.toDetected room.clear answers
  obtain ⟨three,v,second,names⟩ := rewrite q done answers plans
  have image := printed seen first (roles_of_visits visits) old second names
  have kept : Kept o.l.program r.program := by
    rw [seen.program]
    exact (q.toDetected.kept.trans (q.toPicked.kept old)).trans q.kept
  have safe := q.storage old one two three
  rw [←seen.program] at safe
  refine ⟨seen.complete,zero,ok,safe.1,safe.2.1,safe.2.2,apart o.entry o.start run,
    image.root,image.outer,kept.nodes,kept.patterns,r.scopes,?_⟩
  exact image.present answers seen.facts seen.scopes (seen.root.trans o.start.fields.root) kept source

end RustM4.Sheet.SourceSheetMoves
