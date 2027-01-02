import Proofs.M4.SourceSheetResolutionDetector
import Proofs.M4.SourceSheetResolutionPrelude
import Proofs.M4.SourceSheetResolutionTurn

/-! Local statements still needed for a forward proof from the actual
lowering. Each pass receives the concrete return of the preceding one.
The three charges also apply when the last pass is interrupted. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {o : Opening} {r : Analysis}

/-- Publish the two levels in order, accounting for the new records
and locating the detector step of each read. -/
def Detection : Prop :=
  ∀ {o : Opening} (q : Detected o), Share o q.a 2 → q.f.settled = true → Answers q.toSettled →
    Extra o.l.program q.h ∧ ∃ u, Carries o.l.program q.h u ∧
      ∀ i k, Reads o.l.program i k → Visit q i (u.node i)

/-- The order walk and the alias check on this graph. -/
def Rewriting : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u →
    Extra q.k q.z ∧ ∃ v, Carries q.k q.z v ∧ Names q v

/-- Preservation on just the two emitting passes. The middle pass
is handled by the range test and the import walk. -/
def DetectionReport : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    ∀ d m, reports.detection.Reports.detection o.s.reports q.z q.u q.f q.overlay
      (o.l.root,true) q.clock = .ok (d,m) → Same o.s.reports d ∧ m.failure = none

def FormationReport : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u →
    ∀ d m v w, reports.detection.Reports.detection o.s.reports q.z q.u q.f q.overlay
      (o.l.root,true) q.clock = .ok (d,m) → reports.Reports.selection d q.z q.u q.sel = .ok v →
      reports.formation.Reports.rewrite v q.z q.sel q.u q.ed q.f q.overlay = .ok w → Same v w

structure StagesLeft : Prop where
  prices : Prices
  summaries : Summaries
  project : Projection
  detect : Detection
  unit : UnitTables
  replay : ReplayTables
  rewrite : Rewriting
  detection : DetectionReport
  formation : FormationReport

theorem completed (prices : Prices) (summaries : Summaries) (project : Projection)
    (unit : UnitTables) (replay : ReplayTables)
    (run : resolve o.s o.l.root = .ok r) :
    ∃ q : Edited o, Reported q r ∧ q.ed.complete = true ∧ Answers q.toSettled ∧
      Lifting.blocked q.sel 0#usize = false ∧ Configured.SourceFinalPlans.Lifted q.sel q.k q.u ∧
      Extra q.h q.k ∧ q.h.patterns.val <+: q.k.patterns.val := by
  obtain ⟨a,next⟩ := route o run
  obtain ⟨q,_,endAt⟩ := next (prices.first a).clear
  have room := prices.first q.toSettled
  obtain ⟨ready,answers⟩ := q.toSettled.answered summaries project room
  have enough := prices.second q.toPicked
  obtain ⟨finished,accepted,plans,extra,old⟩ :=
    q.toPicked.selected unit replay ready room.clear enough answers
  have clear := (prices.last q).clear
  have done := q.complete finished accepted clear
  exact ⟨q,endAt finished clear done,done,answers,accepted,plans,extra,old⟩

theorem reported (first : DetectionReport) (last : FormationReport) {q : Edited o}
    (seen : Reported q r) (done : q.ed.complete = true) (answers : Answers q.toSettled)
    (plans : Configured.SourceFinalPlans.Lifted q.sel q.k q.u)
    (accepted : Lifting.blocked q.sel 0#usize = false) :
    r.meter.failure = none ∧ r.reports.errors.val = 0 ∧ r.reports.refused = false := by
  obtain ⟨d,v,enter,select,leave⟩ := seen.passes
  obtain ⟨same,clear⟩ := first q done answers d r.meter enter
  have before := same.trans (selection accepted select)
  have after := before.trans (last q done answers plans d r.meter v r.reports enter select leave)
  rw [after.errors,after.refused]
  exact ⟨clear,o.blank⟩

/-- An intermediate result on graphs that still carry the original
scene. Numbering follows already from entry. -/
def OnSource : Prop :=
  ∀ (o : Opening), Scene o.t o.g 0#usize o.x o.row o.c o.p.worksheet →
    ∀ r, resolve o.s o.l.root = .ok r → Solved o.t o.g o.l r o.p.worksheet

theorem on_source_of (left : StagesLeft) : OnSource := by
  intro o source r run
  obtain ⟨q,seen,done,answers,accepted,plans,two,old⟩ :=
    completed left.prices left.summaries left.project left.unit left.replay run
  obtain ⟨clear,zero,ok⟩ := reported left.detection left.formation seen done answers plans accepted
  have room := left.prices.first q.toSettled
  obtain ⟨one,u,first,visits⟩ :=
    left.detect q.toDetected room (q.toSettled.answered left.summaries left.project room).1 answers
  obtain ⟨three,v,second,names⟩ := left.rewrite q done answers plans
  have image := seen.printed first (roles_of_visits visits) old second names
  have kept : Kept o.l.program r.program := by
    rw [seen.program]
    exact (q.toDetected.kept.trans (q.toPicked.kept old)).trans q.kept
  have safe := q.storage old one two three
  rw [←seen.program] at safe
  refine ⟨seen.complete,clear,zero,ok,safe.1,safe.2.1,safe.2.2,apart o.entry o.start run,
    image.root,image.outer,kept.nodes,kept.patterns,r.scopes,?_⟩
  exact image.present answers seen.facts seen.scopes (seen.root.trans o.start.fields.root) kept source

end RustM4.Sheet.SourceSheetResolution
