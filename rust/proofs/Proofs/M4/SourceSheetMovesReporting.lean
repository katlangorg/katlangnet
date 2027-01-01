import Proofs.M4.SourceSheetMovesMonitor

/-! Follow detection on every return. A completed rewrite itself
supplies the lift premise when the rewrite schedule is needed. -/

namespace RustM4.Sheet.SourceSheetMoves.Audit

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSettling (Placed)
open Configured.SourceLocating (before)
open Access.Root
open reports.detection

variable {o : Opening} {q : Edited o} {a : Settled o} {n : graph.Node} {k : graph.Name}
  {id : graph.Instance} {d v : reports.Reports} {s u : State} {g : graph.Graph}

private theorem loop (q : Edited o) (clean : q.a.failure = none)
    (answers : Answers q.toSettled) (fixed : ListsDecided q.toSettled)
    (old : o.l.program.rows.val <+: q.z.rows.val) :
    ∀ d s, Ready q.toSettled s →
      Returns (Same d) (Reports.detection_loop d q.z q.u q.f q.overlay s) := by
  apply Reports.detection_loop.fixpoint_induct q.z q.u q.f q.overlay
    (motive := fun rec_ => ∀ d s, Ready q.toSettled s → Returns (Same d) (rec_ d s))
  · frame_admissible
  intro rec_ ih d s ready v run
  dsimp only at run
  obtain ⟨⟨job,work⟩,pop,run⟩ := returned run
  cases job with
  | none => cases Result.ok_injective run; exact .refl _
  | some job =>
    obtain ⟨one,rest⟩ := ready.held.pop pop
    obtain ⟨⟨_,_⟩,action,run⟩ := returned run
    obtain ⟨next,same⟩ := step (s := {s with work}) ⟨rest,ready.decided⟩
      clean answers fixed old (one job rfl) action
    exact same.trans (ih _ _ next _ run)

theorem report (q : Edited o) (clean : q.a.failure = none)
    (answers : Answers q.toSettled) (fixed : ListsDecided q.toSettled)
    (old : o.l.program.rows.val <+: q.z.rows.val)
    (run : Reports.detection d q.z q.u q.f q.overlay o.l.root true = .ok v) : Same d v := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  rw [Reports.detection,load.root] at run
  obtain ⟨_,init,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  refine loop q clean answers fixed old _ _ ?_ _ run
  refine ⟨(Held.new init).push ?_ push,rfl⟩
  exact True.intro

end RustM4.Sheet.SourceSheetMoves.Audit

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel SourceSheetResolution

def Schedules : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u → Pages.Schedule q.k q.u q.sel q.f

def Retained : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u → Pages.Layout q.k q.sel

def Decisions : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Audit.ListsDecided q.toSettled

theorem source_sheet_rewriting (order : Schedules) (layout : Retained) : Rewriting :=
  rewriting fun q done answers lift =>
    ⟨rewrite_stored q done,order q done answers lift,layout q done answers lift⟩

theorem source_sheet_detection_report (order : Schedules) (lists : Decisions) : DetectionReport := by
  intro o q done answers d run
  obtain ⟨_,_,finished,ok,_⟩ := Applied.all q.applyStep done
  have schedule := order q done answers (q.toPicked.plans finished ok)
  have old := (Pages.series schedule (rewrite_stored q done) q.applyStep done).1.growth.under.rows
  have clean := (clear_of q done).2
  have earlier := (detected q.toDetected clean answers).growth.under.rows
  have same : q.k.rows = q.h.rows := by rw [q.toPicked.lists.eq]
  rw [same] at old
  exact Audit.report q clean answers (lists q done answers) (earlier.trans old) run

end RustM4.Sheet.SourceSheetMoves
