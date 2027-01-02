import Proofs.M4.SourceGainingReports
import Proofs.M4.SourceGraphBounds
import Proofs.M4.SourceReplayingAssured
import Proofs.M4.SourceScheduledReports
import Proofs.M4.SourceScheduledRewriting

/-! The resolution schedule on the generated kernel. The opening supplies
the work limit. The source guard bounds the number of row containers.
Reporting receives the meter returned by the metered rewrite. -/

namespace RustM4.Configured.SourceMetered

open Aeneas Aeneas.Std Result katlang_kernel
open SourceReplaying (Assured RowRoom Decided)
open SourceScheduledSettlement (finishes)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n : budget.Meter} {g h : graph.Graph} {t : overlay.Map}
  {c : signature.Selection}

/-- The metered proofs start with the actual scheduled selection. -/
theorem decided (x : Schedule.Chosen l a s f k m g t h c n) :
    Decided l a s f k m g t h c n :=
  ⟨x.toMapped,x.chosen⟩

private theorem rewriting (q : Assured) (rows : RowRoom) : Schedule.Rewriting := by
  intro l a s f k m g t h c n x
  obtain ⟨r,p,u,z,run⟩ := SourceRenewing.source_planned_rewriting q.narrow q.few rows
    (SourceReplaying.source_choice_elects q) (SourceReplaying.source_choice_suffices q) (decided x)
  exact ⟨(r,p,u,z),run⟩

private theorem detecting (q : Assured) (rows : RowRoom) : Schedule.Detecting := by
  intro l a s f k m g t h c n r p u z x clean _
  obtain ⟨e,y,run,_⟩ :=
    SourceGaining.source_gained_reports q rows (decided x.toChosen) x.rewrote clean
  exact ⟨(e,y),run⟩

/-- An interrupted selection has not changed the program, map or meter in
the first rewrite. The recovery therefore starts from that selection. -/
private theorem preparing (q : Assured) : Schedule.Preparing := by
  intro l a s f k m g t h c n r p u z x _ stop b apart
  have y := decided x.toChosen
  have idle := (SourceReplaying.choices q y (.inr stop)).2.1 stop
  have run := x.rewrote
  unfold rewrite.apply at run
  obtain ⟨_,_,last⟩ := returned run
  simp only [idle,Bool.false_eq_true,↓reduceIte] at last
  cases Result.ok_injective last
  obtain ⟨v,call,_⟩ := finishes (SourceReplaying.source_choice_recovers q y stop apart)
  exact ⟨v,call⟩

private theorem resumed (q : Assured) (rows : RowRoom) : SourceScheduledReports.Resumed := by
  intro l a s f k m g t h c n x stop b apart p d z prepare clean
  have y := decided x
  obtain ⟨⟨_,_,_⟩,again,_,ok⟩ := finishes (SourceReplaying.source_choice_recovers q y stop apart)
  cases Result.ok_injective (again.symm.trans prepare)
  obtain ⟨choice,walkable,_⟩ := ok clean
  refine ⟨choice,walkable,?_⟩
  intro e empty
  obtain ⟨p',u,w,r,run,print⟩ := SourceRenewing.source_planned_resumes q.narrow q.few rows
    (SourceReplaying.source_choice_revives q) y stop apart prepare clean empty
  exact ⟨p',u,w,r,run,print.printed⟩

/-- All calls of the scheduled resolution return, including the reporting
and recovery paths after an interrupted selection. -/
theorem resolution (q : Assured) (rows : RowRoom) : Schedule.Resolution := by
  have choose : Schedule.Choosing := by
    intro l a s f k m g t x _
    exact SourceReplaying.source_choice_runs q x
  have print : SourceScheduledReports.Printing := by
    intro l a s f k m g t h c n r p u z x clean
    exact SourceReplaying.source_printed_rewrite q rows (decided x.toChosen) x.rewrote clean
  have choices : SourceScheduledReports.Choices := by
    intro l a s f k m g t h c n x way
    exact SourceReplaying.choices q (decided x) way
  exact SourceScheduledResolution.resolution_of q.narrow q.few
    (source_scheduled_retention q.narrow q.few) (source_scheduled_detection q.narrow q.few)
    choose (rewriting q rows) (detecting q rows)
    (source_scheduled_announcing q.narrow q.few print choices)
    (source_scheduled_forming q.narrow q.few print choices)
    (source_scheduled_recovering q.narrow q.few print choices (preparing q) (resumed q rows))

end RustM4.Configured.SourceMetered

namespace RustM4.Configured

/-- A clean settlement started with a clean source clock. Each row container
counts twice in the source guard, even when it contains no expressions. -/
theorem source_metered_rows : SourceReplaying.RowRoom := by
  intro l a s f k m state clean
  obtain ⟨_,start⟩ := state.start
  have earlier := (SourceScheduledReadings.Limit.structure_settle ..).run _ state.run
  obtain ⟨_,_,_,fits⟩ := (RootClock.from_begin start).clear.mp (earlier.clean clean)
  rw [(SourceScheduledSettlement.opened start).1]
  exact (SourceGraphRoom.sizes fits).2.2.1

/-- Only the 32-bit bound on shared fallbacks remains as a premise of this
resolution schedule. -/
theorem source_metered_resolution (few : SourceScheduledResolution.FallbackRoom) :
    Schedule.Resolution :=
  SourceMetered.resolution
    (SourceReplaying.source_choice_assured SourceExposing.source_meter_capped few) source_metered_rows

end RustM4.Configured
