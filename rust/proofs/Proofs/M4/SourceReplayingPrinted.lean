import Proofs.M4.SourceReplayingSuffices
import Proofs.M4.SourceReplayingLimits
import Proofs.M4.SourceRenewing
import Proofs.M4.SourceScheduledReportsCompose

/-! What the reports read after the metered selection and the metered rewrite. The published report
modules then apply to it without a change. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel
open SourceChoosing (Later)
open SourceScheduledReports (Printed Filed units formation_runs)
open SourceScheduledSettlement (finishes)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers}
  {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map} {c : signature.Selection}
  {r : rewrite.Rewrites}

theorem Reprinted.printed (x : Reprinted a h t r p u) : Printed a h t r p u :=
  ⟨x.stable,x.loaded,x.nodes,x.rows,x.links,x.patterns,x.handles,x.before,x.places,x.kept,x.origins,
    x.targets,x.routes,x.issues,x.faults⟩

/-- A selection keeps the members, the names and the bodies of the program. -/
theorem Widened.stable (x : Widened g h) : Access.Placement.Stable g h := by
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,x.program⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- **What the reports read after a metered rewrite**, complete or stopped. -/
theorem source_printed_rewrite (q : Assured) (rows : RowRoom) (state : Decided l a s f k m g t h c n)
    (run : katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z)) (clean : m.failure = none) :
    Printed a h t r p u :=
  (SourceRenewing.source_planned_prints q.narrow q.few rows (source_choice_elects q)
    (source_choice_suffices q) state run clean).printed

/-- **The reports of a metered rewrite return**, after every selection that finished or stopped at a
waiting clause. -/
theorem source_formed_reports (q : Assured) (rows : RowRoom) (state : Decided l a s f k m g t h c n)
    (run : katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z))
    (way : c.finished = true ∨ c.interrupted ≠ none) {o : reports.Reports}
    (filed : Filed (units p) o.imports) :
    ∃ e, reports.formation.Reports.rewrite o p c s r f u = .ok e ∧ Filed (units p) e.imports := by
  obtain ⟨clean,_,choice,walkable⟩ := choices q state way
  have one := (SourceScheduledRewriting.detected_of q.narrow q.few state.toMapped clean).stable
  have two := (decided_widened q state clean).stable
  have stable : Access.Placement.Stable a.program h :=
    ⟨two.members.trans one.members,two.names.trans one.names,two.levels.trans one.levels,
      two.fields.trans one.fields⟩
  exact finishes (formation_runs q.narrow q.few state.toSettled clean stable
    (source_printed_rewrite q rows state run clean) choice walkable filed)

/-- The selection keeps the limits of the meter and its first failure. -/
private theorem selected_later (q : Assured) (state : Decided l a s f k m g t h c n) : Later m n := by
  by_cases clean : m.failure = none
  · obtain ⟨_,_,_,y⟩ := decided_clean q state clean
    exact y.later
  · rw [(decided_failed q state clean).2.1]
    exact .refl m

/-- **The meter of an operation keeps its limits up to the reports.** After a clean settlement its
storage is at most 16777216 units. -/
theorem source_rewritten_limits (q : Assured) (rows : RowRoom) (state : Decided l a s f k m g t h c n)
    (run : katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z)) :
    z.max_storage = a.meter.max_storage ∧ z.max_work = a.meter.max_work ∧
      (z.failure = none → m.failure = none) ∧ (m.failure = none → z.max_storage.val ≤ 16777216) := by
  have last := SourceRenewing.source_planned_later q.narrow q.few rows (source_choice_elects q)
    (source_choice_suffices q) state run
  have middle := selected_later q state
  obtain ⟨storage,work⟩ := source_settled_limits _ _ _ _ _ _ state.toSettled
  have same := last.max_storage.trans middle.max_storage
  refine ⟨same.trans storage,last.max_work.trans (middle.max_work.trans work),
    fun good => middle.clean (last.clean good),fun clean => ?_⟩
  obtain ⟨_,_,x,_⟩ := decided_clean q state clean
  rw [same]
  exact x.limit

end RustM4.Configured.SourceReplaying
