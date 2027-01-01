import Proofs.M4.SourceSheetMovesRows

/-! Ranges and preceding diagnostics through the survey and the
closing traversal. Use the existing SourceSealing.Runs bind rules,
following the same call graph as SourceFinalPlansKept. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

structure Before (c d : Selection) : Prop where
  ranges : d.ranges = c.ranges
  interruption : d.interrupted = c.interrupted
  refusals : d.refusals = c.refusals

instance : Chained Before := ⟨fun a b =>
  ⟨b.ranges.trans a.ranges,b.interruption.trans a.interruption,b.refusals.trans a.refusals⟩⟩

local macro "before_step" : tactic => `(tactic| first
  | (apply finished; exact ⟨rfl,rfl,rfl⟩)
  | run_step)

private theorem blocks_kept (c g r n m) : Tells Before c (signature.roles.Selection.blocks c g r n m) := by
  unfold signature.roles.Selection.blocks
  repeat' before_step

private theorem lifts_kept (c g r n m) : Tells Before c (signature.roles.Selection.lifts c g r n m) := by
  unfold signature.roles.Selection.lifts
  repeat' first | apply blocks_kept | before_step

private theorem breaks_kept (c g r n p m) :
    Tells Before c (signature.roles.Selection.breaks_positions c g r n p m) := by
  unfold signature.roles.Selection.breaks_positions
  repeat' first | apply lifts_kept | before_step

private theorem receiver_kept (c g r n p b m) :
    Tells Before c (signature.roles.Selection.receiver_known c g r n p b m) := by
  unfold signature.roles.Selection.receiver_known
  repeat' first | apply breaks_kept | before_step

private theorem edge_kept (c g r n q p m) : Tells Before c (signature.roles.Selection.edge c g r n q p m) := by
  unfold signature.roles.Selection.edge
  repeat' first | apply receiver_kept | before_step

private theorem edge_then [Leaves β] {g : graph.Graph} {r : signature.roles.References} {n q : graph.Node}
    {p : graph.Node × Option graph.Rows} {m : budget.Meter}
    {k : signature.roles.Edge × signature.Selection × budget.Meter → Result β} (start : Before c d)
    (next : ∀ x, Tells Before (Leaves.last x) (k x)) :
    Tells Before c (Aeneas.Std.bind (signature.roles.Selection.edge d g r n q p m) k) :=
  moved start (on (edge_kept _ _ _ _ _ _ _) next)

set_option maxHeartbeats 850000 in
private theorem visit_kept (c g r n p stack m) :
    Tells Before c (signature.roles.Selection.visit c g r n p stack m) := by
  unfold signature.roles.Selection.visit
  repeat' first
    | apply blocks_kept
    | (apply edge_then; (focus exact ⟨rfl,rfl,rfl⟩); port_arg)
    | before_step

private theorem walk_loop_kept (g s f t) : ∀ pending c order m,
    Tells Before c (signature.roles.Selection.walk_loop pending c g s f t order m) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ pending c order m, Tells Before c (loop pending c order m))
  · frame_admissible
  · intro loop ih pending c order m
    dsimp only
    repeat' first | apply ih | apply breaks_kept | apply visit_kept | before_step

private theorem walk_kept (c g r p order m) :
    Tells Before c (signature.roles.Selection.walk c g r p order m) := by
  unfold signature.roles.Selection.walk
  repeat' first | apply walk_loop_kept | before_step

private theorem references_loop0_kept (g s f t i) : ∀ c m order n,
    Tells Before c (signature.equations.Selection.references_loop0 c g s f t i m order n) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct g s f t i
    (motive := fun loop => ∀ c m order n, Tells Before c (loop c m order n))
  · frame_admissible
  · intro loop ih c m order n
    dsimp only
    repeat' first | apply ih | apply walk_kept | before_step

private theorem references_kept (c g s f t i m) :
    Tells Before c (signature.equations.Selection.references c g s f t i m) := by
  unfold signature.equations.Selection.references
  repeat' first
    | apply references_loop0_kept
    | before_step

private theorem close_loop_kept (g s f t) : ∀ c m i,
    Tells Before c (signature.equations.Selection.close_loop c g s f t m i) := by
  apply signature.equations.Selection.close_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ c m i, Tells Before c (loop c m i))
  · frame_admissible
  · intro loop ih c m i
    dsimp only
    repeat' first | apply ih | apply references_kept | before_step

/-- Closing lists the reads of the remaining bodies. -/
theorem close_kept (c g s f t m) : Tells Before c (signature.equations.Selection.close c g s f t m) := by
  intro v run
  unfold signature.equations.Selection.close at run
  obtain ⟨x,go,last⟩ := returned run
  cases Result.ok_injective last
  exact close_loop_kept _ _ _ _ _ _ _ x go

private theorem survey_loop_kept (g s f t) : ∀ it c m,
    Tells Before c (signature.equations.Selection.survey_loop it c g s f t m) := by
  apply signature.equations.Selection.survey_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ it c m, Tells Before c (loop it c m))
  · frame_admissible
  · intro loop ih it c m
    dsimp only
    repeat' first | apply ih | apply references_kept | before_step

theorem survey_kept (c g s f t keys m) :
    Tells Before c (signature.equations.Selection.survey c g s f t keys m) := by
  unfold signature.equations.Selection.survey
  repeat' first | apply survey_loop_kept | before_step

end RustM4.Sheet.SourceSheetMoves.Tables
