import Proofs.M4.SourceSheetMovesSurvey

/-! Follow both unit loops, including the path through refusal
reporting. The range and interruption cursor are changed only by the
subsequent record_turn. As in SourceFinalPlansChosen, lift the local
facts through the generated binds and loop inductions. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

structure Cursor (c d : Selection) : Prop where
  ranges : d.ranges = c.ranges
  interruption : d.interrupted = c.interrupted

theorem Cursor.trans (a : Cursor c d) (b : Cursor d e) : Cursor c e :=
  ⟨b.ranges.trans a.ranges,b.interruption.trans a.interruption⟩

instance : Chained Cursor := ⟨Cursor.trans⟩

private theorem nothing {α : Type} [Leaves α] {i : Error} : Tells Cursor c (Result.fail i : Result α) := by
  intro v run
  simp at run

local macro "choice_step" : tactic => `(tactic| first
  | exact nothing
  | (apply finished; exact ⟨rfl,rfl⟩)
  | run_step)

private theorem discard_loop_kept : ∀ it c, Tells Cursor c (signature.select.Selection.discard_answers_loop it c) := by
  apply signature.select.Selection.discard_answers_loop.fixpoint_induct
    (motive := fun loop => ∀ it c, Tells Cursor c (loop it c))
  · frame_admissible
  · intro loop ih it c v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    | some k =>
      obtain ⟨⟨s,back⟩,one,run⟩ := returned run
      obtain ⟨⟨o,fill⟩,two,run⟩ := returned run

      cases o <;>
        (have next := ih _ _ v run
         refine Cursor.trans ?_ next
         exact ⟨rfl,rfl⟩)

private theorem discard_kept (c ks) : Tells Cursor c (signature.select.Selection.discard_answers c ks) := by
  unfold signature.select.Selection.discard_answers
  repeat' first | apply discard_loop_kept | choice_step

private theorem region_kept (c g s x gs ps m) :
    Tells Cursor c (signature.select.Selection.region c g s x gs ps m) := by
  unfold signature.select.Selection.region
  repeat' choice_step

private theorem decline_kept (c ks ls o) : Tells Cursor c (signature.select.Selection.decline c ks ls o) := by
  unfold signature.select.Selection.decline
  repeat' choice_step

private theorem separate_loop_kept (gs) : ∀ it c,
    Tells Cursor c (signature.select.Selection.refuse_separately_loop it c gs) := by
  apply signature.select.Selection.refuse_separately_loop.fixpoint_induct gs
    (motive := fun loop => ∀ it c, Tells Cursor c (loop it c))
  · frame_admissible
  · intro loop ih it c
    dsimp only
    repeat' first | apply ih | apply decline_kept | choice_step

private theorem separate_kept (c gs r) : Tells Cursor c (signature.select.Selection.refuse_separately c gs r) := by
  unfold signature.select.Selection.refuse_separately
  repeat' first | apply separate_loop_kept | choice_step

private theorem cursor_of {α : Type} [Leaves α] {r : Result α} (old : Tells Before c r) :
    Tells Cursor c r := by
  intro v run
  have full := old _ run
  exact ⟨full.ranges,full.interruption⟩

local macro "first_step" : tactic => `(tactic| first
  | (apply finished; exact ⟨rfl,rfl,rfl⟩)
  | run_step)

private theorem choose_kept (c x k a) : Tells Before c (signature.select.Selection.choose c x k a) := by
  intro v run
  unfold signature.select.Selection.choose at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨s,back⟩,one,run⟩ := returned run
  obtain ⟨⟨o,fill⟩,two,run⟩ := returned run

  cases o <;> cases Result.ok_injective run <;> exact ⟨rfl,rfl,rfl⟩

private theorem publish_loop_kept (vs) : ∀ it c x,
    Tells Before c (signature.select.Selection.publish_loop it c x vs) := by
  apply signature.select.Selection.publish_loop.fixpoint_induct vs
    (motive := fun loop => ∀ it c x, Tells Before c (loop it c x))
  · frame_admissible
  · intro loop ih it c x
    dsimp only
    repeat' first | apply ih | apply choose_kept | first_step

private theorem publish_kept (c x ks vs) : Tells Before c (signature.select.Selection.publish c x ks vs) := by
  unfold signature.select.Selection.publish
  repeat' first | apply publish_loop_kept | first_step

private theorem joint_kept (c g s x gs r m) : Tells Cursor c (signature.select.Selection.joint c g s x gs r m) := by
  unfold signature.select.Selection.joint
  repeat' first
    | apply separate_kept
    | apply decline_kept
    | (apply cursor_of; apply publish_kept)
    | apply region_kept
    | choice_step

private theorem record_loop_kept : ∀ it c x,
    Tells Before c (signature.select.Selection.record_local_loop it c x) := by
  apply signature.select.Selection.record_local_loop.fixpoint_induct
    (motive := fun loop => ∀ it c x, Tells Before c (loop it c x))
  · frame_admissible
  · intro loop ih it c x
    dsimp only
    repeat' first | apply ih | apply choose_kept | first_step

private theorem record_kept (c x ks) : Tells Before c (signature.select.Selection.record_local c x ks) := by
  unfold signature.select.Selection.record_local
  repeat' first | apply record_loop_kept | first_step

private theorem local_loop_kept (b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks) : ∀ it,
    Tells Before ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩
      (signature.select.Selection.local_loop it b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks) := by
  apply signature.select.Selection.local_loop.fixpoint_induct b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks
    (motive := fun loop => ∀ it, Tells Before ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩ (loop it))
  · frame_admissible
  · intro loop ih it
    dsimp only
    repeat' first | apply ih | apply record_kept | first_step

private theorem local_kept (c g s x ks m) : Tells Before c (signature.select.Selection.local c g s x ks m) := by
  have loop : ∀ it x, Tells Before c (signature.select.Selection.local_loop it c.finished c.system c.plans c.forms
      c.bundles c.gates c.cycles c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted x ks) :=
    fun it x => local_loop_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ it
  unfold signature.select.Selection.local
  repeat' first | apply loop | apply publish_kept | first_step

theorem local_units_kept (s gs) : ∀ c g x m rs i,
    Tells Before c (signature.select.Selection.unit_loop0 c g s x m gs rs i) := by
  apply signature.select.Selection.unit_loop0.fixpoint_induct s gs
    (motive := fun loop => ∀ c g x m rs i, Tells Before c (loop c g x m rs i))
  · frame_admissible
  · intro loop ih c g x m rs i
    dsimp only
    repeat' first | apply ih | apply local_kept | first_step

private theorem joint_units_kept (s gs) : ∀ it c g x m,
    Tells Cursor c (signature.select.Selection.unit_loop1 it c g s x m gs) := by
  apply signature.select.Selection.unit_loop1.fixpoint_induct s gs
    (motive := fun loop => ∀ it c g x m, Tells Cursor c (loop it c g x m))
  · frame_admissible
  · intro loop ih it c g x m
    dsimp only
    repeat' first | apply ih | apply joint_kept | choice_step

theorem unit_kept (c g s x ks m) : Tells Cursor c (signature.select.Selection.unit c g s x ks m) := by
  unfold signature.select.Selection.unit
  repeat' first | (apply cursor_of; apply local_units_kept) | apply joint_units_kept | choice_step

end RustM4.Sheet.SourceSheetMoves.Tables
