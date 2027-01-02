import Proofs.M4.SourceWrittenSurveyTurns
import Proofs.M4.SourceFinalPlansReplay

/-! A clean exit from replay implies a clean exit from selection.
Replay can extend the pattern table, but it does not edit the gates. -/

namespace RustM4.Configured.SourceWrittenSurvey.Gates

open Aeneas.Std katlang_kernel RustM2 SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open SourceScheduledSettlement (finishes)

variable {s : scope.Scopes} {g h : graph.Graph} {t : overlay.Map} {m u : budget.Meter}
  {c d : signature.Selection}

private theorem groups (s t y) : ∀ it r g m,
    Returns (fun p => p.2.2.failure = none → m.failure = none)
      (signature.replay.Replay.unit_loop it r g s t y m) := by
  apply signature.replay.Replay.unit_loop.fixpoint_induct s t y
    (motive := fun loop => ∀ it r g m,
      Returns (fun p => p.2.2.failure = none → m.failure = none) (loop it r g m))
  · frame_admissible
  intro loop ih it r g m p run
  obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact id
  | some keys =>
    obtain ⟨⟨b,w⟩,call,run⟩ := returned run
    obtain ⟨_,again,later,paid,_⟩ := finishes (SourceChoosing.spend_runs m (alloc.vec.Vec.len keys))
    cases Result.ok_injective (again.symm.trans call)
    intro ok
    apply later.clean
    cases b
    · exact ih _ _ _ _ _ run ok
    exact (paid rfl).1

private theorem units (s t b v v1 i v2 v3 v4 v5 v6 v7 i1 a i2 v8 v9 v10 v11 i3 i4 o) :
    ∀ it g m r, Returns (fun p => p.2.1.failure = none → m.failure = none)
      (signature.replay.resolve_loop1 it g s t b v v1 i v2 v3 v4 v5 v6 v7 i1 a i2 v8 v9 v10 v11 i3 i4 o m r) := by
  apply signature.replay.resolve_loop1.fixpoint_induct s t b v v1 i v2 v3 v4 v5 v6 v7 i1 a i2 v8 v9 v10 v11 i3 i4 o
    (motive := fun loop => ∀ it g m r, Returns (fun p => p.2.1.failure = none → m.failure = none)
      (loop it g m r))
  · frame_admissible
  intro loop ih it g m r p run
  obtain ⟨⟨x,it1⟩,_,run⟩ := returned run
  cases x with
  | none => cases Result.ok_injective run; exact id
  | some pair =>
    obtain ⟨off,_,run⟩ := returned run
    cases off with
    | true => exact ih _ _ _ _ _ run
    | false =>
      obtain ⟨⟨_,_,_⟩,turn,run⟩ := returned run
      unfold signature.replay.Replay.unit at turn
      obtain ⟨_,_,turn⟩ := returned turn
      obtain ⟨_,_,turn⟩ := returned turn
      obtain ⟨_,_,turn⟩ := returned turn
      exact fun paid => groups _ _ _ _ _ _ _ _ turn (ih _ _ _ _ _ run paid)

theorem replay {lifted}
    (call : signature.replay.resolve g s t c m = .ok (lifted,h,d,u)) :
    d.gates = c.gates ∧ (u.failure = none → m.failure = none) := by
  unfold signature.replay.resolve at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨rfl,id⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,walk,call⟩ := returned call
  have clean := units _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ walk
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨⟨_,_⟩,write,call⟩ := returned call
    obtain ⟨result,later⟩ := SourceFinalPlans.publication write
    cases Result.ok_injective call
    exact ⟨congrArg signature.Selection.gates result.frame,fun ok => clean (later ok)⟩
  cases Result.ok_injective call
  exact ⟨rfl,clean⟩

end RustM4.Configured.SourceWrittenSurvey.Gates
