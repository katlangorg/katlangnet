import Proofs.M4.PatternSlotSchedule

/-! Removing an excess collector rebinds an existing pattern.
Entering the validated names never shortens a list table. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

private theorem restore (id n) : ∀ t first excess i,
    Returns (fun out => Fixed t out.1)
      (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Fixed t out.1) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i out run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact .refl _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Update.trans ?_ (ih a pos b j out run)
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact .refl _
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact rebound write
  all_goals cases Result.ok_injective adjust;exact .refl _

theorem recover_targets (p : Parser) (id) :
    Balanced p.tree p.stack (assignments.Parser.recover_targets p id) := by
  intro q run
  rw [assignments.Parser.recover_targets] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨⟨t,first,excess⟩,loop,run⟩ := returned run
  have mid := restore id n _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,adjust,run⟩ := returned run
  cases Result.ok_injective run
  cases excess
  · cases Result.ok_injective adjust;exact mid.flow _
  obtain ⟨_,_,adjust⟩ := returned adjust
  cases Result.ok_injective adjust
  exact mid.flow _

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Balanced p.tree p.stack (assignments.Parser.add_targets_loop p text table id names distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i, Balanced p.tree p.stack (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  repeat' first | apply ih | budget_step

theorem add_targets (p : Parser) (text table id) :
    Balanced p.tree p.stack (assignments.Parser.add_targets p text table id) := by
  unfold assignments.Parser.add_targets
  repeat' first | apply add_bindings | budget_step

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open declarations

theorem recover_targets (p : Parser) (id) :
    Stays p.tree p.stack (assignments.Parser.recover_targets p id) :=
  fun q get => (Claims.Pass.recover_targets p id q get).toFlow

theorem add_targets (p : Parser) (text table id) :
    Stays p.tree p.stack (assignments.Parser.add_targets p text table id) :=
  fun q get => (Claims.Pass.add_targets p text table id q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
