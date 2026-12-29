import Proofs.M4.UseFlow

/-! Open target validation can report diagnostics. It preserves
ordinary uses without touching the result register. -/

namespace RustM4.ParserRoom.Uses.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)
open declarations

theorem open_error (p : Parser) (reason n) :
    Stays p.tree p.stack (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' silent_step

private theorem last_receiver (p : Parser) : ∀ i,
    Stays p.tree p.stack (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays p.tree p.stack (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | silent_step

theorem check_target (p : Parser) (text n) :
    Stays p.tree p.stack (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | silent_step

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ text dest j (p : Parser), Stays p.tree p.stack (f j p text dest)

theorem checked_targets :
    Checks opens.Parser.more_targets_loop1 ∧
    Checks opens.Parser.more_targets_loop3 ∧
    Checks opens.Parser.more_targets_loop5 ∧
    Checks opens.Parser.more_targets_loop7 ∧
    Checks opens.Parser.more_targets_loop10 ∧
    Checks opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro text dest
    first
    | apply opens.Parser.more_targets_loop1.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Moves.refl _ _
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact Moves.trans (check_target p text _ _ check) (ih k u out run)

end RustM4.ParserRoom.Uses.Pass
