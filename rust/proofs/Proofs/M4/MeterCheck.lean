import Proofs.M4.MeterWork

/-! Checking each normalized open may produce diagnostics.
No validation step increases the storage used for lowering. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations


theorem open_error (p : Parser) (reason n) :
    Work p.tree p.stack 0 (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' free_step

private theorem last_receiver (p : Parser) : ∀ i,
    Work p.tree p.stack 0 (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Work p.tree p.stack 0 (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' charge_step (apply ih)

theorem check_target (p : Parser) (text n) :
    Work p.tree p.stack 0 (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' charge_step (first | apply last_receiver | apply open_error)

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ text dest j (p : Parser), Work p.tree p.stack 0 (f j p text dest)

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
        (motive := fun loop => ∀ j (p : Parser), Work p.tree p.stack 0 (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Work p.tree p.stack 0 (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Work p.tree p.stack 0 (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Work p.tree p.stack 0 (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Work p.tree p.stack 0 (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Work p.tree p.stack 0 (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Flow.refl _ _
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact Flow.trans (check_target p text _ _ check) (ih k u out run)

end RustM4.ParserRoom.Meter
