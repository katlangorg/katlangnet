import Proofs.M4.MeterPublish

/-! Repairing collecting targets overwrites individual entries.
The final assignment owns one body, regardless of warning paths. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

private theorem restore (id n) : ∀ t first excess i,
    Returns (fun out => Spent t out.1 0)
      (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Spent t out.1 0) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i out run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact .refl _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Spent.trans ?_ (ih a pos b j out run)
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact .refl _
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact rebind write
  all_goals cases Result.ok_injective adjust;exact .refl _

theorem recover_targets (p : Parser) (id) :
    Work p.tree p.stack 0 (assignments.Parser.recover_targets p id) := by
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
    Work p.tree p.stack 0 (assignments.Parser.add_targets_loop p text table id names distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i, Work p.tree p.stack 0 (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  repeat' charge_step (apply ih)

theorem add_targets (p : Parser) (text table id) :
    Work p.tree p.stack 0 (assignments.Parser.add_targets p text table id) := by
  unfold assignments.Parser.add_targets
  repeat' charge_step (apply add_bindings)

theorem finish_assignment (p : Parser) (text) (a : assignments.Assignment) :
    Work p.tree p.stack 10 (assignments.Parser.finish_assignment p text a) := by
  unfold assignments.Parser.finish_assignment
  repeat' charge_step (first
    | apply recover_targets | apply add_targets | apply new_body | apply put_declaration)

end RustM4.ParserRoom.Meter
