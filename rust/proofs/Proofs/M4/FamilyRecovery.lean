import Proofs.M4.FamilyAssignment

/-! Repairs to collector modes and additions to the diagnostic
catalogue leave the ordered family list unchanged. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

private theorem restore (id n) : ∀ t first excess i,
    Returns (fun out => Keeps t out.1)
      (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Keeps t out.1) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i out run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact Keeps.refl _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Keeps.trans ?_ (ih a pos b j out run)
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact Keeps.refl _
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact rebind write
  all_goals cases Result.ok_injective adjust;exact Keeps.refl _

theorem recover_targets (p : Parser) (id) :
    Stays p.tree p.declarations.tables.val p.stack (assignments.Parser.recover_targets p id) := by
  intro q run
  rw [assignments.Parser.recover_targets] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨⟨t,first,excess⟩,loop,run⟩ := returned run
  have mid : Keeps p.tree t := restore id n _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,adjust,run⟩ := returned run
  cases Result.ok_injective run
  cases excess
  · cases Result.ok_injective adjust;exact fun {_} ok => ok.keep mid
  obtain ⟨_,_,adjust⟩ := returned adjust
  cases Result.ok_injective adjust
  exact fun {_} ok => ok.keep mid

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Stays p.tree p.declarations.tables.val p.stack (assignments.Parser.add_targets_loop p text table id names distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i, Stays p.tree p.declarations.tables.val p.stack (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i out run t ok
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,d⟩,intern,run⟩ := returned run
  obtain ⟨⟨sym,back⟩,lookup,run⟩ := returned run
  obtain ⟨⟨r,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have up := (symbol intern).trans (mark (y := {sym with property := true}) lookup rfl)
  exact ih {p with input := r,declarations := back {sym with property := true}} _ _ _ out run
    (ok.tables up)

theorem add_targets (p : Parser) (text table id) :
    Stays p.tree p.declarations.tables.val p.stack (assignments.Parser.add_targets p text table id) := by
  unfold assignments.Parser.add_targets
  repeat' first | apply add_bindings | family_step

end RustM4.ParserRoom.Registry.Pass
