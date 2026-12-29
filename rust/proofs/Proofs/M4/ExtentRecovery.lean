import Proofs.M4.ExtentTargets

/-! Assignment recovery can replace collectors with binders.
Both this edit and the subsequent symbol table pass preserve the
address saved on the assignment frame. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations

private theorem restore (id n) : ∀ t first excess i,
    Returns (fun out => Stable t out.1)
      (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Stable t out.1) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i result run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact Pays.refl _ _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Pays.trans ?_ (ih a pos b j result run)
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact Pays.refl _ _
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact stable_rebind write
  all_goals cases Result.ok_injective adjust;exact Pays.refl _ _

theorem recover_targets {id bit} (call : assignments.Parser.recover_targets p id = .ok (bit,q)) :
    Stable p.tree q.tree ∧ q.stack = p.stack := by
  rw [assignments.Parser.recover_targets] at call
  obtain ⟨n,_,call⟩ := returned call
  obtain ⟨⟨t,first,excess⟩,loop,call⟩ := returned call
  have mid := restore id n _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,adjust,call⟩ := returned call
  cases Result.ok_injective call
  cases excess
  · cases Result.ok_injective adjust;exact ⟨mid,rfl⟩
  obtain ⟨_,_,adjust⟩ := returned adjust
  cases Result.ok_injective adjust
  exact ⟨mid,rfl⟩

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Returns (fun out => out.2.1 = p.tree ∧ out.2.2.2.2.1 = p.stack)
      (assignments.Parser.add_targets_loop p text table id names distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i,
      Returns (fun out => out.2.1 = p.tree ∧ out.2.2.2.2.1 = p.stack) (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i out run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ⟨rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have next := ih _ _ _ _ out run
  exact next

theorem add_targets {text table id bit}
    (call : assignments.Parser.add_targets p text table id = .ok (bit,q)) :
    q.tree = p.tree ∧ q.stack = p.stack := by
  rw [assignments.Parser.add_targets] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact add_bindings text table id _ _ _ _ _ run

end Pass

end RustM4.ParserRoom.Extent
