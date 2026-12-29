import Proofs.M4.AssignmentSchedule

/-! Recover duplicate collectors in place. The name catalogue admits
duplicates for diagnosis, independently of target-list identity. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open declarations

variable {a b : raw.Tree} {s u : Stack} {x : Action}

def Held (a : raw.Tree) (s : Stack) (x : Action) :=
  ∃ xs, Machine.Pending s xs ∧ Guarded a (x :: xs)

theorem Held.advance (h : Held a s x) (flow : Flow a s b u) : Held b u x := by
  obtain ⟨xs,prior,ok⟩ := h
  obtain ⟨ys,state,saved,idle⟩ := flow.stack _ prior
  exact ⟨ys,state,(ok.keep flow.tree).exchange
    (by rw [List.flatMap_cons,List.flatMap_cons,saved])
    (by rw [List.flatMap_cons,List.flatMap_cons,idle])⟩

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
  case isFalse => cases Result.ok_injective run;exact .refl _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Keeps.trans ?_ (ih a pos b j out run)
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
    Stays p.tree p.stack (assignments.Parser.recover_targets p id) := by
  intro q run
  rw [assignments.Parser.recover_targets] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨⟨t,first,excess⟩,loop,run⟩ := returned run
  have mid := restore id n _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,adjust,run⟩ := returned run
  cases Result.ok_injective run
  cases excess
  · cases Result.ok_injective adjust;exact ⟨mid,.refl _⟩
  obtain ⟨_,_,adjust⟩ := returned adjust
  cases Result.ok_injective adjust
  exact ⟨mid,.refl _⟩

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Stays p.tree p.stack (assignments.Parser.add_targets_loop p text table id names distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i, Stays p.tree p.stack (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  repeat' first | apply ih | frame_step

theorem add_targets (p : Parser) (text table id) :
    Stays p.tree p.stack (assignments.Parser.add_targets p text table id) := by
  unfold assignments.Parser.add_targets
  repeat' first | apply add_bindings | frame_step

end RustM4.ParserRoom.Targets.Pass
