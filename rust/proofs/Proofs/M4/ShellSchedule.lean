import Proofs.M4.ShellPatterns

/-! Scheduling a deconstruction preserves the writer's ordinary
address on the stack, including at the end of the comma loop. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem assignment_target (p : Parser) (text) :
    Stays p.tree p.stack (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' shell_step

private theorem targets (text id) : ∀ r t v d s o,
    Stays t s (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays t s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Moves.refl _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Moves t s u.tree u.stack := assignment_target _ _ _ read
  have append : Moves u.tree u.stack a u.stack := push_pattern _ push
  exact (before.trans append).trans (ih _ _ _ _ _ _ out run)

theorem assignment (p : Parser) (text) (scope : declarations.ScopeState)
    (safe : Free p.tree scope.body.val) :
    Stays p.tree p.stack (declarations.assignments.Parser.assignment p text scope) := by
  intro q run start
  rw [declarations.assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have first : Moves p.tree p.stack b p.stack := pattern_vector _ alloc
  have next : Moves b p.stack p1.tree p1.stack := assignment_target {p with tree := b} _ _ read
  have add : Moves p1.tree p1.stack t1 p1.stack := push_pattern _ put
  have rest : Moves t1 p1.stack t s := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨p3,push,run⟩ := returned run
  have last : Moves b p.stack t2 s :=
    ((next.trans add).trans rest).trans ((bundle rows).moves _)
  have clear := (first.trans last).old start safe
  have scheduled : Moves t2 s p3.tree p3.stack := by
    rw [Parser.body] at push
    obtain ⟨_,insert,push⟩ := returned push
    cases Result.ok_injective push
    exact Moves.push _ insert clear
  exact ((first.trans last).trans scheduled).trans (expr p3 _ (by trivial) q run) start

end RustM4.ParserRoom.Shells.Pass
