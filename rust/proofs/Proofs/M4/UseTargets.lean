import Proofs.M4.UsePatterns

/-! An assignment's output cannot be adopted as the body of a clause
or property. Its list is scheduled without reserving that output. -/

namespace RustM4.ParserRoom.Uses.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem assignment_target (p : Parser) (text) :
    Stays p.tree p.stack (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' silent_step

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
    :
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
  obtain ⟨_,push,run⟩ := returned run
  have last : Moves b p.stack t2 s :=
    ((next.trans add).trans rest).trans (keep (Pass.rows rows) _)
  have scheduled := (first.trans last) start
  exact Tail.list run (Tail.plan push scheduled rfl rfl (fun _ => rfl))

end RustM4.ParserRoom.Uses.Pass
