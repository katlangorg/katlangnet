import Proofs.M4.AssignmentSchedule
import Proofs.M4.OperandPatterns

/-! The first and later targets can add pattern entries. Only the
fresh output list changes the tables tracked by this proof. -/

namespace RustM4.ParserRoom.Operands.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

instance (priority := high) {α β : Type} :
    Register (reader.Reader × raw.Tree × α × β × Stack × Option raw.Node) :=
  ⟨fun _ v => v.2.2.2.2.2⟩

instance (priority := high) {α β γ : Type} :
    Register (reader.Reader × raw.Tree × α × β × Stack × Option raw.Node × γ) :=
  ⟨fun _ v => v.2.2.2.2.2.1⟩

theorem assignment_target (p : Parser) (text) :
    Stays p.tree p.stack p.result (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' frame_step

private theorem targets (text id) : ∀ r t v d s o,
    Stays t s o (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays t s o (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Moves.refl _ _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Moves t s o u.tree u.stack u.result := assignment_target _ _ _ read
  have append : Moves u.tree u.stack u.result a u.stack u.result := push_pattern _ push
  exact (before.trans append).trans (ih _ _ _ _ _ _ out run)

theorem assignment (p : Parser) (text) (scope : declarations.ScopeState) :
    Stays p.tree p.stack p.result (declarations.assignments.Parser.assignment p text scope) := by
  intro q run start
  rw [declarations.assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have first : Moves p.tree p.stack p.result b p.stack p.result := pattern_vector _ alloc
  have next : Moves b p.stack p.result p1.tree p1.stack p1.result := assignment_target {p with tree := b} _ _ read
  have add : Moves p1.tree p1.stack p1.result t1 p1.stack p1.result := push_pattern _ put
  have rest : Moves t1 p1.stack p1.result t s o := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨p3,push,run⟩ := returned run
  have mid := rest (add (next (first start)))
  have scheduled : Valid p3 := by
    refine body ?_ p3 push
    exact mid.move (bundle rows)
  exact expr scheduled (by trivial) run

end RustM4.ParserRoom.Operands.Pass
