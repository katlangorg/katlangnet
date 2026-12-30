import Proofs.M4.PatternSlotItems

/-! Assignment targets extend a dedicated list with bindings.
Their RHS callback carries no new nested list. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem binding_target (p : Parser) (text) :
    Balanced p.tree p.stack (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' budget_step

private theorem targets (text id) : ∀ r t v d s o,
    Balanced t s (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Balanced t s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Stage.refl _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Funded t s u.tree u.stack := binding_target _ _ _ read
  have append : Funded u.tree u.stack a u.stack := (inserted push trivial).flow _
  exact (before.trans append).trans (ih _ _ _ _ _ _ out run)

theorem assignment (p : Parser) (text) (scope : declarations.ScopeState) :
    Balanced p.tree p.stack (declarations.assignments.Parser.assignment p text scope) := by
  intro q run
  rw [declarations.assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have first : Funded p.tree p.stack b p.stack := pattern_vector _ alloc
  have next : Funded b p.stack p1.tree p1.stack := binding_target {p with tree := b} _ _ read
  have add : Funded p1.tree p1.stack t1 p1.stack := (inserted put trivial).flow _
  have rest : Funded t1 p1.stack t s := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨p3,push,run⟩ := returned run
  have mid := (((first.trans next).trans add).trans rest).trans ((bundle rows).flow s)
  have queued := plan _ _ (by exact trivial) rfl p3 push
  exact (mid.trans queued).trans (expr p3 _ q run)

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem assignment_target (p : Parser) (text) :
    Stays p.tree p.stack (declarations.assignments.Parser.assignment_target p text) :=
  fun q get => (Claims.Pass.binding_target p text q get).toFlow

theorem assignment (p : Parser) (text) (scope : declarations.ScopeState) :
    Stays p.tree p.stack (declarations.assignments.Parser.assignment p text scope) :=
  fun q get => (Claims.Pass.assignment p text scope q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
