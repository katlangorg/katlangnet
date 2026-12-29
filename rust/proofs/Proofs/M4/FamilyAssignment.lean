import Proofs.M4.FamilyPatterns

/-! The target loop does not add a group. The subsequent assignment
callback can be suspended while the right side is parsed. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem assignment_target (p : Parser) (text) :
    Stays p.tree p.declarations.tables.val p.stack (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' family_step

private theorem targets (text id) : ∀ r t v (d : declarations.Declarations) s o,
    Stays t d.tables.val s (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays t d.tables.val s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Flow.refl _ _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Flow t d.tables.val s u.tree u.declarations.tables.val u.stack := assignment_target _ _ _ read
  have append : Flow u.tree u.declarations.tables.val u.stack a u.declarations.tables.val u.stack := push_pattern _ push
  exact (before.trans append).trans (ih _ _ _ _ _ _ out run)

theorem assignment (p : Parser) (text) (scope : declarations.ScopeState)
    :
    Stays p.tree p.declarations.tables.val p.stack (declarations.assignments.Parser.assignment p text scope) := by
  intro q run text' start
  rw [declarations.assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have first : Flow p.tree p.declarations.tables.val p.stack b p.declarations.tables.val p.stack := pattern_vector _ alloc
  have next : Flow b p.declarations.tables.val p.stack p1.tree p1.declarations.tables.val p1.stack := assignment_target {p with tree := b} _ _ read
  have add : Flow p1.tree p1.declarations.tables.val p1.stack t1 p1.declarations.tables.val p1.stack := push_pattern _ put
  have rest : Flow t1 p1.declarations.tables.val p1.stack t c.tables.val s := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨p3,push,run⟩ := returned run
  have pending := ((first.trans next).trans add).trans rest start
  have allocated := pending.keep (bundle rows)
  rw [Parser.body] at push
  obtain ⟨_,insert,push⟩ := returned push
  cases Result.ok_injective push
  exact expr _ _ q run (allocated.push insert rfl fun _ => trivial)

end RustM4.ParserRoom.Registry.Pass
