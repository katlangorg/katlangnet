import Proofs.M4.BundleItems

/-! Only the callback holds the fresh assignment rows. Parsing
or repairing the targets writes to the pattern table. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem queued {p q : Parser} {task} (call : Parser.body p task = .ok q) :
    Step p.tree p.stack q.tree q.stack (held (.Body task)) := by
  rw [Parser.body] at call
  obtain ⟨_,schedule,call⟩ := returned call
  cases Result.ok_injective call
  exact Bundles.push _ schedule

theorem binding_target (p : Parser) (text) :
    Balanced p.tree p.stack (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' bundle_step

private theorem targets (text id) : ∀ r t v d s o,
    Balanced t s (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Balanced t s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Step.refl _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Funded t s u.tree u.stack := binding_target _ _ _ read
  have append : Funded u.tree u.stack a u.stack := push_pattern _ push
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
  have first : Funded p.tree p.stack b p.stack := pattern_vector (a := p.tree) (s := p.stack) (id,b) alloc
  have next : Funded b p.stack p1.tree p1.stack := binding_target {p with tree := b} _ _ read
  have add : Funded p1.tree p1.stack t1 p1.stack := push_pattern (s := p1.stack) t1 put
  have rest : Funded t1 p1.stack t s := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨p3,push,run⟩ := returned run
  have mid := ((first.trans next).trans add).trans rest
  have booked : Funded t s p3.tree p3.stack := allocate rows (queued push)
  exact (mid.trans booked).trans (expr p3 _ q run)

end RustM4.ParserRoom.Bundles.Pass
