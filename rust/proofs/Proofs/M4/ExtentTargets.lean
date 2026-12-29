import Proofs.M4.ExtentPatternTree

/-! A target list stores its fresh output address on the pending
assignment. The loop may change patterns and names before allocation. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations

theorem assignment_target (p : Parser) (text) :
    Stays p.tree p.stack (assignments.Parser.assignment_target p text) := by
  unfold assignments.Parser.assignment_target
  repeat' extent_step

private theorem targets (text id) : ∀ r t v d s o,
    Stays t s (assignments.Parser.assignment_loop r t v d s o text id) := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays t s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o result run ok
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run; exact ok
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have more : Idle u.tree u.stack := assignment_target _ _ _ read ok
  have next : Idle a u.stack := pattern _ push more
  exact ih u.input a u.numbers u.declarations u.stack u.result result run next

theorem assignment (p : Parser) (text scope) :
    Stays p.tree p.stack (assignments.Parser.assignment p text scope) := by
  intro q run start
  rw [assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have first : Idle b p.stack := parameters _ alloc start
  have next : Idle p1.tree p1.stack := assignment_target {p with tree := b} _ _ read first
  have add : Idle t1 p1.stack := pattern _ put next
  have rest : Idle t s := targets text id _ _ _ _ _ _ _ loop add
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  have work := rest.move (bundle rows).stable
  have enqueued := plan work push rfl rfl (next_bundle rows)
  exact queue enqueued run rfl rfl trivial le_rfl

end Pass

end RustM4.ParserRoom.Extent
