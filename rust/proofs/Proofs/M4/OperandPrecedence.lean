import Proofs.M4.OperandOperators

/-! A continuation saves the checked left operand. Extending a
comparison keeps that first operand while each new link records
the current right operand. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

theorem power (ok : Valid p) : Check (expression.Parser.power p) := by
  intro q run
  rw [expression.Parser.power] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨_,save,run⟩ := returned run
  have wait := expr (p := {p with input := r}) ok (by exact last ok answer) save
  exact expr wait (by trivial) run

theorem operators {min} (ok : Valid p) : Check (expression.Parser.operators p min) := by
  intro q run
  rw [expression.Parser.operators] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ok
  split at run
  · cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨lhs,answer,run⟩ := returned run
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨mid,save,run⟩ := returned run
  have wait := expr (p := {p with input := r}) ok (by trivial) save
  have valid : Inside mid.tree lhs := by
    rw [Parser.expression] at save
    obtain ⟨_,_,save⟩ := returned save
    cases Result.ok_injective save
    exact last (p := p) ok answer
  obtain ⟨v,push,run⟩ := returned run
  have ready : Valid v := by
    split at push <;> exact expr wait (by exact valid) push
  obtain ⟨_,_,run⟩ := returned run
  exact expr ready (by trivial) run

theorem compare {left prev depth op} (ok : Valid p) (inside : Inside p.tree left) :
    Check (expression.Parser.comparison p left prev depth op) := by
  intro q run
  rw [expression.Parser.comparison.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨r,t,w,c,s,o,lhs,_,_⟩,first,run⟩ := returned run
  have mid : State t s o ∧ Inside t lhs := by
    cases prev
    · obtain ⟨⟨_,u⟩,get,first⟩ := returned first
      obtain ⟨⟨_,_⟩,make,first⟩ := returned first
      obtain ⟨_,there,first⟩ := returned first
      cases Result.ok_injective first
      obtain ⟨tree,stack,result,_⟩ := operand get
      have valid : Valid u := by rwa [Valid,tree,stack,result]
      exact ⟨valid.move (chain make),(read there).1⟩
    cases Result.ok_injective first
    exact ⟨ok,inside⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,get,run⟩ := returned run
  obtain ⟨a,add,run⟩ := returned run
  obtain ⟨tree,stack,result,rhs⟩ := operand get
  have valid : Valid u := by rw [Valid,tree,stack,result];exact mid.1
  have write := link add (fun _ => by rw [tree];exact rhs)
  have wait := valid.move write
  have live : Inside a lhs := mid.2.later (by rw [←show u.tree = t from tree];exact write.grows)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨j,save,run⟩ := returned run
      have pending : Valid j := by
        refine schedule ?_ ?_ j save
        · exact wait
        exact live
      exact expr pending (by trivial) run
  all_goals exact chained (p := {u with tree := a}) wait (by exact live) _ run

theorem more {lines} (ok : Valid p) : Check (expression.Parser.more p out lines) := by
  intro q run
  rw [expression.Parser.more.eq_def] at run
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨t,putAt,run⟩ := returned run
  have next := ok.move (put putAt (fun _ => last ok answer))
  refine (show Check _ from ?_) q run
  repeat' operand_step

end RustM4.ParserRoom.Operands
