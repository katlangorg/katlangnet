import Proofs.M4.UseAdopt

/-! A property and a clause both consume their own protected body.
The marker and the post-append checks cannot release it again. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

open declarations

variable {xs : List Action}

theorem property {p q : Parser} {text scope spelling pub marker rows}
    (ok : Safe ⟨p.tree,(.Body (.Property scope spelling pub marker rows) :: xs),[]⟩)
    (run : declarations.Parser.property p text scope spelling pub marker rows = .ok q) :
    Safe ⟨q.tree,xs,[]⟩ ∧ q.stack = p.stack := by
  rw [declarations.Parser.property.eq_def] at run
  obtain ⟨⟨i,u⟩,make,run⟩ := returned run
  obtain ⟨mid,stack⟩ := Uses.output_body ok (by exact .head _) make
  obtain ⟨⟨v,_⟩,adjust,run⟩ := returned run
  have same : v.tree = u.tree ∧ v.stack = u.stack := by
    cases marker
    · cases Result.ok_injective adjust;exact ⟨rfl,rfl⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact ⟨rfl,rfl⟩
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  have body : Ready v.tree xs i.val := by rw [same.1];exact mid
  exact ⟨body.emit (declare put) (declaration put).1 (declaration put).2,
    same.2.trans stack⟩

theorem finish_clause {p q : Parser} {pending}
    (ok : Safe ⟨p.tree,(.Body (.Clause pending) :: xs),[]⟩)
    (run : groups.Parser.finish_clause p pending = .ok q) :
    Safe ⟨q.tree,xs,[]⟩ ∧ q.stack = p.stack := by
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,u⟩,create,run⟩ := returned run
  obtain ⟨mid,stack⟩ := Uses.output_body ok (by exact .head _) create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,back⟩,changeGroup,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,push,run⟩ := returned run
  have up : Addition u.tree (back {clauses with branches,marker}) [id.val] :=
    edit changeGroup (by simp [Registry.arms,Host.pushedAny push])
  obtain ⟨nodes,links⟩ := mutation changeGroup {clauses with branches,marker}
  have saved := mid.emit up nodes links
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ⟨saved,stack⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨saved,stack⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ⟨saved,stack⟩
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact ⟨saved,stack⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨saved,stack⟩

end RustM4.ParserRoom.Uses
