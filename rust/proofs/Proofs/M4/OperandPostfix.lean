import Proofs.M4.OperandOpening
import Proofs.M4.OperandNames
import Proofs.M4.OperandPrecedence

/-! A postfix continuation may enter a nested argument, index or
dot. Its receiver already occupies a slot before any of these can
write new expressions. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

theorem dot {receiver token} (current : Valid p) :
    Check (expression.Parser.dot p receiver token) := by
  intro q run
  rw [expression.Parser.dot] at run
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' false =>
    obtain ⟨decl,_,run⟩ := returned run
    cases decl
    case true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact current
  case' true =>
    obtain ⟨leads,_,run⟩ := returned run
    cases leads
    case' true =>
      obtain ⟨decl,_,run⟩ := returned run
      cases decl
      case true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact current
  all_goals
    obtain ⟨⟨o,u⟩,named,run⟩ := returned run
    obtain ⟨mid,found⟩ := dot_name named current
    cases o with
    | none => cases Result.ok_injective run; exact mid
    | some pair =>
      have low := found pair rfl
      rcases pair with ⟨_,_⟩
      obtain ⟨_,get,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨supply,route,run⟩ := returned run
      have slot : SupplyOk u.tree supply := by
        split at route <;> cases Result.ok_injective route
        all_goals exact ⟨(read get).1,low⟩
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact arguments mid slot _ run
      exact call_result run mid slot

private theorem again (h : Valid p) (inside : Inside p.tree n)
    (call : Parser.expression p .Postfix = .ok q) : Valid q ∧ Inside q.tree n := by
  rw [Parser.expression] at call
  obtain ⟨_,step,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨h.push step trivial,inside⟩

theorem postfix_step (current : Valid p) : Check (expression.Parser.postfix p) := by
  intro q run
  rw [expression.Parser.postfix] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact current
  obtain ⟨t,_,run⟩ := returned run
  obtain ⟨n,answer,run⟩ := returned run
  have atId := last current answer
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      exact spread (again current atId push).1 _ run
    cases Result.ok_injective run;exact current
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      obtain ⟨wait,live⟩ := again current atId push
      exact arguments wait (by exact live) _ run
    cases Result.ok_injective run;exact current
  case LBracket =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact current
    obtain ⟨_,push,run⟩ := returned run
    obtain ⟨wait,live⟩ := again current atId push
    exact brackets wait (by simpa using live) _ run
  case Colon =>
    obtain ⟨u,push,run⟩ := returned run
    have still := (again current atId push).1
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨m,remove,run⟩ := returned run
    have live := strip {u with input := r} n m remove
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨v,plan,run⟩ := returned run
        have wait : Valid v := by
          refine schedule ?_ ?_ v plan
          · exact still
          exact live
        exact expr wait (by trivial) run
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact still.store ⟨.refl _,live⟩
  case Dot =>
    obtain ⟨u,push,run⟩ := returned run
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    have still := (again current atId push).1
    exact dot (p := {u with input := r}) still _ run
  case Tilde =>
    obtain ⟨_,push,run⟩ := returned run
    exact reject_grace (again current atId push).1 _ run
  all_goals cases Result.ok_injective run;exact current

end RustM4.ParserRoom.Operands
