import Proofs.M4.ExtentDot

/-! The postfix callback retains the current result. Entering
a delimiter or a recovered selector suspends the callback and
requires a newly completed result. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Expr

open Targets.Pass (View)
open Blocks (consumes produces)

private theorem again (h : Carry p.tree p.stack)
    (call : Parser.expression p .Postfix = .ok q) : Carry q.tree q.stack :=
  queue h call rfl rfl trivial le_rfl

theorem postfix_step (p : Parser) : Continue p (expression.Parser.postfix p) := by
  intro q run current
  rw [expression.Parser.postfix] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact current.active
  obtain ⟨t,_,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      exact postfix_spread run (again current push)
    cases Result.ok_injective run;exact current.active
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      refine arguments _ _ ?_ _ run ((again current push).less (Nat.zero_le _))
      exact trivial
    cases Result.ok_injective run;exact current.active
  case LBracket =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact current.active
    obtain ⟨_,push,run⟩ := returned run
    exact brackets _ _ _ run ((again current push).less (Nat.zero_le _))
  case Colon =>
    obtain ⟨u,push,run⟩ := returned run
    have still := again current push
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨v,plan,run⟩ := returned run
        have wait : Wait v.tree v.stack := by
          refine queue (i := 0) ?_ plan rfl rfl trivial le_rfl
          exact still.less (Nat.zero_le _)
        exact Tail.active (queue wait run rfl rfl trivial le_rfl)
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact Tail.active still
  case Dot =>
    obtain ⟨u,push,run⟩ := returned run
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    have still := again current push
    exact dot {u with input := r} _ _ _ run still
  case Tilde =>
    obtain ⟨_,push,run⟩ := returned run
    exact reject_grace _ _ run (again current push)
  all_goals cases Result.ok_injective run;exact current.active

end Expr

end RustM4.ParserRoom.Extent
