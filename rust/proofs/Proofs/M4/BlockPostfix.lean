import Proofs.M4.BlockDot

/-! A postfix continuation either retains the receiver or yields
another available result. Error recovery for a retired selection can
return the operand reached by stripping nested spreads. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem postfix_step (p : Parser) : Continue p (expression.Parser.postfix p) := by
  intro q run current
  rw [expression.Parser.postfix] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact current.active
  obtain ⟨t,_,run⟩ := returned run
  obtain ⟨n,last,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      exact postfix_spread run (current.expr push rfl rfl rfl rfl) (last_saved last push)
    cases Result.ok_injective run;exact current.active
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      exact arguments _ _ _ run (current.tail.expr push rfl rfl rfl rfl)
    cases Result.ok_injective run;exact current.active
  case LBracket =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact current.active
    obtain ⟨_,push,run⟩ := returned run
    exact brackets _ _ _ run (current.tail.expr push rfl rfl rfl rfl)
  case Colon =>
    obtain ⟨u,push,run⟩ := returned run
    have still := current.expr push rfl rfl rfl rfl
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨_,remove,run⟩ := returned run
    have saved := last_saved last push
    have reduced := strip (p := {u with input := r}) remove still saved
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,plan,run⟩ := returned run
        have wait := Tail.expr plan still.tail rfl rfl rfl rfl
        exact Tail.active (Tail.expr run wait rfl rfl rfl rfl)
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact Carry.active reduced
  case Dot =>
    obtain ⟨u,push,run⟩ := returned run
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    have still := current.expr push rfl rfl rfl rfl
    exact dot {u with input := r} _ _ _ run still
  case Tilde =>
    obtain ⟨_,push,run⟩ := returned run
    exact reject_grace _ _ run (current.expr push rfl rfl rfl rfl)
  all_goals cases Result.ok_injective run;exact current.active

end RustM4.ParserRoom.Blocks.Expr
