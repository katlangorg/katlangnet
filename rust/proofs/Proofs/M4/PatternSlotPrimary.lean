import Proofs.M4.PatternSlotOperand

/-! All primary expressions retain the pending pattern addresses. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

set_option maxHeartbeats 960000 in
theorem primary (p : Parser) : Balanced p.tree p.stack (grammar.Parser.primary p) := by
  intro q run
  rw [grammar.Parser.primary] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false => have state := Stage.refl p.tree p.stack
  case' true =>
    obtain ⟨⟨b,s⟩,recover,run⟩ := returned run
    have state : Funded p.tree p.stack s.tree s.stack := recover_operand p _ recover
    cases b
    case true => cases Result.ok_injective run;exact state
  all_goals
    refine state.trans ?_
    obtain ⟨t,_,run⟩ := returned run
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases h : t.payload <;> rw [h] at run
      · simp at run
      · exact (by have h := yield_node _ _ _ _ _ run; exact h)
      simp at run
    case StringLiteral | KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact (by have h := yield_node _ _ _ _ _ run; exact h)
    case Identifier | Tilde => exact identifier _ _ run
    case Star => exact initial_star _ _ _ run
    case KeywordNot =>
      obtain ⟨_,_,run⟩ := returned run
      exact (by have h := prefix_not _ _ run; exact h)
    case LParen | LBrace => exact delimited _ _ _ run
    case LBracket => exact brackets _ _ _ run
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact junk _ _ _ _ run
    case KeywordOpen | Semicolon | Colon => exact junk _ _ _ _ run
    all_goals exact unexpected _ _ _ run

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem primary (p : Parser) : Stays p.tree p.stack (grammar.Parser.primary p) :=
  fun q get => (Claims.Pass.primary p q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
