import Proofs.M4.OperandHoles
import Proofs.M4.OperandOpening

/-! Every primary expression, including a placeholder introduced
during recovery, preserves the bounds on operands. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}


theorem text {token f} (call : grammar.text_form token = .ok f) : Children a f := by
  rw [grammar.text_form] at call
  cases h : token.payload <;> rw [h] at call
  · simp at call
  · simp at call
  cases Result.ok_injective call
  exact trivial

set_option maxHeartbeats 960000 in
theorem primary (start : Valid p) : Check (grammar.Parser.primary p) := by
  intro q run
  rw [grammar.Parser.primary] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false => have state := start
  case' true =>
    obtain ⟨⟨b,s⟩,recover,run⟩ := returned run
    have state := recover_operand recover start
    cases b
    case true => cases Result.ok_injective run;exact state
  all_goals
    obtain ⟨t,_,run⟩ := returned run
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases h : t.payload <;> rw [h] at run
      · simp at run
      · refine yield_node ?_ ?_ q run <;> first | exact state | trivial
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      refine yield_node ?_ ?_ q run
      · exact state
      exact text make
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      refine yield_node ?_ ?_ q run <;> first | exact state | trivial
    case Identifier | Tilde => exact identifier state _ run
    case Star => exact initial_star state _ run
    case KeywordNot =>
      obtain ⟨_,_,run⟩ := returned run
      exact prefix_not (by exact state) _ run
    case LParen | LBrace => refine delimited state ?_ q run; trivial
    case LBracket => refine brackets state ?_ q run; simp
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact junk state _ run
    case KeywordOpen | Semicolon | Colon => exact junk state _ run
    all_goals exact unexpected state _ run

end RustM4.ParserRoom.Operands
