import Proofs.M4.BlockOperand

/-! Every primary expression returns a usable node, schedules the
appropriate delimiter or starts an operator. Literal and recovery
nodes cannot introduce a stored block address. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem literal {f : raw.Form} {t : lexer.Token}
    (call : grammar.text_form t = .ok f) : ∀ i pos, f = .Spread i pos → False := by
  rw [grammar.text_form] at call
  cases h : t.payload <;> simp [h] at call
  cases call
  intro _ _ eq
  cases eq

set_option maxHeartbeats 960000 in
theorem primary (p : Parser) : Launch p.tree p.stack (grammar.Parser.primary p) := by
  intro q run start
  rw [grammar.Parser.primary] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false => have state := start
  case' true =>
    obtain ⟨⟨b,s⟩,recover,run⟩ := returned run
    have state := recover_operand p recover start
    cases b
    case true => cases Result.ok_injective run;exact state
    simp only [Bool.false_eq_true,↓reduceIte] at state
  all_goals
    obtain ⟨t,_,run⟩ := returned run
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases h : t.payload <;> rw [h] at run
      · simp at run
      · exact plain run state (fun _ h => nomatch h) fun _ _ h => nomatch h
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      exact plain run state (Shells.Pass.literal make) (literal make)
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact plain run state (fun _ h => nomatch h) fun _ _ h => nomatch h
    case Identifier | Tilde => exact identifier _ _ run state
    case Star => exact initial_star _ _ _ run state
    case KeywordNot =>
      obtain ⟨_,_,run⟩ := returned run
      exact prefix_not _ _ run state
    case LParen | LBrace => exact delimited _ _ _ run state
    case LBracket => exact brackets _ _ _ run state
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact junk _ _ _ _ run state
    case KeywordOpen | Semicolon | Colon => exact junk _ _ _ _ run state
    all_goals exact unexpected _ _ _ run state

end RustM4.ParserRoom.Blocks.Expr
