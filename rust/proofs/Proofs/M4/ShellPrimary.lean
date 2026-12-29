import Proofs.M4.ShellOperand

/-! Literal forms cannot produce a block. Delimiters use their allocated scope. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem literal {f : raw.Form} {t : lexer.Token}
    (call : grammar.text_form t = .ok f) : ∀ i, f = .Block i → False := by
  rw [grammar.text_form] at call
  cases h : t.payload <;> simp [h] at call
  cases call
  intro _ eq
  cases eq

theorem plain_at {p q : Parser} {f span chain}
    (call : expression.Parser.yield_node p f span chain = .ok q)
    (absent : ∀ i, f = .Block i → False) : Moves p.tree p.stack q.tree q.stack :=
  plain _ _ _ absent _ call

set_option maxHeartbeats 960000 in
theorem primary (p : Parser) : Stays p.tree p.stack (grammar.Parser.primary p) := by
  intro q run
  rw [grammar.Parser.primary] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false => have state := Moves.refl p.tree p.stack
  case' true =>
    obtain ⟨⟨b,s⟩,recover,run⟩ := returned run
    have state : Moves p.tree p.stack s.tree s.stack := recover_operand p _ recover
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
      · exact (by have h := plain_at run (fun _ h => nomatch h); exact h)
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      have wrote := plain _ _ _ (literal make) _ run
      exact wrote
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact (by have h := plain_at run (fun _ h => nomatch h); exact h)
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

end RustM4.ParserRoom.Shells.Pass
