import Proofs.M4.ExpressionNames
import Proofs.M4.ExpressionJunk
import Proofs.M4.OperandRecovery

/-! Primary values originate on the same tape before and after
operand recovery. The classified payload supplies the literal's number ID or content span. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.grammar

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem text_payload {t f} (tok : OnTape w t) (kind : t.kind = .StringLiteral)
    (read : text_form t = .ok f) : Argument w.text d f := by
  rw [text_form.eq_def] at read
  cases h : t.payload <;> rw [h] at read
  · simp at read
  · simp at read
  cases Result.ok_injective read
  exact tok.string kind _ h

theorem primary (ok : Safe w d p)
    (run : Parser.primary p = .ok q) : Safe w d q := by
  rw [Parser.primary] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false => have state := ok
  case' true =>
    obtain ⟨⟨b,s⟩,recover,run⟩ := returned run
    have state : Safe w d s := ok.recover_operand _ recover
    cases b
    case true => cases Result.ok_injective run;exact state
  all_goals
    obtain ⟨t,get,run⟩ := returned run
    have token := state.tape.current get
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      cases h : t.payload <;> rw [h] at run
      · simp at run
      · exact (state.input (state.tape.advance take).2).emit run (state.number_index token kind h)
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      exact (state.input (state.tape.advance take).2).emit run (text_payload token kind make)
    case Identifier | Tilde => exact state.identifier_expr run
    case Star => exact state.initial_star run
    case KeywordNot =>
      obtain ⟨_,err,run⟩ := returned run
      exact (state.input (state.tape.error err)).prefix_not run
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact (state.input (state.tape.advance take).2).emit run trivial
    case LParen | LBrace => exact state.delimited run trivial
    case LBracket => exact state.brackets run
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact state.junk run
    case KeywordOpen | Semicolon | Colon => exact state.junk run
    all_goals exact state.unexpected run

end RustM4.ParserRoom.Safe
