import Proofs.M4.UseIdentifier
import Proofs.M4.UseOperand
import Proofs.M4.UseLevel

/-! The primary producer starts a new delimiter or supplies a fresh
literal, spelling or recovery operand to its waiting continuation. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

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
      · exact plain run state (fun _ => ⟨trivial,rfl⟩)
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      exact plain run state (Uses.text make)
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact plain run state (fun _ => ⟨trivial,rfl⟩)
    case Identifier | Tilde => exact identifier _ _ run state
    case Star => exact initial_star _ _ _ run state
    case KeywordNot =>
      obtain ⟨_,_,run⟩ := returned run
      exact prefix_not _ _ run state
    case LParen | LBrace =>
      obtain ⟨_,stack,ok,t⟩ := state
      exact delimited run stack ok t trivial
    case LBracket =>
      obtain ⟨_,stack,ok,t⟩ := state
      exact brackets run stack ok t (by simp)
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact junk _ _ _ _ run state
    case KeywordOpen | Semicolon | Colon => exact junk _ _ _ _ run state
    all_goals exact unexpected _ _ _ run state

end RustM4.ParserRoom.Uses.Expr
