import Proofs.M4.ExtentIdentifier
import Proofs.M4.ExtentOpening
import Proofs.M4.ExtentOperand

/-! Literals, identifiers, recovered operands and delimiter
openers each return with the required register balance. -/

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
      · exact yielded run trivial state
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      exact yielded run (Pass.string_form make) state
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact yielded run trivial state
    case Identifier | Tilde => exact identifier _ _ run state
    case Star => exact initial_star _ _ _ run state
    case KeywordNot =>
      obtain ⟨_,_,run⟩ := returned run
      exact prefix_not _ _ run state
    case LParen | LBrace => refine delimited _ _ ?_ _ run state; exact trivial
    case LBracket => exact brackets _ _ _ run state
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact junk _ _ _ _ run state
    case KeywordOpen | Semicolon | Colon => exact junk _ _ _ _ run state
    all_goals exact unexpected _ _ _ run state

end Expr

end RustM4.ParserRoom.Extent
