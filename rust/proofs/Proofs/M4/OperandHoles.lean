import Proofs.M4.OperandNames

/-! A recovered operand leaves a valid result, including when
the parser inserts a placeholder without consuming a token. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}


theorem junk {t issue} (ok : Valid p) :
    Check (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' first | (apply placeholder;assumption) | operand_step

theorem unexpected {t} (ok : Valid p) :
    Check (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' first | (apply placeholder;assumption) | operand_step

theorem initial_star {t} (ok : Valid p) :
    Check (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' first | (apply placeholder;assumption) | operand_step

set_option maxHeartbeats 960000 in
theorem recover_operand {b} (run : grammar.Parser.recover_operand p = .ok (b,q))
    (ok : Valid p) : Valid q := by
  rw [grammar.Parser.recover_operand] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨ending,_,run⟩ := returned run
  obtain ⟨begins,_,run⟩ := returned run
  cases begins
  case' false =>
    cases ending
    case' false =>
      obtain ⟨forced,_,run⟩ := returned run
      cases forced
      case' false =>
        obtain ⟨continues,_,run⟩ := returned run
        cases continues
    case' true | false.true | false.false.true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨bad,_⟩,_,run⟩ := returned run
      cases bad
      case some =>
        obtain ⟨_,hole,run⟩ := returned run
        cases Result.ok_injective run
        exact placeholder (by exact ok) _ hole
  all_goals
    obtain ⟨star,_,run⟩ := returned run
    cases star
    case' true => try cases ending
    all_goals
      first
      | (obtain ⟨_,_,run⟩ := returned run
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact placeholder (by exact ok) _ hole)
      | (obtain ⟨decl,_,run⟩ := returned run
         cases decl
         · cases Result.ok_injective run;exact ok
         obtain ⟨⟨o,_⟩,_,run⟩ := returned run
         cases o
         · obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,hole,run⟩ := returned run
           cases Result.ok_injective run
           exact placeholder (by exact ok) _ hole
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact placeholder (by exact ok) _ hole)

end RustM4.ParserRoom.Operands
