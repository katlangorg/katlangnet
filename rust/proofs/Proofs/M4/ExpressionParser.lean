import Proofs.M4.ExpressionPrimary
import Proofs.M4.ExpressionPostfix
import Proofs.M4.ExpressionOperators

/-! The expression-list continuation stores the offset allocated by
its caller. This covers both successful and recovered separators. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.expression

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem more {out : raw.Bundle} {lines} (ok : Safe w d p)
    (small : out.val < Usize.max) (run : Parser.more p out lines = .ok q) : Safe w d q := by
  rw [Parser.more.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  have mid := ok.arena (ok.entries.put put)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case true =>
    obtain ⟨continues,_,run⟩ := returned run
    cases continues
    · cases Result.ok_injective run;exact mid
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    exact (mid.input (ok.tape.advance take).2).push run small
  obtain ⟨semi,_,run⟩ := returned run
  cases semi
  case true =>
    obtain ⟨_,err,run⟩ := returned run
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    have tape := ((ok.tape.error err).advance take).2
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨start,_,run⟩ := returned run
    cases start
    case' true =>
      obtain ⟨decl,_,run⟩ := returned run
      cases decl
      · exact (mid.input tape).push run small
    all_goals
      obtain ⟨_,own,run⟩ := returned run
      cases Result.ok_injective run
      exact mid.input (tape.own own)
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' false =>
    obtain ⟨one,_,run⟩ := returned run
    cases one
    case true => cases Result.ok_injective run;exact mid
  all_goals
    obtain ⟨starts,_,run⟩ := returned run
    cases starts
    · cases Result.ok_injective run;exact mid
    obtain ⟨decl,_,run⟩ := returned run
    cases decl
    · obtain ⟨r,adjust,run⟩ := returned run
      have valid : SameTape w r := by
        first
        | exact ok.tape.unseparated adjust
        | cases Result.ok_injective adjust;exact ok.tape
      exact (mid.input valid).push run small
    cases Result.ok_injective run;exact mid

theorem expressions {x} (ok : Safe w d p)
    (valid : ExpressionSlots w.text x)
    (run : Parser.parse_expression p x = .ok q) : Safe w d q := by
  rw [Parser.parse_expression.eq_def] at run
  cases x with
  | List =>
    obtain ⟨_,plan,run⟩ := returned run
    exact (ok.push plan valid).push run trivial
  | More => exact ok.more valid run
  | Expression => exact ok.begin_expression run
  | Operators => exact ok.operators run
  | Binary => exact ok.binary run
  | Compare => exact ok.comparison run
  | Unary => exact ok.unary run
  | Negate => exact ok.negate run
  | Power => exact ok.power run
  | Postfix => exact ok.postfix_step run
  | Primary => exact ok.primary run
  | Body => exact ok.close_body run valid
  | Brackets => exact ok.close_brackets run valid
  | Retired => exact ok.retired run

end RustM4.ParserRoom.Safe
