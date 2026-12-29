import Proofs.M4.DotNames
import Proofs.M4.ExpressionClose

/-! A member supply carries the exact spelling returned by dot_name.
A spread receiver supplies an ordinary call and a fresh argument list. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.expression

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem dot {n t} (ok : Safe w d p)
    (run : Parser.dot p n t = .ok q) : Safe w d q := by
  rw [Parser.dot] at run
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' true =>
    obtain ⟨leads,_,run⟩ := returned run
    cases leads
  case' false | true.true =>
    obtain ⟨decl,_,run⟩ := returned run
    cases decl
    case true =>
      obtain ⟨⟨bad,_⟩,stand,run⟩ := returned run
      have tape := (ok.tape.stand_in stand).1
      obtain ⟨r,adjust,run⟩ := returned run
      have valid : SameTape w r := by
        cases bad
        · obtain ⟨_,_,adjust⟩ := returned adjust
          exact tape.error adjust
        cases Result.ok_injective adjust;exact tape
      obtain ⟨_,own,run⟩ := returned run
      cases Result.ok_injective run
      exact ok.input (valid.own own)
  all_goals
    obtain ⟨⟨o,_⟩,read,run⟩ := returned run
    obtain ⟨state,source⟩ := ok.dot_name read
    cases o with
    | none => cases Result.ok_injective run;exact state
    | some pair =>
      obtain ⟨spelling,fallback⟩ := pair
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨spread,_,run⟩ := returned run
      obtain ⟨s,choose,run⟩ := returned run
      have valid : SupplyName w.text s := by
        cases spread
        · cases Result.ok_injective choose;exact source _ _ rfl
        cases Result.ok_injective choose;trivial
      obtain ⟨call,_,run⟩ := returned run
      cases call
      · exact state.complete_call (s := s) (args := none) (pos := t.span) run valid (by simp)
      exact state.arguments valid run

end RustM4.ParserRoom.Safe
