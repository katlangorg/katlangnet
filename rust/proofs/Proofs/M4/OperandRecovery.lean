import Proofs.M4.ExpressionStart

/-! Missing operands can be left to the next declaration, consume
one or two stand-ins, report a missing product, or publish a hole. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.grammar

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

set_option maxHeartbeats 960000 in
theorem recover_operand
    (ok : Safe w d p) :
    Returns (fun pair => Safe w d pair.2) (Parser.recover_operand p) := by
  intro out run
  rw [Parser.recover_operand] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨ending,_,run⟩ := returned run
  obtain ⟨begins,_,run⟩ := returned run
  cases begins
  case' true => have ready := ok
  case' false =>
    cases ending
    case' false =>
      obtain ⟨forced,_,run⟩ := returned run
      cases forced
      case' false =>
        obtain ⟨continues,_,run⟩ := returned run
        cases continues
        case' false => have ready := ok
    case' true | false.true | false.false.true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨bad,_⟩,consume,run⟩ := returned run
      have ready := ok.input (ok.tape.stand_in consume).1
      cases bad
      case some =>
        obtain ⟨_,hole,run⟩ := returned run
        cases Result.ok_injective run
        exact ready.placeholder hole
  all_goals
    obtain ⟨star,_,run⟩ := returned run
    cases star
    case' true => try cases ending
    all_goals
      first
      | (obtain ⟨_,err,run⟩ := returned run
         have state := ready.input (ready.tape.error err)
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact state.after_token hole)
      | (obtain ⟨decl,_,run⟩ := returned run
         cases decl
         · cases Result.ok_injective run;exact ready
         obtain ⟨⟨o,_⟩,stand,run⟩ := returned run
         have state := ready.input (ready.tape.stand_in stand).1
         cases o
         · obtain ⟨_,own,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,err,run⟩ := returned run
           obtain ⟨_,hole,run⟩ := returned run
           cases Result.ok_injective run
           exact (state.input ((state.tape.own own).error err)).after_token hole
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact state.placeholder hole)

end RustM4.ParserRoom.Safe
