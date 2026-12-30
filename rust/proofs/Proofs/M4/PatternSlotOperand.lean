import Proofs.M4.PatternSlotTokens

/-! Recovery placeholders preserve all registered lists. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

set_option maxHeartbeats 960000 in
theorem recover_operand (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.recover_operand p) := by
  intro out run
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
        have h := placeholder _ _ _ hole
        exact h
  all_goals
    obtain ⟨star,_,run⟩ := returned run
    cases star
    case' true => try cases ending
    all_goals
      first
      | (obtain ⟨_,_,run⟩ := returned run
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         have h := after_token _ _ _ hole
         exact h)
      | (obtain ⟨decl,_,run⟩ := returned run
         cases decl
         · cases Result.ok_injective run;exact Stage.refl _ _
         obtain ⟨⟨o,_⟩,_,run⟩ := returned run
         cases o
         · obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,hole,run⟩ := returned run
           cases Result.ok_injective run
           have h := after_token _ _ _ hole
           exact h
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         have h := placeholder _ _ _ hole
         exact h)

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem recover_operand (p : Parser) :
    Stays p.tree p.stack (grammar.Parser.recover_operand p) :=
  fun q get => (Claims.Pass.recover_operand p q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
