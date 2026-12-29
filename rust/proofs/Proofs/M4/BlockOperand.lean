import Proofs.M4.BlockIdentifier
import Proofs.M4.BlockUnary

/-! A recovered operand returns immediately only when recovery has
produced a new expression. Otherwise the ordinary primary still runs. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem junk (p : Parser) (t issue) :
    Launch p.tree p.stack (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' produce_step

theorem unexpected (p : Parser) (t) :
    Launch p.tree p.stack (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' produce_step

theorem initial_star (p : Parser) (t) :
    Launch p.tree p.stack (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' produce_step

set_option maxHeartbeats 960000 in
theorem recover_operand (p : Parser) {b q} (run : grammar.Parser.recover_operand p = .ok (b,q))
    (ok : Tail p.tree p.stack true) : if b then Active q else Tail q.tree q.stack true := by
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
        exact h ok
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
         exact h ok)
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
           have h := after_token _ _ _ hole
           exact h ok
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         have h := placeholder _ _ _ hole
         exact h ok)

end RustM4.ParserRoom.Blocks.Expr
