import Proofs.M4.AssignmentHeld

/-! Publishing an assignment consumes the pending reservation exactly
once, including the paths that report a count warning. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open declarations

theorem finish_assignment {p q : Parser} {text} {a : assignments.Assignment}
    (h : Held p.tree p.stack (.Body (.Assignment a)))
    (run : assignments.Parser.finish_assignment p text a = .ok q) : Protected q := by
  rw [assignments.Parser.finish_assignment] at run
  obtain ⟨⟨collects,p1⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,p2⟩,add,run⟩ := returned run
  have mid : Held p2.tree p2.stack (.Body (.Assignment a)) :=
    (h.advance (recover_targets _ _ _ recover)).advance (add_targets _ _ _ _ _ add)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  obtain ⟨xs,prior,ok⟩ := mid
  have ready := (ok.keep (body make)).attach decl
  cases written
  · cases Result.ok_injective run; exact ⟨xs,prior,ready⟩
  cases distinct
  · cases Result.ok_injective run; exact ⟨xs,prior,ready⟩
  obtain ⟨count,_,run⟩ := returned run
  cases count
  · cases Result.ok_injective run; exact ⟨xs,prior,ready⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    cases collects
    case true => cases Result.ok_injective run;exact ⟨xs,prior,ready⟩
    simp only [Bool.false_eq_true,↓reduceIte] at run
    split at run
    case isFalse => cases Result.ok_injective run;exact ⟨xs,prior,ready⟩
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨xs,prior,ready⟩

end RustM4.ParserRoom.Targets.Pass
