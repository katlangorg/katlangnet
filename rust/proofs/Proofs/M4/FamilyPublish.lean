import Proofs.M4.FamilyRecovery

/-! An assignment appends a different kind of declaration. Its count
diagnostics cannot change family order or the pending scopes. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem finish_assignment (p : Parser) (text) (a : assignments.Assignment)
    :
    Stays p.tree p.declarations.tables.val p.stack (assignments.Parser.finish_assignment p text a) := by
  intro q run t start
  rw [assignments.Parser.finish_assignment] at run
  obtain ⟨⟨collects,p1⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,p2⟩,add,run⟩ := returned run
  have mid : Flow p.tree p.declarations.tables.val p.stack p2.tree p2.declarations.tables.val p2.stack :=
    Flow.trans (recover_targets p _ _ recover) (add_targets p1 _ _ _ _ add)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  obtain ⟨xs,prior,slots,tasks,ledger⟩ := (mid start).keep (allocate make)
  have ready := ledger.add decl (by trivial) rfl
  cases written
  · cases Result.ok_injective run; exact ⟨xs,prior,slots,tasks,ready⟩
  cases distinct
  · cases Result.ok_injective run; exact ⟨xs,prior,slots,tasks,ready⟩
  obtain ⟨count,_,run⟩ := returned run
  cases count
  · cases Result.ok_injective run; exact ⟨xs,prior,slots,tasks,ready⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    cases collects
    case true => cases Result.ok_injective run;exact ⟨xs,prior,slots,tasks,ready⟩
    simp only [Bool.false_eq_true,↓reduceIte] at run
    split at run
    case isFalse => cases Result.ok_injective run;exact ⟨xs,prior,slots,tasks,ready⟩
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨xs,prior,slots,tasks,ready⟩

end RustM4.ParserRoom.Registry.Pass
