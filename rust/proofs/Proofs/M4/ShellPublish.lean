import Proofs.M4.ShellRecovery

/-! The declaration's holder is exactly the body just allocated for
its output bundle. Count diagnostics happen after the declaration. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem finish_assignment (p : Parser) (text) (a : assignments.Assignment)
    (writer : Free p.tree a.scope.body.val) :
    Stays p.tree p.stack (assignments.Parser.finish_assignment p text a) := by
  intro q run start
  rw [assignments.Parser.finish_assignment] at run
  obtain ⟨⟨collects,p1⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,p2⟩,add,run⟩ := returned run
  have mid : Moves p.tree p.stack p2.tree p2.stack :=
    Moves.trans (recover_targets p _ _ recover) (add_targets p1 _ _ _ _ add)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  have valid := mid.old start writer
  have ready := mid.trans (((allocate make).assign decl valid).moves p2.stack)
  cases written
  · cases Result.ok_injective run; exact ready start
  cases distinct
  · cases Result.ok_injective run; exact ready start
  obtain ⟨count,_,run⟩ := returned run
  cases count
  · cases Result.ok_injective run; exact ready start
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    cases collects
    case true => cases Result.ok_injective run;exact ready start
    simp only [Bool.false_eq_true,↓reduceIte] at run
    split at run
    case isFalse => cases Result.ok_injective run;exact ready start
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ready start

end RustM4.ParserRoom.Shells.Pass
