import Proofs.M4.PatternSlotTargets

/-! A property and a hidden holder may add a new body and a
declaration. Neither operation creates a clause or a pattern. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem declare {a b i x} (call : raw.Tree.declare a i x = .ok b) : Fixed a b := by
  rw [raw.Tree.declare] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Update.same rfl rfl

theorem output_body (p : Parser) (rows) :
    Balanced p.tree p.stack (declarations.Parser.output_body p rows) := by
  intro out run
  rw [declarations.Parser.output_body] at run
  obtain ⟨single,_,run⟩ := returned run
  cases single
  case' some =>
    obtain ⟨e,_,run⟩ := returned run
    cases k : e.form <;> rw [k] at run
    case Block => cases Result.ok_injective run;exact Stage.refl _ _
  all_goals
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    cases Result.ok_injective run
    exact (body make).flow _

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Balanced p.tree p.stack (declarations.Parser.property p text scope spelling pub marker rows) := by
  rw [declarations.Parser.property.eq_def]
  repeat' first | apply output_body | (apply onTree; intro _ hit; exact declare hit) | budget_step

theorem finish_assign (p : Parser) (text) (a : assignments.Assignment) :
    Balanced p.tree p.stack (assignments.Parser.finish_assignment p text a) := by
  intro q run
  rw [assignments.Parser.finish_assignment] at run
  obtain ⟨⟨collects,p1⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,p2⟩,add,run⟩ := returned run
  have mid : Funded p.tree p.stack p2.tree p2.stack :=
    Stage.trans (recover_targets p _ _ recover) (add_targets p1 _ _ _ _ add)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  have ready := mid.trans (((body make).trans (declare decl)).flow p2.stack)
  cases written
  · cases Result.ok_injective run; exact ready
  cases distinct
  · cases Result.ok_injective run; exact ready
  obtain ⟨count,_,run⟩ := returned run
  cases count
  · cases Result.ok_injective run; exact ready
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    cases collects
    case true => cases Result.ok_injective run;exact ready
    simp only [Bool.false_eq_true,↓reduceIte] at run
    split at run
    case isFalse => cases Result.ok_injective run;exact ready
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ready

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open declarations

theorem declare {a b i x} (call : raw.Tree.declare a i x = .ok b) : Keeps a b :=
  (Claims.Pass.declare call).toKeeps

theorem output_body (p : Parser) (rows) :
    Stays p.tree p.stack (declarations.Parser.output_body p rows) :=
  fun q get => (Claims.Pass.output_body p rows q get).toFlow

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Stays p.tree p.stack (declarations.Parser.property p text scope spelling pub marker rows) :=
  fun q get => (Claims.Pass.property p text scope spelling pub marker rows q get).toFlow

theorem finish_assignment (p : Parser) (text) (a : assignments.Assignment) :
    Stays p.tree p.stack (assignments.Parser.finish_assignment p text a) :=
  fun q get => (Claims.Pass.finish_assign p text a q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
