import Proofs.M4.BundleTargets

/-! The callback exchanges one reservation for one stored
output. Adopting a block needs no new output slot. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

private theorem charged {α β} [View α] [View β] {a s k} {m : Result α} {f : α → Result β}
    (first : Spending a s k m) (tail : ∀ u, Balanced (View.tree a u) (View.stack s u) (f u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β)) :
    Spending a s k (Aeneas.Std.bind m f) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endStack] at next
  exact (first u call).trans next

theorem output_body (p : Parser) (rows) :
    Spending p.tree p.stack (some rows) (declarations.Parser.output_body p rows) := by
  intro out run
  rw [declarations.Parser.output_body] at run
  obtain ⟨single,_,run⟩ := returned run
  cases single
  case' some =>
    obtain ⟨e,_,run⟩ := returned run
    cases k : e.form <;> rw [k] at run
    case Block => cases Result.ok_injective run;exact (Step.refl _ _).release
  all_goals
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    cases Result.ok_injective run
    exact (body make).flow _

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Spending p.tree p.stack (some rows) (declarations.Parser.property p text scope spelling pub marker rows) := by
  rw [declarations.Parser.property.eq_def]
  apply charged <;> [apply output_body; port_arg; (intros; rfl); (intros; rfl)]
  repeat' first | (apply onTree; intro _ hit; exact declare hit) | bundle_step

theorem finish_assign (p : Parser) (text) (a : assignments.Assignment) :
    Spending p.tree p.stack (some a.rows) (assignments.Parser.finish_assignment p text a) := by
  intro q run
  rw [assignments.Parser.finish_assignment] at run
  obtain ⟨⟨collects,p1⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,p2⟩,add,run⟩ := returned run
  have mid : Funded p.tree p.stack p2.tree p2.stack :=
    Step.trans (recover_targets p _ _ recover) (add_targets p1 _ _ _ _ add)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  have ready := mid.after (((body make).flow p2.stack).trans ((declare decl).flow _))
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

end RustM4.ParserRoom.Bundles.Pass
