import Proofs.M4.ExtentFlow

/-! Writing a pattern changes none of the tables used here.
Scheduling one leaves the register empty. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

theorem parameters : Stays a s (raw.Tree.parameters a) := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.parameters] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply fixed <;> rfl

theorem pattern {t x} : Stays a s (raw.Tree.push_pattern a t x) := by
  intro b call
  rw [raw.Tree.push_pattern] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply fixed <;> rfl

theorem stable_rebind {t h x} (call : raw.Tree.rebind a t h x = .ok b) : Stable a b := by
  rw [raw.Tree.rebind] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  apply fixed <;> rfl

theorem rebind {t h x} : Stays a s (raw.Tree.rebind a t h x) :=
  fun _ call => keep (stable_rebind call) _

theorem schedule (p : Parser) (task) :
    Stays p.tree p.stack (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact fun h => h.push push rfl rfl rfl trivial le_rfl

scoped macro "extent_pattern" : tactic => `(tactic|
  first | apply parameters | apply pattern | apply rebind | apply schedule | extent_step)

end Pass

end RustM4.ParserRoom.Extent
