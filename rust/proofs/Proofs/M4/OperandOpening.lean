import Proofs.M4.OperandCalls

/-! Entering a delimiter allocates fresh rows before scheduling the
consumer. Preserve the previously read receiver, possible fallback
and earlier suspended calls. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

theorem body {step} (ok : Valid p) : Check (Parser.body p step) := by
  intro q get
  rw [Parser.body] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact ok.push push trivial

theorem scope {key place} (ok : Valid p) :
    Check (declarations.Parser.scope p key place) := by
  unfold declarations.Parser.scope
  repeat' first | (apply body; assumption) | operand_step

theorem allocate {written key} (get : raw.Tree.body a out written = .ok (key,b)) :
    Change a b := by
  rw [raw.Tree.body] at get
  obtain ⟨⟨_,_⟩,make,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  exact (bundle make).trans (.same rfl rfl rfl)

theorem delimited {what} (ok : Valid p) (safe : DelimitedOk p.tree what) :
    Check (expression.Parser.delimited p what) := by
  intro q get
  rw [expression.Parser.delimited] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,r⟩,_,get⟩ := returned get
  simp only [uncurry_apply_pair] at get
  split at get
  case isFalse => cases Result.ok_injective get;exact ok
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,make,get⟩ := returned get
  obtain ⟨⟨_,t⟩,create,get⟩ := returned get
  obtain ⟨_,push,get⟩ := returned get
  have move := (bundle make).trans (allocate create)
  have wait := expr (p := {p with input := r,tree := t}) (ok.move move)
    (by exact move.delimited safe) push
  split at get <;> exact scope wait q get

theorem brackets {lhs : Option raw.Node} (ok : Valid p) (safe : ∀ i ∈ lhs, Inside p.tree i) :
    Check (expression.Parser.brackets p lhs) := by
  intro q get
  rw [expression.Parser.brackets] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,r⟩,_,get⟩ := returned get
  simp only [uncurry_apply_pair] at get
  split at get
  case isFalse => cases Result.ok_injective get;exact ok
  obtain ⟨⟨_,t⟩,make,get⟩ := returned get
  obtain ⟨_,push,get⟩ := returned get
  have move := bundle make
  have wait := expr (p := {p with input := r,tree := t}) (ok.move move)
    (by exact fun _ mem => (safe _ mem).later move.grows) push
  obtain ⟨_,_,get⟩ := returned get
  split at get
  · cases Result.ok_injective get;exact wait
  exact expr wait (by trivial) get

theorem arguments {how} (ok : Valid p) (safe : SupplyOk p.tree how) :
    Check (expression.Parser.arguments p how) := by
  intro q get
  rw [expression.Parser.arguments] at get
  obtain ⟨_,_,get⟩ := returned get
  split at get <;> exact delimited ok (by exact safe) q get

end RustM4.ParserRoom.Operands
