import Proofs.M4.BlockLevel

/-! Scheduling the next operand suspends comparison and binary
callbacks. Pending links can be changed without writing an output
bundle. The completed operation cannot itself be a block. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

open Path

theorem chain : Stays a s (raw.Tree.chain a) := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.chain] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨Stable.same rfl rfl rfl rfl,rfl,rfl⟩

theorem link {i op n} : Stays a s (raw.Tree.link a i op n) := by
  intro b call
  rw [raw.Tree.link] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨Stable.same rfl rfl rfl rfl,rfl,rfl⟩

theorem operand (p : Parser) (n issue) :
    Stays p.tree p.stack (expression.Parser.operand p n issue) := by
  unfold expression.Parser.operand
  repeat' path_step

theorem negate (p : Parser) (op) :
    Launch p.tree p.stack (expression.Parser.negate p op) := by
  unfold expression.Parser.negate
  repeat' first | apply operand | produce_step

theorem binary (p : Parser) (left op) :
    Launch p.tree p.stack (expression.Parser.binary p left op) := by
  unfold expression.Parser.binary
  repeat' first | apply operand | produce_step | path_step

set_option maxHeartbeats 960000 in
theorem comparison (p : Parser) (first chainId previous op) :
    Launch p.tree p.stack (expression.Parser.comparison p first chainId previous op) := by
  unfold expression.Parser.comparison
  repeat' first | apply operand | apply chain | apply link | produce_step | path_step

theorem power (p : Parser) : Continue p (expression.Parser.power p) := by
  intro q run h
  rw [expression.Parser.power] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact h.active
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact h.active
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,save,run⟩ := returned run
  have wait := Tail.expr save h.tail rfl rfl rfl rfl
  exact Tail.active (Tail.expr run wait rfl rfl rfl rfl)

theorem operators (p : Parser) (min) : Continue p (expression.Parser.operators p min) := by
  intro q run h
  rw [expression.Parser.operators] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact h.active
  split at run
  · cases Result.ok_injective run;exact h.active
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact h.active
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,save,run⟩ := returned run
  have wait := Tail.expr save h.tail rfl rfl rfl rfl
  obtain ⟨v,push,run⟩ := returned run
  have ready : Tail v.tree v.stack true := by
    split at push <;> exact Tail.expr push wait rfl rfl rfl rfl
  obtain ⟨_,_,run⟩ := returned run
  exact Tail.active (Tail.expr run ready rfl rfl rfl rfl)

end RustM4.ParserRoom.Blocks.Expr
