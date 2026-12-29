import Proofs.M4.ExtentLaunch

/-! A value passed to an operator can continue to the next
consumer. If an operand is scheduled, that operand must pay for
its own result before returning to the held callback. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Expr

open Targets.Pass (View)
open Blocks (consumes produces)

open Path

theorem operand (p : Parser) (n issue) :
    Stays p.tree p.stack (expression.Parser.operand p n issue) := by
  unfold expression.Parser.operand
  repeat' extent_path

theorem negate (p : Parser) (op) :
    Launch p.tree p.stack (expression.Parser.negate p op) := by
  unfold expression.Parser.negate
  repeat' first | apply operand | extent_produce

theorem binary (p : Parser) (left op) :
    Launch p.tree p.stack (expression.Parser.binary p left op) := by
  unfold expression.Parser.binary
  repeat' first | apply operand | extent_produce | extent_path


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
  obtain ⟨mid,save,run⟩ := returned run
  have wait : Wait mid.tree mid.stack := by
    refine queue (i := 0) ?_ save rfl rfl trivial le_rfl
    exact h.less (Nat.zero_le _)
  exact Tail.active (queue wait run rfl rfl trivial le_rfl)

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
  obtain ⟨mid,save,run⟩ := returned run
  have wait : Wait mid.tree mid.stack := by
    refine queue (i := 0) ?_ save rfl rfl trivial le_rfl
    exact h.less (Nat.zero_le _)
  obtain ⟨v,push,run⟩ := returned run
  have ready : Wait v.tree v.stack := by
    split at push <;> exact queue wait push rfl rfl trivial le_rfl
  obtain ⟨_,_,run⟩ := returned run
  exact Tail.active (queue ready run rfl rfl trivial le_rfl)

end Expr

end RustM4.ParserRoom.Extent
