import Proofs.M4.BundleTokens

/-! An exit frame restores depth and owns no row slot. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem level (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.level p) := by
  intro result run
  rw [expression.Parser.level] at run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run; exact Step.refl _ _
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact Bundles.push _ push

theorem power (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.power p) := by
  unfold expression.Parser.power
  repeat' bundle_step

theorem operand (p : Parser) (n issue) :
    Balanced p.tree p.stack (expression.Parser.operand p n issue) := by
  unfold expression.Parser.operand
  repeat' bundle_step

theorem negate (p : Parser) (op) :
    Balanced p.tree p.stack (expression.Parser.negate p op) := by
  unfold expression.Parser.negate
  repeat' first | apply operand | apply yield_node | bundle_step

theorem unary (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.unary p) := by
  unfold expression.Parser.unary
  repeat' first | apply level | apply placeholder | apply negate | bundle_step

theorem operators (p : Parser) (min) :
    Balanced p.tree p.stack (expression.Parser.operators p min) := by
  unfold expression.Parser.operators
  repeat' bundle_step

theorem begin_expression (p : Parser) (min) :
    Balanced p.tree p.stack (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  repeat' first | apply level | apply prefix_not | bundle_step

theorem more (p : Parser) (out lines) :
    Balanced p.tree p.stack (expression.Parser.more p out lines) := by
  rw [expression.Parser.more.eq_def]
  repeat' bundle_step

end RustM4.ParserRoom.Bundles.Pass
