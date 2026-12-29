import Proofs.M4.AssignmentTokens

/-! Entering a precedence level pushes an exit marker without a pattern write. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem level (p : Parser) :
    Stays p.tree p.stack (expression.Parser.level p) := by
  intro result run
  rw [expression.Parser.level] at run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run; exact Flow.refl _ _
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨.refl _,.push push rfl rfl⟩

theorem power (p : Parser) :
    Stays p.tree p.stack (expression.Parser.power p) := by
  unfold expression.Parser.power
  repeat' frame_step

theorem operand (p : Parser) (n issue) :
    Stays p.tree p.stack (expression.Parser.operand p n issue) := by
  unfold expression.Parser.operand
  repeat' frame_step

theorem negate (p : Parser) (op) :
    Stays p.tree p.stack (expression.Parser.negate p op) := by
  unfold expression.Parser.negate
  repeat' first | apply operand | apply yield_node | frame_step

theorem unary (p : Parser) :
    Stays p.tree p.stack (expression.Parser.unary p) := by
  unfold expression.Parser.unary
  repeat' first | apply level | apply placeholder | apply negate | frame_step

theorem operators (p : Parser) (min) :
    Stays p.tree p.stack (expression.Parser.operators p min) := by
  unfold expression.Parser.operators
  repeat' frame_step

theorem begin_expression (p : Parser) (min) :
    Stays p.tree p.stack (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  repeat' first | apply level | apply prefix_not | frame_step

theorem more (p : Parser) (out lines) :
    Stays p.tree p.stack (expression.Parser.more p out lines) := by
  rw [expression.Parser.more.eq_def]
  repeat' frame_step

end RustM4.ParserRoom.Targets.Pass
