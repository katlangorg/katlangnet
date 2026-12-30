import Proofs.M4.PatternSlotTokens

/-! An exit marker does not carry a list address. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem level (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.level p) := by
  intro result run
  rw [expression.Parser.level] at run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run; exact Stage.refl _ _
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact Stage.push push trivial

theorem power (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.power p) := by
  unfold expression.Parser.power
  repeat' budget_step

theorem operand (p : Parser) (n issue) :
    Balanced p.tree p.stack (expression.Parser.operand p n issue) := by
  unfold expression.Parser.operand
  repeat' budget_step

theorem negate (p : Parser) (op) :
    Balanced p.tree p.stack (expression.Parser.negate p op) := by
  unfold expression.Parser.negate
  repeat' first | apply operand | apply yield_node | budget_step

theorem unary (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.unary p) := by
  unfold expression.Parser.unary
  repeat' first | apply level | apply placeholder | apply negate | budget_step

theorem operators (p : Parser) (min) :
    Balanced p.tree p.stack (expression.Parser.operators p min) := by
  unfold expression.Parser.operators
  repeat' budget_step

theorem begin_expression (p : Parser) (min) :
    Balanced p.tree p.stack (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  repeat' first | apply level | apply prefix_not | budget_step

theorem more (p : Parser) (out lines) :
    Balanced p.tree p.stack (expression.Parser.more p out lines) := by
  rw [expression.Parser.more.eq_def]
  repeat' budget_step

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem level (p : Parser) :
    Stays p.tree p.stack (expression.Parser.level p) :=
  fun q get => (Claims.Pass.level p q get).toFlow

theorem power (p : Parser) :
    Stays p.tree p.stack (expression.Parser.power p) :=
  fun q get => (Claims.Pass.power p q get).toFlow

theorem operand (p : Parser) (n issue) :
    Stays p.tree p.stack (expression.Parser.operand p n issue) :=
  fun q get => (Claims.Pass.operand p n issue q get).toFlow

theorem negate (p : Parser) (op) :
    Stays p.tree p.stack (expression.Parser.negate p op) :=
  fun q get => (Claims.Pass.negate p op q get).toFlow

theorem unary (p : Parser) :
    Stays p.tree p.stack (expression.Parser.unary p) :=
  fun q get => (Claims.Pass.unary p q get).toFlow

theorem operators (p : Parser) (min) :
    Stays p.tree p.stack (expression.Parser.operators p min) :=
  fun q get => (Claims.Pass.operators p min q get).toFlow

theorem begin_expression (p : Parser) (min) :
    Stays p.tree p.stack (expression.Parser.begin_expression p min) :=
  fun q get => (Claims.Pass.begin_expression p min q get).toFlow

theorem more (p : Parser) (out lines) :
    Stays p.tree p.stack (expression.Parser.more p out lines) :=
  fun q get => (Claims.Pass.more p out lines q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
