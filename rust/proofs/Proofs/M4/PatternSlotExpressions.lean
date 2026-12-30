import Proofs.M4.PatternSlotCalls
import Proofs.M4.PatternSlotOperators
import Proofs.M4.PatternSlotPrimary

/-! A complete expression step leaves the pending lists valid. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

set_option maxHeartbeats 960000 in
theorem comparison (p : Parser) (first chain previous op) :
    Balanced p.tree p.stack (expression.Parser.comparison p first chain previous op) := by
  unfold expression.Parser.comparison
  repeat' first | apply operand | apply chained | budget_step

theorem binary (p : Parser) (left op) :
    Balanced p.tree p.stack (expression.Parser.binary p left op) := by
  unfold expression.Parser.binary
  repeat' first | apply operand | apply chained | budget_step

theorem expressions (p : Parser) (x) :
    Balanced p.tree p.stack (expression.Parser.parse_expression p x) := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List => repeat' budget_step
  | More => apply more
  | Expression => apply begin_expression
  | Operators => apply operators
  | Binary => apply binary
  | Compare => apply comparison
  | Unary => apply unary
  | Negate => apply negate
  | Power => apply power
  | Postfix => apply postfix_step
  | Primary => apply primary
  | Body => apply close_body
  | Brackets => apply close_brackets
  | Retired => apply retired

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem comparison (p : Parser) (first chain previous op) :
    Stays p.tree p.stack (expression.Parser.comparison p first chain previous op) :=
  fun q get => (Claims.Pass.comparison p first chain previous op q get).toFlow

theorem binary (p : Parser) (left op) :
    Stays p.tree p.stack (expression.Parser.binary p left op) :=
  fun q get => (Claims.Pass.binary p left op q get).toFlow

theorem expressions (p : Parser) (x) :
    Stays p.tree p.stack (expression.Parser.parse_expression p x) :=
  fun q get => (Claims.Pass.expressions p x q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
