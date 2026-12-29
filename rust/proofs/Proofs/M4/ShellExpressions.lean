import Proofs.M4.ShellCalls
import Proofs.M4.ShellOperators
import Proofs.M4.ShellPrimary

/-! The in-progress comparison tuple carries both the tree and stack. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

set_option maxHeartbeats 960000 in
theorem comparison (p : Parser) (first chain previous op) :
    Stays p.tree p.stack (expression.Parser.comparison p first chain previous op) := by
  unfold expression.Parser.comparison
  repeat' first | apply operand | (apply chained;intro _ h;cases h) | shell_step

theorem binary (p : Parser) (left op) :
    Stays p.tree p.stack (expression.Parser.binary p left op) := by
  unfold expression.Parser.binary
  repeat' first | apply operand | (apply chained;intro _ h;cases h) | shell_step

theorem expressions (p : Parser) (x) (ok : Saved p.tree (.Expr x)) :
    Stays p.tree p.stack (expression.Parser.parse_expression p x) := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List => repeat' shell_step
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
  | Body => apply close_body;exact ok
  | Brackets => apply close_brackets
  | Retired => apply retired

end RustM4.ParserRoom.Shells.Pass
