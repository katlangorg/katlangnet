import Proofs.M4.BundleCalls
import Proofs.M4.BundleOperators
import Proofs.M4.BundlePrimary

/-! A complete expression step preserves the balance at every address. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

set_option maxHeartbeats 960000 in
theorem comparison (p : Parser) (first chain previous op) :
    Balanced p.tree p.stack (expression.Parser.comparison p first chain previous op) := by
  unfold expression.Parser.comparison
  repeat' first | apply operand | apply chained | bundle_step

theorem binary (p : Parser) (left op) :
    Balanced p.tree p.stack (expression.Parser.binary p left op) := by
  unfold expression.Parser.binary
  repeat' first | apply operand | apply chained | bundle_step

theorem expressions (p : Parser) (x) :
    Balanced p.tree p.stack (expression.Parser.parse_expression p x) := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List => repeat' bundle_step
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

end RustM4.ParserRoom.Bundles.Pass
