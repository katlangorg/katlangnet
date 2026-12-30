import Proofs.M4.OperandPrimary
import Proofs.M4.OperandPostfix

/-! Expression dispatch uses the saved operands of the popped
frame. The step can stop after an error with pending work. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}


theorem expressions {step} (ok : Valid p) (saved : Saved p.tree (.Expr step))
    (run : expression.Parser.parse_expression p step = .ok q) : Valid q := by
  rw [expression.Parser.parse_expression.eq_def] at run
  cases step with
  | List =>
    obtain ⟨mid,save,run⟩ := returned run
    exact expr (expr ok (by trivial) save) (by trivial) run
  | More => exact more ok _ run
  | Expression => exact begin_expression ok _ run
  | Operators => exact operators ok _ run
  | Binary => exact binary ok _ run
  | Compare => exact compare ok (by exact saved) _ run
  | Unary => exact unary ok _ run
  | Negate => exact negate ok _ run
  | Power => exact power ok _ run
  | Postfix => exact postfix_step ok _ run
  | Primary => exact primary ok _ run
  | Body => exact close_body ok (by exact saved) _ run
  | Brackets => exact close_brackets ok _ run
  | Retired => exact retired ok _ run

end RustM4.ParserRoom.Operands
