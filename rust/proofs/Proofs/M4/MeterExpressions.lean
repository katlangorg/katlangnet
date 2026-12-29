import Proofs.M4.MeterPrimary
import Proofs.M4.MeterUnary
import Proofs.M4.MeterCompare
import Proofs.M4.MeterClose
import Proofs.M4.MeterPostfix
import Proofs.M4.MeterOperators

/-! Instantiate the accounting rule on every extracted expression
step. Value completion is independent of the driver stop reason. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem parse_expression {e} (h : Start w p q)
    (run : expression.Parser.parse_expression p e = .ok q) :
    Issued p (.Expr e) q := by
  have step := run
  rw [expression.Parser.parse_expression.eq_def] at step
  cases e with
  | List _ _ => exact list h run
  | More _ _ => exact more h step
  | Expression _ => exact begin_expression h step
  | Operators _ => exact operators h step
  | Compare _ _ _ _ => exact comparison h step
  | Unary => exact unary h step
  | Power => exact power h step
  | Primary => exact primary h step
  | Postfix => exact postfix_step h step
  | Binary left op => exact h.closed rfl id (binary p left op q step) (by price_step)
  | Negate op => exact h.closed rfl id (negate p op q step) (by price_step)
  | Body kind body start => exact h.closed rfl id (close_body p kind body start q step) (by price_step)
  | Brackets lhs items start =>
    exact h.closed rfl id (close_brackets p lhs items start q step) (by price_step)
  | Retired lhs op => exact h.closed rfl id (retired p lhs op q step) (by price_step)

end RustM4.ParserRoom.Meter
