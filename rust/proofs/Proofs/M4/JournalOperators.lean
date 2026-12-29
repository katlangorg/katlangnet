import Proofs.M4.JournalClosing

/-! Expression continuations. The old selection form can report an
error even when its recovery answer is a bare block. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem postfix_spread_loop :
    ∀ r, Keeps (stamp r) (expression.Parser.postfix_spread_loop r) := by
  apply expression.Parser.postfix_spread_loop.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem postfix_spread (p : Parser) (n) :
    Keeps (stamp p.input) (expression.Parser.postfix_spread p n) := by
  rw [expression.Parser.postfix_spread.eq_def]
  repeat' first | apply chained | apply postfix_spread_loop | parse_step

theorem after_operand (p : Parser) :
    Keeps (stamp p.input) (expression.Parser.postfix p) := by
  rw [expression.Parser.postfix.eq_def]
  repeat' first
    | apply expr | apply postfix_spread | apply supply_args | apply brackets
    | apply dot | apply reject_grace | parse_step

theorem power (p : Parser) :
    Keeps (stamp p.input) (expression.Parser.power p) := by
  rw [expression.Parser.power.eq_def]
  repeat' first | apply expr | parse_step

theorem operand (p : Parser) (n issue) :
    Keeps (stamp p.input) (expression.Parser.operand p n issue) := by
  rw [expression.Parser.operand.eq_def]
  repeat' parse_step

theorem negate (p : Parser) (op) :
    Keeps (stamp p.input) (expression.Parser.negate p op) := by
  rw [expression.Parser.negate.eq_def]
  repeat' first | apply operand | apply yield_node | parse_step

theorem level_step (p : Parser) :
    Keeps (stamp p.input) (expression.Parser.level p) := by
  rw [expression.Parser.level.eq_def]
  repeat' parse_step

theorem unary (p : Parser) :
    Keeps (stamp p.input) (expression.Parser.unary p) := by
  rw [expression.Parser.unary.eq_def]
  repeat' first
    | apply level_step | apply after_token | apply expr | apply placeholder
    | apply negate | parse_step

theorem compare_next (p : Parser) (seenFirst chain previous op) :
    Keeps (stamp p.input) (expression.Parser.comparison p seenFirst chain previous op) := by
  rw [expression.Parser.comparison.eq_def]
  repeat' first | apply operand | apply expr | apply chained | parse_step

theorem combine (p : Parser) (left op) :
    Keeps (stamp p.input) (expression.Parser.binary p left op) := by
  rw [expression.Parser.binary.eq_def]
  repeat' first | apply operand | apply chained | parse_step

theorem next_operator (p : Parser) (min) :
    Keeps (stamp p.input) (expression.Parser.operators p min) := by
  rw [expression.Parser.operators.eq_def]
  repeat' first | apply expr | parse_step

theorem begin_expression (p : Parser) (min) :
    Keeps (stamp p.input) (expression.Parser.begin_expression p min) := by
  rw [expression.Parser.begin_expression.eq_def]
  repeat' first | apply level_step | apply expr | apply prefix_not | parse_step

theorem more_items (p : Parser) (out lines) :
    Keeps (stamp p.input) (expression.Parser.more p out lines) := by
  rw [expression.Parser.more.eq_def]
  repeat' first | apply expr | parse_step

theorem parse_expression (p : Parser) (step) :
    Keeps (stamp p.input) (expression.Parser.parse_expression p step) := by
  rw [expression.Parser.parse_expression.eq_def]
  cases step with
  | List => exact Journal.bind (expr _ _) (fun q => expr q _)
  | More => apply more_items
  | Expression => apply begin_expression
  | Operators => apply next_operator
  | Binary => apply combine
  | Compare => apply compare_next
  | Unary => apply unary
  | Negate => apply negate
  | Power => apply power
  | Postfix => apply after_operand
  | Primary => apply primary
  | Body => apply close_body
  | Brackets => apply close_brackets
  | Retired => apply retired

end RustM4.ParserRoom.Journal
