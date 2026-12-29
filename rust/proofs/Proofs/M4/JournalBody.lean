import Proofs.M4.JournalMore
import Proofs.M4.JournalHead

/-! Body continuations. Members and open targets are retained even
on several paths reporting errors. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem parse_body (p : Parser) (text step) :
    Keeps (stamp p.input) (declarations.Parser.parse_body p text step) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases step with
  | Scope => apply read_row
  | Property => apply store_property
  | Head => apply finish_head
  | Clause => apply finish_clause
  | Assignment => apply finish_assignment
  | Target => apply open_target
  | More => apply more_targets

end RustM4.ParserRoom.Journal
