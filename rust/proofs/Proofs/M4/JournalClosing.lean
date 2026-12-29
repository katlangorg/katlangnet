import Proofs.M4.JournalOpening

/-! Closing a call and selecting a member, including rejected Grace. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem chained (p : Parser) (form left child_depth op) :
    Keeps (stamp p.input) (expression.Parser.chained p form left child_depth op) := by
  rw [expression.Parser.chained.eq_def]
  repeat' first | apply yield_node | parse_step

theorem complete_call (p : Parser) (supply arguments opening) :
    Keeps (stamp p.input) (expression.Parser.complete_call p supply arguments opening) := by
  rw [expression.Parser.complete_call.eq_def]
  repeat' first | apply chained | parse_step

theorem close_body (p : Parser) (what body start) :
    Keeps (stamp p.input) (expression.Parser.close_body p what body start) := by
  rw [expression.Parser.close_body.eq_def]
  repeat' first | apply yield_node | apply complete_call | parse_step

theorem close_brackets (p : Parser) (lhs items «at») :
    Keeps (stamp p.input) (expression.Parser.close_brackets p lhs items «at») := by
  rw [expression.Parser.close_brackets.eq_def]
  repeat' first | apply yield_node | apply chained | parse_step

theorem retired (p : Parser) (n «at») :
    Keeps (stamp p.input) (expression.Parser.retired p n «at») := by
  rw [expression.Parser.retired.eq_def]
  repeat' first | apply chained | parse_step

theorem reject_grace (p : Parser) :
    Keeps (stamp p.input) (grammar.Parser.reject_grace p) := by
  rw [grammar.Parser.reject_grace.eq_def]
  repeat' first | apply tildes | parse_step

theorem dot_name (p : Parser) (dot) :
    Keeps (stamp p.input) (grammar.Parser.dot_name p dot) := by
  rw [grammar.Parser.dot_name.eq_def]
  repeat' first | apply tildes | apply reference | parse_step

theorem supply_args (p : Parser) (supply) :
    Keeps (stamp p.input) (expression.Parser.arguments p supply) := by
  rw [expression.Parser.arguments.eq_def]
  repeat' first | apply delimited | parse_step

theorem dot (p : Parser) (receiver dot) :
    Keeps (stamp p.input) (expression.Parser.dot p receiver dot) := by
  rw [expression.Parser.dot.eq_def]
  repeat' first | apply dot_name | apply supply_args | apply complete_call | parse_step

end RustM4.ParserRoom.Journal
