import Proofs.M4.JournalSymbols

/-! Entry to a parenthesized expression or block and primary parsing. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem plan (p : Parser) (step) :
    Keeps (stamp p.input) (Parser.body p step) := by
  rw [Parser.body.eq_def]
  repeat' parse_step

theorem new_scope (p : Parser) (body place) :
    Keeps (stamp p.input) (declarations.Parser.scope p body place) := by
  rw [declarations.Parser.scope.eq_def]
  repeat' first | apply plan | parse_step

theorem start_parentheses (p : Parser) (body) :
    Keeps (stamp p.input) (declarations.Parser.start_parentheses p body) := by
  rw [declarations.Parser.start_parentheses.eq_def]
  apply new_scope

theorem start_block (p : Parser) (body) :
    Keeps (stamp p.input) (declarations.Parser.start_block p body) := by
  rw [declarations.Parser.start_block.eq_def]
  apply new_scope

theorem delimited (p : Parser) (what) :
    Keeps (stamp p.input) (expression.Parser.delimited p what) := by
  rw [expression.Parser.delimited.eq_def]
  repeat' first | apply expr | apply start_block | apply start_parentheses | parse_step

theorem brackets (p : Parser) (lhs) :
    Keeps (stamp p.input) (expression.Parser.brackets p lhs) := by
  rw [expression.Parser.brackets.eq_def]
  repeat' first | apply expr | parse_step

theorem prefix_not (p : Parser) :
    Keeps (stamp p.input) (expression.Parser.prefix_not p) := by
  rw [expression.Parser.prefix_not.eq_def]
  repeat' first | apply expr | parse_step

theorem primary (p : Parser) :
    Keeps (stamp p.input) (grammar.Parser.primary p) := by
  rw [grammar.Parser.primary.eq_def]
  repeat' first
    | apply recover_operand | apply yield_node | apply spelling | apply unexpected
    | apply initial_star | apply prefix_not | apply junk | apply delimited | apply brackets
    | parse_step

end RustM4.ParserRoom.Journal
