import Proofs.M4.JournalReader

/-! Names, literal tokens and the recovery path before a primary. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem expr (p : Parser) (step) :
    Keeps (stamp p.input) (Parser.expression p step) := by
  rw [Parser.expression.eq_def]
  repeat' parse_step

theorem reference (p : Parser) («name» grace span attached) :
    Keeps (stamp p.input) (grammar.Parser.reference p «name» grace span attached) := by
  rw [grammar.Parser.reference.eq_def]
  repeat' parse_step

private theorem tildes_loop :
    ∀ (p : Parser) run1, Keeps (stamp p.input) (grammar.Parser.tildes_loop p run1) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) run1, Keeps (stamp p.input) (loop p run1))
  · frame_admissible
  intro loop ih p run1
  dsimp only
  repeat' first | apply ih | parse_step

theorem tildes (p : Parser) (seenFirst) :
    Keeps (stamp p.input) (grammar.Parser.tildes p seenFirst) := by
  rw [grammar.Parser.tildes.eq_def]
  repeat' first | apply tildes_loop | parse_step

theorem yield_node (p : Parser) (form span chain) :
    Keeps (stamp p.input) (expression.Parser.yield_node p form span chain) := by
  rw [expression.Parser.yield_node.eq_def]
  repeat' parse_step

theorem placeholder (p : Parser) (span) :
    Keeps (stamp p.input) (expression.Parser.placeholder p span) := by
  rw [expression.Parser.placeholder.eq_def]
  apply yield_node

theorem spelling (p : Parser) :
    Keeps (stamp p.input) (grammar.Parser.name p) := by
  rw [grammar.Parser.name.eq_def]
  repeat' first | apply tildes | apply reference | apply placeholder | parse_step

theorem junk (p : Parser) (t issue) :
    Keeps (stamp p.input) (grammar.Parser.junk p t issue) := by
  rw [grammar.Parser.junk.eq_def]
  repeat' first | apply placeholder | parse_step

theorem initial_star_loop :
    ∀ r, Keeps (stamp r) (grammar.Parser.initial_star_loop r) := by
  apply grammar.Parser.initial_star_loop.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem initial_star (p : Parser) (t) :
    Keeps (stamp p.input) (grammar.Parser.initial_star p t) := by
  rw [grammar.Parser.initial_star.eq_def]
  repeat' first | apply initial_star_loop | apply expr | apply placeholder | parse_step

theorem unexpected (p : Parser) (t) :
    Keeps (stamp p.input) (grammar.Parser.unexpected p t) := by
  rw [grammar.Parser.unexpected.eq_def]
  repeat' first | apply placeholder | parse_step

theorem after_token (p : Parser) (t) :
    Keeps (stamp p.input) (expression.Parser.after_token p t) := by
  rw [expression.Parser.after_token.eq_def]
  apply placeholder

theorem recover_operand (p : Parser) :
    Keeps (stamp p.input) (grammar.Parser.recover_operand p) := by
  rw [grammar.Parser.recover_operand.eq_def]
  repeat' first | apply after_token | apply placeholder | parse_step

end RustM4.ParserRoom.Journal
