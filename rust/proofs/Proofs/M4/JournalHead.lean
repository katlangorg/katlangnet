import Proofs.M4.JournalPatterns
import Proofs.M4.JournalAssignment

/-! Clause heads and deconstruction completions. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem finish_clause (p : Parser) (pending) :
    Keeps (stamp p.input) (groups.Parser.finish_clause p pending) := by
  rw [groups.Parser.finish_clause.eq_def]
  repeat' first | apply output_body | parse_step

theorem signature (p : Parser) (text root «name») :
    Keeps (stamp p.input) (signatures.Parser.signature p text root «name») := by
  rw [signatures.Parser.signature.eq_def]
  repeat' parse_step

theorem find_family (p : Parser) (start) :
    Keeps (stamp p.input) (groups.Parser.find_family p start) := by
  rw [groups.Parser.find_family.eq_def]
  repeat' parse_step

private theorem finish_head_loop (i) :
    ∀ r, Keeps (stamp r) (groups.Parser.finish_head_loop r i) := by
  apply groups.Parser.finish_head_loop.fixpoint_induct i
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem finish_head (p : Parser) (text start) :
    Keeps (stamp p.input) (groups.Parser.finish_head p text start) := by
  rw [groups.Parser.finish_head.eq_def]
  repeat' first
    | apply finish_head_loop | apply signature | apply output_marker
    | apply find_family | apply plan | apply expr | parse_step

private theorem add_targets_loop (text table targets) :
    ∀ (p : Parser) seen distinct i, Keeps (stamp p.input)
      (assignments.Parser.add_targets_loop p text table targets seen distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table targets
    (motive := fun loop => ∀ (p : Parser) seen distinct i, Keeps (stamp p.input) (loop p seen distinct i))
  · frame_admissible
  intro loop ih p seen distinct i
  dsimp only
  repeat' first | apply ih | parse_step

theorem add_targets (p : Parser) (text table targets) :
    Keeps (stamp p.input) (assignments.Parser.add_targets p text table targets) := by
  rw [assignments.Parser.add_targets.eq_def]
  repeat' first | apply add_targets_loop | parse_step

theorem recover_targets (p : Parser) (targets) :
    Keeps (stamp p.input) (assignments.Parser.recover_targets p targets) := by
  rw [assignments.Parser.recover_targets.eq_def]
  repeat' parse_step

theorem finish_assignment (p : Parser) (text a) :
    Keeps (stamp p.input) (assignments.Parser.finish_assignment p text a) := by
  rw [assignments.Parser.finish_assignment.eq_def]
  repeat' first | apply recover_targets | apply add_targets | parse_step

end RustM4.ParserRoom.Journal
