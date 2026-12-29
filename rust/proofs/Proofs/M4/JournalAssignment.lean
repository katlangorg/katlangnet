import Proofs.M4.JournalGroups

/-! Assignment targets and row dispatch. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem assignment_target_loop0 :
    ∀ r, Keeps (stamp r) (assignments.Parser.assignment_target_loop0 r) := by
  apply assignments.Parser.assignment_target_loop0.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem assignment_target_loop1 :
    ∀ r, Keeps (stamp r) (assignments.Parser.assignment_target_loop1 r) := by
  apply assignments.Parser.assignment_target_loop1.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem assignment_target (p : Parser) (text) :
    Keeps (stamp p.input) (assignments.Parser.assignment_target p text) := by
  rw [assignments.Parser.assignment_target.eq_def]
  repeat' first | apply assignment_target_loop0 | apply assignment_target_loop1 | parse_step

theorem assignment_loop (text targets) :
    ∀ r t v d s o, Keeps (stamp r) (assignments.Parser.assignment_loop r t v d s o text targets) := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text targets
    (motive := fun loop => ∀ r t v d s o, Keeps (stamp r) (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o
  dsimp only
  repeat' first | apply ih | apply assignment_target | parse_step

theorem assignment (p : Parser) (text owner) :
    Keeps (stamp p.input) (assignments.Parser.assignment p text owner) := by
  rw [assignments.Parser.assignment.eq_def]
  repeat' first
    | apply assignment_target | apply assignment_loop | apply plan | apply expr
    | parse_step

theorem read_row (p : Parser) (text owner) :
    Keeps (stamp p.input) (declarations.Parser.row p text owner) := by
  rw [declarations.Parser.row.eq_def]
  repeat' first
    | apply complete_groups | apply plan | apply consume_postfix | apply begin_open
    | apply expr | apply named | apply reserved_literal | apply assignment | parse_step

end RustM4.ParserRoom.Journal
