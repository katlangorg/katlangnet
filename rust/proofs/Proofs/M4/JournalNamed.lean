import Proofs.M4.JournalPatterns
import Proofs.M4.JournalOpening

/-! Written names, output markers, heads and keyword recovery. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem output_body (p : Parser) (rows) :
    Keeps (stamp p.input) (declarations.Parser.output_body p rows) := by
  rw [declarations.Parser.output_body.eq_def]
  repeat' parse_step

theorem store_property (p : Parser) (text owner «name» «public» marker rows) :
    Keeps (stamp p.input) (declarations.Parser.property p text owner «name» «public» marker rows) := by
  rw [declarations.Parser.property.eq_def]
  repeat' first | apply output_body | parse_step

private theorem output_marker_loop :
    ∀ r, Keeps (stamp r) (declarations.Parser.output_marker_loop r) := by
  apply declarations.Parser.output_marker_loop.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem output_marker (p : Parser) («name» clause) :
    Keeps (stamp p.input) (declarations.Parser.output_marker p «name» clause) := by
  rw [declarations.Parser.output_marker.eq_def]
  repeat' first | apply output_marker_loop | parse_step

theorem begin_head (p : Parser) (table slot seenFirst close «public») :
    Keeps (stamp p.input) (groups.Parser.begin_head p table slot seenFirst close «public») := by
  rw [groups.Parser.begin_head.eq_def]
  repeat' first | apply plan | apply pattern_item | parse_step

theorem named (p : Parser) (text owner «public» close) :
    Keeps (stamp p.input) (declarations.Parser.named p text owner «public» close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply output_marker | apply plan | apply expr | apply begin_head | parse_step

private theorem reserved_literal_loop0 («end») :
    ∀ r, Keeps (stamp r) (declarations.Parser.reserved_literal_loop0 r «end») := by
  apply declarations.Parser.reserved_literal_loop0.fixpoint_induct «end»
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

private theorem reserved_literal_loop1 :
    ∀ r, Keeps (stamp r) (declarations.Parser.reserved_literal_loop1 r) := by
  apply declarations.Parser.reserved_literal_loop1.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem reserved_literal (p : Parser) («end») :
    Keeps (stamp p.input) (declarations.Parser.reserved_literal p «end») := by
  rw [declarations.Parser.reserved_literal.eq_def]
  repeat' first | apply reserved_literal_loop0 | apply reserved_literal_loop1 | parse_step

end RustM4.ParserRoom.Journal
