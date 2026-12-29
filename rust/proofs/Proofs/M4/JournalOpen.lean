import Proofs.M4.JournalGroups

/-! Validity checks and normalization of open targets. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem open_error (p : Parser) (reason node) :
    Keeps (stamp p.input) (opens.Parser.open_error p reason node) := by
  rw [opens.Parser.open_error.eq_def]
  repeat' parse_step

private theorem check_target_loop (p) :
    ∀ node, Keeps (stamp p.input) (opens.Parser.check_target_loop p node) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ node, Keeps (stamp p.input) (loop node))
  · frame_admissible
  intro loop ih node
  dsimp only
  repeat' first | apply ih | parse_step

theorem check_target (p : Parser) (text node) :
    Keeps (stamp p.input) (opens.Parser.check_target p text node) := by
  rw [opens.Parser.check_target.eq_def]
  repeat' first | apply check_target_loop | apply open_error | parse_step

theorem ungrace (p : Parser) (node) :
    Keeps (stamp p.input) (opens.Parser.ungrace p node) := by
  rw [opens.Parser.ungrace.eq_def]
  repeat' first | apply open_error | parse_step

private theorem normalize_open_loop0 :
    ∀ (p : Parser) path root, Keeps (stamp p.input) (opens.Parser.normalize_open_loop0 p path root) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path root, Keeps (stamp p.input) (loop p path root))
  · frame_admissible
  intro loop ih p path root
  dsimp only
  repeat' first | apply ih | apply open_error | parse_step

private theorem normalize_open_loop1 (path) :
    ∀ (p : Parser) target i, Keeps (stamp p.input) (opens.Parser.normalize_open_loop1 p path target i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) target i, Keeps (stamp p.input) (loop p target i))
  · frame_admissible
  intro loop ih p target i
  dsimp only
  repeat' first | apply ih | apply ungrace | parse_step

theorem normalize_open (p : Parser) (node) :
    Keeps (stamp p.input) (opens.Parser.normalize_open p node) := by
  rw [opens.Parser.normalize_open.eq_def]
  repeat' first
    | apply normalize_open_loop0 | apply ungrace | apply normalize_open_loop1
    | parse_step

end RustM4.ParserRoom.Journal
