import Proofs.M4.ExtentPath

/-! An open path keeps all saved rows and their exact widths
across normalization, validation and error reporting. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Path

open declarations

theorem open_error (p : Parser) (reason n) :
    Stays p.tree p.stack (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' extent_path

theorem ungrace (p : Parser) (n) :
    Stays p.tree p.stack (opens.Parser.ungrace p n) := by
  unfold opens.Parser.ungrace
  repeat' first | apply open_error | extent_path

private theorem to_root : ∀ (p : Parser) path n,
    Stays p.tree p.stack (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Stays p.tree p.stack (loop p path n))
  · frame_admissible
  intro loop ih p path n
  dsimp only
  repeat' first | apply ih | apply open_error | extent_path

private theorem from_root (path) : ∀ (p : Parser) n i,
    Stays p.tree p.stack (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Stays p.tree p.stack (loop p n i))
  · frame_admissible
  intro loop ih p n i
  dsimp only
  repeat' first | apply ih | apply ungrace | extent_path

theorem normalize_open (p : Parser) (n) :
    Stays p.tree p.stack (opens.Parser.normalize_open p n) := by
  unfold opens.Parser.normalize_open
  repeat' first | apply to_root | apply ungrace | apply from_root | extent_path

private theorem last_receiver (p : Parser) : ∀ i,
    Stays p.tree p.stack (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays p.tree p.stack (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | extent_path

theorem check_target (p : Parser) (text n) :
    Stays p.tree p.stack (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | extent_path

end Path

end RustM4.ParserRoom.Extent
