import Proofs.M4.PatternSlotTokens

/-! Open paths may append expressions and leave the pattern slots intact. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open declarations

theorem open_error (p : Parser) (reason n) :
    Balanced p.tree p.stack (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' budget_step

theorem ungrace (p : Parser) (n) :
    Balanced p.tree p.stack (opens.Parser.ungrace p n) := by
  unfold opens.Parser.ungrace
  repeat' first | apply open_error | budget_step

private theorem to_root : ∀ (p : Parser) path n,
    Balanced p.tree p.stack (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Balanced p.tree p.stack (loop p path n))
  · frame_admissible
  intro loop ih p path n
  dsimp only
  repeat' first | apply ih | apply open_error | budget_step

private theorem from_root (path) : ∀ (p : Parser) n i,
    Balanced p.tree p.stack (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Balanced p.tree p.stack (loop p n i))
  · frame_admissible
  intro loop ih p n i
  dsimp only
  repeat' first | apply ih | apply ungrace | budget_step

theorem normalize_open (p : Parser) (n) :
    Balanced p.tree p.stack (opens.Parser.normalize_open p n) := by
  unfold opens.Parser.normalize_open
  repeat' first | apply to_root | apply ungrace | apply from_root | budget_step

private theorem last_receiver (p : Parser) : ∀ i,
    Balanced p.tree p.stack (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Balanced p.tree p.stack (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | budget_step

theorem check_target (p : Parser) (text n) :
    Balanced p.tree p.stack (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | budget_step

theorem open_target (p : Parser) (xs) :
    Balanced p.tree p.stack (opens.Parser.open_target p xs) := by
  unfold opens.Parser.open_target
  repeat' first | apply yield_node | budget_step

theorem begin_open (p : Parser) (scope) :
    Balanced p.tree p.stack (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  repeat' budget_step

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open declarations

theorem open_error (p : Parser) (reason n) :
    Stays p.tree p.stack (opens.Parser.open_error p reason n) :=
  fun q get => (Claims.Pass.open_error p reason n q get).toFlow

theorem ungrace (p : Parser) (n) :
    Stays p.tree p.stack (opens.Parser.ungrace p n) :=
  fun q get => (Claims.Pass.ungrace p n q get).toFlow

theorem normalize_open (p : Parser) (n) :
    Stays p.tree p.stack (opens.Parser.normalize_open p n) :=
  fun q get => (Claims.Pass.normalize_open p n q get).toFlow

theorem check_target (p : Parser) (text n) :
    Stays p.tree p.stack (opens.Parser.check_target p text n) :=
  fun q get => (Claims.Pass.check_target p text n q get).toFlow

theorem open_target (p : Parser) (xs) :
    Stays p.tree p.stack (opens.Parser.open_target p xs) :=
  fun q get => (Claims.Pass.open_target p xs q get).toFlow

theorem begin_open (p : Parser) (scope) :
    Stays p.tree p.stack (opens.Parser.begin_open p scope) :=
  fun q get => (Claims.Pass.begin_open p scope q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
