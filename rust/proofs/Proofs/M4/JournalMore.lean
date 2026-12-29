import Proofs.M4.JournalOpen

/-! The open list can alternate errors and additional targets.
Track all continuations even if no more diagnostics fit. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

private theorem more_targets_loop0 (b dest) :
    ∀ i r t v d s o, Keeps (stamp r) (opens.Parser.more_targets_loop0 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop0.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps (stamp r) (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_step

private theorem more_targets_loop1 (text dest) :
    ∀ j (p : Parser), Keeps (stamp p.input) (opens.Parser.more_targets_loop1 j p text dest) := by
  apply opens.Parser.more_targets_loop1.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser), Keeps (stamp p.input) (loop j p))
  · frame_admissible
  intro loop ih j p
  dsimp only
  repeat' first | apply ih | apply check_target | parse_step

private theorem more_targets_loop2 (b dest) :
    ∀ i r t v d s o, Keeps (stamp r) (opens.Parser.more_targets_loop2 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps (stamp r) (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_step

private theorem more_targets_loop3 (text dest) :
    ∀ j (p : Parser), Keeps (stamp p.input) (opens.Parser.more_targets_loop3 j p text dest) := by
  apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser), Keeps (stamp p.input) (loop j p))
  · frame_admissible
  intro loop ih j p
  dsimp only
  repeat' first | apply ih | apply check_target | parse_step

private theorem more_targets_loop4 (b dest) :
    ∀ i r t v d s o, Keeps (stamp r) (opens.Parser.more_targets_loop4 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps (stamp r) (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_step

private theorem more_targets_loop5 (text dest) :
    ∀ j (p : Parser), Keeps (stamp p.input) (opens.Parser.more_targets_loop5 j p text dest) := by
  apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser), Keeps (stamp p.input) (loop j p))
  · frame_admissible
  intro loop ih j p
  dsimp only
  repeat' first | apply ih | apply check_target | parse_step

private theorem more_targets_loop6 (b dest) :
    ∀ i r t v d s o, Keeps (stamp r) (opens.Parser.more_targets_loop6 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps (stamp r) (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_step

private theorem more_targets_loop7 (text dest) :
    ∀ j (p : Parser), Keeps (stamp p.input) (opens.Parser.more_targets_loop7 j p text dest) := by
  apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser), Keeps (stamp p.input) (loop j p))
  · frame_admissible
  intro loop ih j p
  dsimp only
  repeat' first | apply ih | apply check_target | parse_step

private theorem more_targets_loop8 :
    ∀ r, Keeps (stamp r) (opens.Parser.more_targets_loop8 r) := by
  apply opens.Parser.more_targets_loop8.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

private theorem more_targets_loop9 (b dest) :
    ∀ i r t v d s o, Keeps (stamp r) (opens.Parser.more_targets_loop9 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps (stamp r) (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_step

private theorem more_targets_loop10 (text dest) :
    ∀ j (p : Parser), Keeps (stamp p.input) (opens.Parser.more_targets_loop10 j p text dest) := by
  apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser), Keeps (stamp p.input) (loop j p))
  · frame_admissible
  intro loop ih j p
  dsimp only
  repeat' first | apply ih | apply check_target | parse_step

private theorem more_targets_loop11 (b dest) :
    ∀ i r t v d s o, Keeps (stamp r) (opens.Parser.more_targets_loop11 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps (stamp r) (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_step

private theorem more_targets_loop12 (text dest) :
    ∀ j (p : Parser), Keeps (stamp p.input) (opens.Parser.more_targets_loop12 j p text dest) := by
  apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser), Keeps (stamp p.input) (loop j p))
  · frame_admissible
  intro loop ih j p
  dsimp only
  repeat' first | apply ih | apply check_target | parse_step

theorem more_targets (p : Parser) (text list) :
    Keeps (stamp p.input) (opens.Parser.more_targets p text list) := by
  rw [opens.Parser.more_targets.eq_def]
  repeat' first
    | apply plan | apply more_targets_loop0 | apply more_targets_loop1
    | apply more_targets_loop2 | apply more_targets_loop3 | apply more_targets_loop4
    | apply more_targets_loop5 | apply more_targets_loop6 | apply more_targets_loop7
    | apply more_targets_loop8 | apply more_targets_loop9 | apply more_targets_loop10
    | apply more_targets_loop11 | apply more_targets_loop12 | parse_step

theorem open_target (p : Parser) (list) :
    Keeps (stamp p.input) (opens.Parser.open_target p list) := by
  rw [opens.Parser.open_target.eq_def]
  repeat' first | apply plan | apply yield_node | apply expr | parse_step

end RustM4.ParserRoom.Journal
