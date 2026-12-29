import Proofs.M4.JournalNamed

/-! Open declarations and all clause-group checks. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem begin_open (p : Parser) (owner) :
    Keeps (stamp p.input) (opens.Parser.begin_open p owner) := by
  rw [opens.Parser.begin_open.eq_def]
  repeat' first | apply plan | parse_step

private theorem check_arities_loop (t v d s o id reference output «name» expected) :
    ∀ r branch, Keeps (stamp r)
      (groups.Parser.check_arities_loop r t v d s o id reference output «name» expected branch) := by
  apply groups.Parser.check_arities_loop.fixpoint_induct t v d s o id reference output «name» expected
    (motive := fun loop => ∀ r branch, Keeps (stamp r) (loop r branch))
  · frame_admissible
  intro loop ih r branch
  dsimp only
  repeat' first | apply ih | parse_step

theorem check_arities (p : Parser) (id reference output) :
    Keeps (stamp p.input) (groups.Parser.check_arities p id reference output) := by
  rw [groups.Parser.check_arities.eq_def]
  repeat' first | apply check_arities_loop | parse_step

private theorem complete_group_loop0 (t d id count) :
    ∀ r seenFirst i, Keeps (stamp r)
      (groups.Parser.complete_group_loop0 r t d id count seenFirst i) := by
  apply groups.Parser.complete_group_loop0.fixpoint_induct t d id count
    (motive := fun loop => ∀ r seenFirst i, Keeps (stamp r) (loop r seenFirst i))
  · frame_admissible
  intro loop ih r seenFirst i
  dsimp only
  repeat' first | apply ih | parse_step

private theorem complete_group_loop1 (t d id count) :
    ∀ r seenFirst i, Keeps (stamp r)
      (groups.Parser.complete_group_loop1 r t d id count seenFirst i) := by
  apply groups.Parser.complete_group_loop1.fixpoint_induct t d id count
    (motive := fun loop => ∀ r seenFirst i, Keeps (stamp r) (loop r seenFirst i))
  · frame_admissible
  intro loop ih r seenFirst i
  dsimp only
  repeat' first | apply ih | parse_step

theorem complete_group (p : Parser) (id) :
    Keeps (stamp p.input) (groups.Parser.complete_group p id) := by
  rw [groups.Parser.complete_group.eq_def]
  repeat' first
    | apply complete_group_loop0 | apply check_arities | apply complete_group_loop1
    | parse_step

private theorem complete_groups_loop (b i p b1 b2 n) :
    ∀ r t v d s o i1, Keeps (stamp r)
      (groups.Parser.complete_groups_loop r t v d s o b i p b1 b2 n i1) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b i p b1 b2 n
    (motive := fun loop => ∀ r t v d s o i1, Keeps (stamp r) (loop r t v d s o i1))
  · frame_admissible
  intro loop ih r t v d s o i1
  dsimp only
  repeat' first | apply ih | apply complete_group | parse_step

theorem complete_groups (p : Parser) (owner) :
    Keeps (stamp p.input) (groups.Parser.complete_groups p owner) := by
  rw [groups.Parser.complete_groups.eq_def]
  repeat' first | apply complete_groups_loop | parse_step

end RustM4.ParserRoom.Journal
