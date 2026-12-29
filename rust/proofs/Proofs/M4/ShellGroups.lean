import Proofs.M4.ShellMembers

/-! Completing a clause appends one checked body to its family.
Closing the family can change its grouping and append a reference,
but the body addresses remain the same. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem family_ref {a s id index} :
    Stays a s (raw.Tree.declare a id (.Clauses index)) :=
  onTree fun hit => (placed hit).pass rfl fun _ _ _ _ _ h => nomatch h

theorem finish_clause (p : Parser) (pending) :
    Stays p.tree p.stack (groups.Parser.finish_clause p pending) := by
  intro q run start
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,u⟩,create,run⟩ := returned run
  obtain ⟨mid,fresh⟩ := output_body create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,_⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,push,run⟩ := returned run
  have clear := fresh start
  have act := update_group edit {clauses with branches,marker} (by
    intro arm mem
    change arm ∈ branches.val at mem
    rw [Host.pushedAny push] at mem
    rcases List.mem_append.mp mem with old | added
    · exact .inl old
    cases List.mem_singleton.mp added
    exact .inr clear)
  have saved := mid.trans (act.moves _) start
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact saved

theorem check_arities (p : Parser) (id ref output) :
    Stays p.tree p.stack (groups.Parser.check_arities p id ref output) := by
  unfold groups.Parser.check_arities
  repeat' shell_step

theorem complete_group (p : Parser) (id) :
    Stays p.tree p.stack (groups.Parser.complete_group p id) := by
  intro q run
  rw [groups.Parser.complete_group] at run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨c,_⟩,edit,run⟩ := returned run
      cases Result.ok_injective run
      exact (update_group edit {c with grouping := .Ordinary} fun _ old => .inl old).moves _
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact Moves.refl _ _
    obtain ⟨_,args,run⟩ := returned run
    have mid := check_arities _ _ _ _ _ args
    exact Moves.trans mid (check_arities _ _ _ _ _ run)

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Stays t s (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Stays t s (loop r t v c s o i))
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  repeat' first | apply ih | apply complete_group | apply family_ref | shell_step

theorem complete_groups (p : Parser) (scope) :
    Stays p.tree p.stack (groups.Parser.complete_groups p scope) := by
  unfold groups.Parser.complete_groups
  repeat' first | apply close_groups | shell_step

end RustM4.ParserRoom.Shells.Pass
