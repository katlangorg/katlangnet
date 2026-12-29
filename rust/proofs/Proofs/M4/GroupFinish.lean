import Proofs.M4.GroupReports
import Proofs.M4.ClauseAppend

/-! A one-clause ordinary group is reclassified in place. Every
other group takes the marker and arity paths, then the parser appends
one declaration per ordered family to the enclosing scope. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.groups

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem complete_group {id} (ok : Safe w d p)
    (run : Parser.complete_group p id = .ok q) : Safe w d q := by
  rw [Parser.complete_group] at run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨c,_⟩,edit,run⟩ := returned run
      cases Result.ok_injective run
      exact ok.arena (ok.edit_clauses edit {c with grouping := .Ordinary})
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨mixed,_,run⟩ := returned run
    obtain ⟨⟨r,_⟩,adjust,run⟩ := returned run
    have old : SameTape w r := by
      cases mixed
      · cases Result.ok_injective adjust;exact ok.tape
      obtain ⟨_,err,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact ok.tape.error err
    obtain ⟨u,walk,run⟩ := returned run
    have valid : SameTape w u := by
      first
      | exact (family_markers _ _ _ _).1 _ _ _ _ walk old
      | exact (family_markers _ _ _ _).2 _ _ _ _ walk old
    have mid := ok.input valid
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact mid
    obtain ⟨_,args,run⟩ := returned run
    exact (mid.check_arities args).check_arities run

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    SavedParts w d ⟨r,t,v,c,s,o⟩ (Parser.complete_groups_loop r t v c s o b table place items opens n i) := by
  apply Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop r t v c s o i))
  · frame_admissible
  intro loop ih r t v c s o i out run ok
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,finish,run⟩ := returned run
  obtain ⟨a,declare,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  have mid := ok.complete_group finish
  exact ih u.input a u.numbers u.declarations u.stack u.result j out run
    (mid.arena (mid.entries.declare declare))

theorem complete_groups {scope} (ok : Safe w d p)
    (run : Parser.complete_groups p scope = .ok q) : Safe w d q := by
  rw [Parser.complete_groups] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact close_groups _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop ok

end RustM4.ParserRoom.Safe
