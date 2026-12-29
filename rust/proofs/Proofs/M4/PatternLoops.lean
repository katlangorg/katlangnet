import Proofs.M4.ReaderRecovery
import Proofs.M4.RootReturns

/-! Skipping malformed pattern syntax only advances the reader.
These loop invariants hold at every returned depth and on either path
into the missing-pattern recovery code. -/

namespace RustM4.ParserRoom.SameTape

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.patterns

variable {w : Driver.SourceFile}

abbrev Saved (w : Driver.SourceFile) (r : reader.Reader) :=
  Returns (fun s => SameTape w r → SameTape w s)

theorem collect : ∀ r, Saved w r (Parser.collecting_loop r) := by
  apply Parser.collecting_loop.fixpoint_induct (motive := fun loop => ∀ r, Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

theorem grace : ∀ r, Saved w r (Parser.graced_pattern_loop r) := by
  apply Parser.graced_pattern_loop.fixpoint_induct (motive := fun loop => ∀ r, Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact old
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

theorem suffix_loop (k) : ∀ r, Saved w r (Parser.consume_postfix_loop r k) := by
  apply Parser.consume_postfix_loop.fixpoint_induct k
    (motive := fun loop => ∀ r, Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact old
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

theorem missing :
    (∀ r d, Saved w r (Parser.missing_pattern_loop0 r d)) ∧
    (∀ r d, Saved w r (Parser.missing_pattern_loop1 r d)) := by
  constructor
  all_goals
    first
    | apply Parser.missing_pattern_loop0.fixpoint_induct
        (motive := fun loop => ∀ r d, Saved w r (loop r d))
    | apply Parser.missing_pattern_loop1.fixpoint_induct
        (motive := fun loop => ∀ r d, Saved w r (loop r d))
    · frame_admissible
    intro loop ih r d s run old
    dsimp only at run
    split at run
    · obtain ⟨b,_,run⟩ := returned run
      cases b
      · obtain ⟨⟨_,q⟩,take,run⟩ := returned run
        have valid := (old.advance take).2
        obtain ⟨⟨_,inc⟩,_,run⟩ := returned run
        cases inc
        · obtain ⟨close,_,run⟩ := returned run
          cases close
          · exact ih q d s run valid
          obtain ⟨j,_,run⟩ := returned run
          exact ih q j s run valid
        obtain ⟨j,_,run⟩ := returned run
        exact ih q j s run valid
      cases Result.ok_injective run
      exact old
    cases Result.ok_injective run
    exact old

end RustM4.ParserRoom.SameTape
