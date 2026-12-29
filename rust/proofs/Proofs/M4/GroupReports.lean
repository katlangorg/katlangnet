import Proofs.M4.BodyState

/-! Clause-shape diagnostics leave the source tape intact, whether
a reference branch exists or recovery already invalidated the head. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.groups

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

private theorem arities (t v c s o id ref output spelling expected) : ∀ r j,
    SameTape.Saved w r (Parser.check_arities_loop r t v c s o id ref output spelling expected j) := by
  apply Parser.check_arities_loop.fixpoint_induct t v c s o id ref output spelling expected
    (motive := fun loop => ∀ r j, SameTape.Saved w r (loop r j))
  · frame_admissible
  intro loop ih r j out run tape
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact tape
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,adjust,run⟩ := returned run
  obtain ⟨k,_,run⟩ := returned run
  apply ih u k out run
  split at adjust
  · cases Result.ok_injective adjust;exact tape
  split at adjust
  · exact tape.error adjust
  cases Result.ok_injective adjust;exact tape

theorem check_arities {id ref output} (ok : Safe w d p)
    (run : Parser.check_arities p id ref output = .ok q) : Safe w d q := by
  rw [Parser.check_arities] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,check,run⟩ := returned run
  cases Result.ok_injective run
  exact ok.input (arities _ _ _ _ _ _ _ _ _ _ _ _ _ check ok.tape)

theorem family_markers (t c id n) :
    (∀ r first i, SameTape.Saved w r (Parser.complete_group_loop0 r t c id n first i)) ∧
    (∀ r first i, SameTape.Saved w r (Parser.complete_group_loop1 r t c id n first i)) := by
  constructor
  all_goals
    first
    | apply Parser.complete_group_loop0.fixpoint_induct t c id n
        (motive := fun loop => ∀ r first i, SameTape.Saved w r (loop r first i))
    | apply Parser.complete_group_loop1.fixpoint_induct t c id n
        (motive := fun loop => ∀ r first i, SameTape.Saved w r (loop r first i))
    · frame_admissible
    intro loop ih r first i out run tape
    dsimp only at run
    split at run
    case isFalse => cases Result.ok_injective run;exact tape
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨s,_⟩,adjust,run⟩ := returned run
    have mid : SameTape w s := by
      split at adjust
      · obtain ⟨_,err,adjust⟩ := returned adjust
        cases Result.ok_injective adjust;exact tape.error err
      cases Result.ok_injective adjust;exact tape
    obtain ⟨⟨u,next⟩,move,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    apply ih u next j out run
    split at move
    · obtain ⟨_,err,move⟩ := returned move
      cases Result.ok_injective move;exact mid.error err
    cases Result.ok_injective move;exact mid

end RustM4.ParserRoom.Safe
