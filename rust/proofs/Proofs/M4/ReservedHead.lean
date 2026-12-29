import Proofs.M4.BodyState

/-! Rejecting a reserved boolean head skips through its closing
delimiter and any output markers. Neither skip replaces the tape. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

private theorem through_head (stop) : ∀ r,
    Returns (fun out => SameTape w r → out.1 = w.initial.input.tape)
      (Parser.reserved_literal_loop0 r stop) := by
  apply Parser.reserved_literal_loop0.fixpoint_induct stop
    (motive := fun loop => ∀ r, Returns (fun out => SameTape w r → out.1 = w.initial.input.tape) (loop r))
  · frame_admissible
  intro loop ih r out run tape
  dsimp only at run
  split at run
  · obtain ⟨⟨_,u⟩,advance,run⟩ := returned run
    exact ih u out run (tape.advance advance).2
  cases Result.ok_injective run
  exact tape

private theorem past_markers : ∀ r, SameTape.Saved w r (Parser.reserved_literal_loop1 r) := by
  apply Parser.reserved_literal_loop1.fixpoint_induct
    (motive := fun loop => ∀ r, SameTape.Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

theorem reserved_literal {stop} (ok : Safe w d p)
    (run : Parser.reserved_literal p stop = .ok q) : Safe w d q := by
  rw [Parser.reserved_literal] at run
  obtain ⟨pub,_,run⟩ := returned run
  obtain ⟨r,adjust,run⟩ := returned run
  have old : SameTape w r := by
    cases pub
    · cases Result.ok_injective adjust;exact ok.tape
    obtain ⟨⟨_,_⟩,take,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact (ok.tape.advance take).2
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,report,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,skip,run⟩ := returned run
  obtain ⟨s,stars,run⟩ := returned run
  have tape : SameTape w s := past_markers _ _ stars (through_head stop _ _ skip (old.here report))
  obtain ⟨eq,_,run⟩ := returned run
  obtain ⟨u,move,run⟩ := returned run
  have valid : SameTape w u := by
    cases eq
    · cases Result.ok_injective move;exact tape
    obtain ⟨⟨_,_⟩,take,move⟩ := returned move
    cases Result.ok_injective move;exact (tape.advance take).2
  obtain ⟨_,own,run⟩ := returned run
  cases Result.ok_injective run
  exact ok.input (valid.own own)

end RustM4.ParserRoom.Safe
