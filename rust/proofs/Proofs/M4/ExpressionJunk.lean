import Proofs.M4.ExpressionStart

/-! Advancing past stray operators, delimiters and misplaced stars
never introduces an identifier or number into a placeholder. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.grammar

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem junk {t issue} (ok : Safe w d p)
    (run : Parser.junk p t issue = .ok q) : Safe w d q := by
  rw [Parser.junk] at run
  obtain ⟨_,err,run⟩ := returned run
  obtain ⟨_,skip,run⟩ := returned run
  exact (ok.input ((ok.tape.error err).skip skip)).placeholder run

private theorem stars : ∀ r, SameTape.Saved w r (Parser.initial_star_loop r) := by
  apply Parser.initial_star_loop.fixpoint_induct
    (motive := fun loop => ∀ r, SameTape.Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

theorem initial_star {t} (ok : Safe w d p)
    (run : Parser.initial_star p t = .ok q) : Safe w d q := by
  rw [Parser.initial_star] at run
  obtain ⟨_,err,run⟩ := returned run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨_,loop,run⟩ := returned run
  have tape := stars _ _ loop ((ok.tape.error err).advance take).2
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨unary,_,run⟩ := returned run
  cases unary
  case' true =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case true => exact (ok.input tape).expression (x := .Unary) trivial run
  all_goals
    obtain ⟨_,own,run⟩ := returned run
    exact (ok.input (tape.own own)).placeholder run

theorem unexpected {t} (ok : Safe w d p)
    (run : Parser.unexpected p t = .ok q) : Safe w d q := by
  rw [Parser.unexpected] at run
  obtain ⟨owed,_,run⟩ := returned run
  obtain ⟨closer,_,run⟩ := returned run
  obtain ⟨r,move,run⟩ := returned run
  have tape := ok.tape
  have valid : SameTape w r := by
    cases closer <;> cases owed
    case' true.false =>
      obtain ⟨inside,_,move⟩ := returned move
      cases inside
      case true => cases Result.ok_injective move;exact tape
    all_goals
      obtain ⟨_,err,move⟩ := returned move
      have next := tape.error err
      first
      | cases Result.ok_injective move;exact next
      | obtain ⟨eof,_,move⟩ := returned move
        cases eof
        · exact next.skip move
        cases Result.ok_injective move;exact next
  exact (ok.input valid).placeholder run

end RustM4.ParserRoom.Safe
