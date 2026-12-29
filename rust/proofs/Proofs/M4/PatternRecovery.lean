import Proofs.M4.PatternItem

/-! Skipped braces, missing binders, reserved names and marker errors
preserve the input tape. Only actual identifier spans become names. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.patterns

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem missing {i} (ok : Safe w d p)
    (run : Parser.missing_pattern p i = .ok q) : Safe w d q := by
  rw [Parser.missing_pattern] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  cases b
  case' true =>
    obtain ⟨⟨o,r⟩,consume,run⟩ := returned run
    have start := (ok.tape.stand_in consume).1
    cases o
    case some => exact (ok.input start).hole run
  case' false => have start := ok.tape
  all_goals
    obtain ⟨_,here,run⟩ := returned run
    have tape := start.here here
    obtain ⟨lbrace,_,run⟩ := returned run
    cases lbrace
    · obtain ⟨close,_,run⟩ := returned run
      obtain ⟨s,move,run⟩ := returned run
      have valid : SameTape w s := by
        cases close
        · obtain ⟨eof,_,move⟩ := returned move
          cases eof
          · exact tape.skip move
          cases Result.ok_injective move;exact tape
        cases Result.ok_injective move;exact tape
      exact (ok.input valid).hole run
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    obtain ⟨s,loop,run⟩ := returned run
    obtain ⟨_,own,run⟩ := returned run
    have valid : SameTape w s := by
      first
      | exact SameTape.missing.1 _ _ _ loop (tape.advance take).2
      | exact SameTape.missing.2 _ _ _ loop (tape.advance take).2
    exact (ok.input (valid.own own)).hole run

theorem graced {i text} (ok : Safe w d p)
    (run : Parser.graced_pattern p text i = .ok q) : Safe w d q := by
  rw [Parser.graced_pattern] at run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨_,loop,run⟩ := returned run
  have tape := SameTape.grace _ _ loop (ok.tape.advance take).2
  obtain ⟨t,get,run⟩ := returned run
  obtain ⟨id,_,run⟩ := returned run
  cases id
  case' true =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case true =>
      obtain ⟨⟨_,_⟩,move,run⟩ := returned run
      obtain ⟨⟨_,_⟩,suf,run⟩ := returned run
      have state := (ok.input (tape.advance move).2).suffix suf
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,err,run⟩ := returned run
      exact (state.input (state.tape.error err)).binding (tape.current get).source run
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,err,run⟩ := returned run
    have state := ok.input (tape.error err)
    obtain ⟨b,_,run⟩ := returned run
    cases b
    · exact state.schedule (step := .Atom i) trivial run
    exact state.hole run

theorem collecting {i text} (ok : Safe w d p)
    (run : Parser.collecting p text i = .ok q) : Safe w d q := by
  rw [Parser.collecting] at run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  have tape := (ok.tape.advance take).2
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · obtain ⟨t,get,run⟩ := returned run
    have within := (tape.current get).source
    obtain ⟨id,_,run⟩ := returned run
    cases id
    · obtain ⟨_,err,run⟩ := returned run
      have state := ok.input (tape.error err)
      dsimp only at run
      split at run
      · obtain ⟨b,_,run⟩ := returned run
        cases b
        · exact state.schedule (step := .Atom i) trivial run
        exact state.hole run
      exact state.hole run
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    have next := (tape.advance step).2
    obtain ⟨attached,_,run⟩ := returned run
    cases attached
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,err,run⟩ := returned run
      exact (ok.input (next.error err)).binding within run
    obtain ⟨⟨b,_⟩,suf,run⟩ := returned run
    have state := (ok.input next).suffix suf
    obtain ⟨⟨_,_⟩,adjust,run⟩ := returned run
    cases b
    · cases Result.ok_injective adjust
      exact state.binding within run
    obtain ⟨_,err,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact (state.input (state.tape.error err)).binding within run
  obtain ⟨_,loop,run⟩ := returned run
  have more := SameTape.collect _ _ loop tape
  obtain ⟨id,_,run⟩ := returned run
  cases id
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,err,run⟩ := returned run
    exact (ok.input (more.error err)).hole run
  obtain ⟨⟨_,_⟩,move,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,err,run⟩ := returned run
  obtain ⟨token,last⟩ := more.advance move
  exact (ok.input (last.error err)).binding token.source run

end RustM4.ParserRoom.Safe
