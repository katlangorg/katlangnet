import Proofs.M4.PatternRecovery

/-! Literal pattern payloads come from the classified token, including
the case in which an adjacent minus supplied the start of the extent. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.patterns

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem pattern_number {t sign x} (ok : Safe w d p)
    (tok : OnTape w t) (kind : t.kind = .Number)
    (run : number t sign = .ok x) : Head w.text d x := by
  rw [number.eq_def] at run
  cases h : t.payload <;> rw [h] at run
  · simp at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.number_index tok kind h
  simp at run

theorem negative {i} (ok : Safe w d p)
    (run : Parser.negative_pattern p i = .ok q) : Safe w d q := by
  rw [Parser.negative_pattern] at run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  have tape := (ok.tape.advance take).2
  obtain ⟨t,get,run⟩ := returned run
  obtain ⟨b,check,run⟩ := returned run
  cases b
  · obtain ⟨_,here,run⟩ := returned run
    obtain ⟨_,own,run⟩ := returned run
    exact (ok.input ((tape.here here).own own)).hole run
  obtain ⟨⟨_,_⟩,move,run⟩ := returned run
  have next := (tape.advance move).2
  obtain ⟨attached,_,run⟩ := returned run
  cases attached
  · obtain ⟨_,err,run⟩ := returned run
    exact (ok.input (next.error err)).hole run
  obtain ⟨x,make,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  rw [Layout.sameKind] at check
  have inside := ok.pattern_number (tape.current get) (of_decide_eq_true (Result.ok_injective check)) make
  exact ⟨ok.numbers,next,ok.entries.push_pattern push inside,ok.frames⟩

theorem identifier {text i} (ok : Safe w d p)
    (run : Parser.identifier_pattern p text i = .ok q) : Safe w d q := by
  rw [Parser.identifier_pattern] at run
  obtain ⟨⟨t,_⟩,take,run⟩ := returned run
  obtain ⟨token,tape⟩ := ok.tape.advance take
  have moved := ok.input tape
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨metaName,_,run⟩ := returned run
  cases metaName
  case' true =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case' true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨startsHere,_,run⟩ := returned run
      cases startsHere
      case true =>
        obtain ⟨n,_,run⟩ := returned run
        obtain ⟨_,plan,run⟩ := returned run
        have scheduled := moved.schedule (step := .Meta i n t.span) trivial plan
        exact scheduled.schedule (step := .Atom i) trivial run
  all_goals
    obtain ⟨⟨grace,_⟩,suf,run⟩ := returned run
    have read := moved.suffix suf
    obtain ⟨s,adjust,run⟩ := returned run
    have state : Safe w d s := by
      cases grace
      · cases Result.ok_injective adjust;exact read
      obtain ⟨_,_,adjust⟩ := returned adjust
      obtain ⟨_,err,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      exact read.input (read.tape.error err)
    obtain ⟨star,_,run⟩ := returned run
    obtain ⟨u,fixup,run⟩ := returned run
    have valid : Safe w d u := by
      cases star
      · cases Result.ok_injective fixup;exact state
      obtain ⟨_,_,fixup⟩ := returned fixup
      obtain ⟨unary,_,fixup⟩ := returned fixup
      cases unary
      · obtain ⟨⟨spread,_⟩,post,fixup⟩ := returned fixup
        have last := state.suffix post
        cases spread
        · cases Result.ok_injective fixup;exact last
        obtain ⟨_,_,fixup⟩ := returned fixup
        obtain ⟨_,err,fixup⟩ := returned fixup
        cases Result.ok_injective fixup
        exact last.input (last.tape.error err)
      cases Result.ok_injective fixup;exact state
    exact valid.binding token.source run

end RustM4.ParserRoom.Safe
