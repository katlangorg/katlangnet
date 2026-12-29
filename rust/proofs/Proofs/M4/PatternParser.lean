import Proofs.M4.PatternLiteral

/-! Complete pattern dispatch. Closing a nested head consumes the
offset saved when its pattern list was allocated. Changing a binder
to a meta parameter preserves the original identifier. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.patterns

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem atom {text i} (ok : Safe w d p)
    (run : Parser.atom p text i = .ok q) : Safe w d q := by
  rw [Parser.atom] at run
  obtain ⟨t,get,run⟩ := returned run
  have token := ok.tape.current get
  cases kind : t.kind <;> rw [kind] at run
  case Identifier => exact ok.identifier run
  case Star => exact ok.collecting run
  case Tilde => exact ok.graced run
  case Minus => exact ok.negative run
  case Number =>
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    obtain ⟨_,make,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨ok.numbers,(ok.tape.advance take).2,
      ok.entries.push_pattern push (ok.pattern_number token kind make),ok.frames⟩
  case StringLiteral =>
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    cases h : t.payload <;> rw [h] at run
    · simp at run
    · simp at run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨ok.numbers,(ok.tape.advance take).2,
      ok.entries.push_pattern push (token.string kind _ h),ok.frames⟩
  case KeywordTrue | KeywordFalse =>
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨ok.numbers,(ok.tape.advance take).2,ok.entries.push_pattern push trivial,ok.frames⟩
  case LParen | LBracket =>
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    obtain ⟨⟨items,a⟩,alloc,run⟩ := returned run
    obtain ⟨entries,small⟩ := ok.entries.parameters alloc
    have state : Safe w d {p with input := r, tree := a} :=
      ⟨ok.numbers,(ok.tape.advance take).2,entries,ok.frames⟩
    obtain ⟨errs,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    have next := state.schedule (step := .Close i items p.input.at errs) small push
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨close,_,run⟩ := returned run
    cases close
    · exact next.item run
    cases Result.ok_injective run;exact next
  all_goals exact ok.missing run

theorem patterns {step text} (ok : Safe w d p)
    (valid : ActionSlots w.text (.Pattern step))
    (run : Parser.parse_pattern p text step = .ok q) : Safe w d q := by
  rw [Parser.parse_pattern.eq_def] at run
  cases step with
  | Atom =>
    obtain ⟨⟨beginning,r⟩,enter,run⟩ := returned run
    have tape := ok.tape.enter enter
    cases beginning
    · cases Result.ok_injective run;exact ok.input tape
    obtain ⟨stack,push,run⟩ := returned run
    have state : Safe w d {p with input := r, stack := stack} :=
      ⟨ok.numbers,tape,ok.entries,ok.frames.push push trivial⟩
    exact state.atom run
  | Close => exact ok.close_pattern valid run
  | More =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨comma,_,run⟩ := returned run
    cases comma
    case true =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      exact (ok.input (ok.tape.advance take).2).item run
    obtain ⟨same,_,run⟩ := returned run
    cases same
    · cases Result.ok_injective run;exact ok
    obtain ⟨begins,_,run⟩ := returned run
    cases begins
    · cases Result.ok_injective run;exact ok
    obtain ⟨star,_,run⟩ := returned run
    cases star
    case' true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨unary,_,run⟩ := returned run
      cases unary
      · cases Result.ok_injective run;exact ok
    all_goals
      obtain ⟨_,report,run⟩ := returned run
      exact (ok.input (ok.tape.unseparated report)).item run
  | Meta =>
    obtain ⟨x,read,run⟩ := returned run
    have validName := ok.entries.pattern read
    cases x
    case' Bind =>
      obtain ⟨b,_,run⟩ := returned run
      cases b
      case true =>
        obtain ⟨_,put,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨ok.numbers,ok.tape,ok.entries.rebind put validName,ok.frames⟩
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,err,run⟩ := returned run
      cases Result.ok_injective run
      exact ok.input (ok.tape.error err)

end RustM4.ParserRoom.Safe
