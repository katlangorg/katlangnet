import Proofs.M4.ExpressionNames

/-! A missing member can leave a stand-in or an error. When a name
is returned the span on the dot and the one on the lexical reference
come from the very same token. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.grammar

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem reject_grace (ok : Safe w d p)
    (run : Parser.reject_grace p = .ok q) : Safe w d q := by
  rw [Parser.reject_grace] at run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  have mid := (ok.input (ok.tape.advance take).2).tildes read
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,err,run⟩ := returned run
  obtain ⟨_,own,run⟩ := returned run
  cases Result.ok_injective run
  exact mid.input ((mid.tape.error err).own own)

theorem dot_name {dot o} (ok : Safe w d p)
    (run : Parser.dot_name p dot = .ok (o,q)) :
    Safe w d q ∧ ∀ s i, o = some (s,i) → Words.Within w.text s := by
  rw [Parser.dot_name] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  case' true =>
    obtain ⟨attached,_,run⟩ := returned run
    cases attached
    case true =>
      obtain ⟨⟨_,_⟩,read,run⟩ := returned run
      have mid := ok.tildes read
      obtain ⟨id,_,run⟩ := returned run
      cases id
      case' true =>
        obtain ⟨same,_,run⟩ := returned run
        cases same
        case true =>
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,take,run⟩ := returned run
          obtain ⟨tok,tape⟩ := mid.tape.advance take
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,make,run⟩ := returned run
          cases Result.ok_injective run
          refine ⟨(mid.input tape).reference tok.source make,?_⟩
          intro s i eq
          cases eq
          exact tok.source
      all_goals
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,err,run⟩ := returned run
        obtain ⟨_,own,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨mid.input ((mid.tape.error err).own own),by simp⟩
  all_goals
    obtain ⟨id,_,run⟩ := returned run
    cases id
    · obtain ⟨⟨bad,_⟩,stand,run⟩ := returned run
      have tape := (ok.tape.stand_in stand).1
      cases bad
      · obtain ⟨_,here,run⟩ := returned run
        obtain ⟨_,own,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨ok.input ((tape.here here).own own),by simp⟩
      cases Result.ok_injective run
      exact ⟨ok.input tape,by simp⟩
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    obtain ⟨tok,tape⟩ := ok.tape.advance take
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨(ok.input tape).reference tok.source make,?_⟩
    intro s i eq
    cases eq
    exact tok.source

end RustM4.ParserRoom.Safe
