import Proofs.M4.ExpressionStart

/-! Scheduling precedence steps and recovering a separated minus
preserve the raw tables. A spread used as an operand may be stripped
without removing the earlier nodes from the arena. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.expression

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem push {x} (ok : Safe w d p)
    (run : parser.Parser.expression p x = .ok q)
    (valid : ExpressionSlots w.text x) : Safe w d q := ok.expression valid run

theorem level {b} (ok : Safe w d p)
    (run : Parser.level p = .ok (b,q)) : Safe w d q := by
  rw [Parser.level] at run
  obtain ⟨⟨entry,_⟩,start,run⟩ := returned run
  have tape := ok.tape.enter start
  cases entry
  · cases Result.ok_injective run;exact ok.input tape
  obtain ⟨_,plan,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨ok.numbers,tape,ok.entries,ok.frames.push plan trivial⟩

theorem begin_expression {min} (ok : Safe w d p)
    (run : Parser.begin_expression p min = .ok q) : Safe w d q := by
  rw [Parser.begin_expression] at run
  obtain ⟨⟨entry,_⟩,level,run⟩ := returned run
  have mid := ok.level level
  cases entry
  · cases Result.ok_injective run;exact mid
  obtain ⟨_,plan,run⟩ := returned run
  have next := mid.push plan trivial
  split at run
  · obtain ⟨neg,_,run⟩ := returned run
    cases neg
    · exact next.push run trivial
    exact next.prefix_not run
  exact next.push run trivial

theorem power (ok : Safe w d p)
    (run : Parser.power p = .ok q) : Safe w d q := by
  rw [Parser.power] at run
  obtain ⟨caret,_,run⟩ := returned run
  cases caret
  · cases Result.ok_injective run;exact ok
  obtain ⟨continues,_,run⟩ := returned run
  cases continues
  · cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  have mid := (ok.input (ok.tape.advance take).2).push plan trivial
  exact mid.push run trivial

theorem operand {n issue m} (ok : Safe w d p)
    (run : Parser.operand p n issue = .ok (m,q)) : Safe w d q := by
  rw [Parser.operand] at run
  obtain ⟨e,_,run⟩ := returned run
  cases k : e.form <;> rw [k] at run
  case Spread =>
    obtain ⟨r,report,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    have tape : SameTape w r := by
      split at report
      · exact ok.tape.here report
      exact ok.tape.error report
    exact ok.input tape
  all_goals cases Result.ok_injective run;exact ok

theorem negate {op} (ok : Safe w d p)
    (run : Parser.negate p op = .ok q) : Safe w d q := by
  rw [Parser.negate] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact (ok.operand read).emit run trivial

theorem unary (ok : Safe w d p)
    (run : Parser.unary p = .ok q) : Safe w d q := by
  rw [Parser.unary] at run
  obtain ⟨⟨entry,_⟩,level,run⟩ := returned run
  have mid := ok.level level
  cases entry
  · cases Result.ok_injective run;exact mid
  obtain ⟨minus,_,run⟩ := returned run
  cases minus
  · obtain ⟨_,power,run⟩ := returned run
    obtain ⟨_,post,run⟩ := returned run
    exact ((mid.push power trivial).push post trivial).push run trivial
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  have tape := (mid.tape.advance take).2
  obtain ⟨detached,_,run⟩ := returned run
  cases detached
  · obtain ⟨_,plan,run⟩ := returned run
    exact ((mid.input tape).push plan trivial).push run trivial
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨boundary,_,run⟩ := returned run
  cases boundary
  · obtain ⟨_,err,run⟩ := returned run
    obtain ⟨decl,_,run⟩ := returned run
    cases decl
    · exact (mid.input (tape.error err)).push run trivial
    obtain ⟨_,own,run⟩ := returned run
    exact (mid.input ((tape.error err).own own)).after_token run
  obtain ⟨⟨o,_⟩,stand,run⟩ := returned run
  have next := mid.input (tape.stand_in stand).1
  cases o
  case' some =>
    obtain ⟨attached,_,run⟩ := returned run
    cases attached
    case true =>
      obtain ⟨_,hole,run⟩ := returned run
      exact (next.placeholder hole).negate run
  all_goals
    obtain ⟨_,err,run⟩ := returned run
    obtain ⟨_,own,run⟩ := returned run
    exact (next.input ((next.tape.error err).own own)).after_token run

end RustM4.ParserRoom.Safe
