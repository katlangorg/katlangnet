import Proofs.M4.ExpressionUnary

/-! Comparison callbacks keep the link list across successive operands.
The parser only schedules another step when a suitable operator can
continue the same expression. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.expression

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem comparison {first chain previous op} (ok : Safe w d p)
    (run : Parser.comparison p first chain previous op = .ok q) : Safe w d q := by
  rw [Parser.comparison.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨r,a,v,c,s,o,_,_,_⟩,beginChain,run⟩ := returned run
  have mid : Safe w d ⟨r,a,v,c,s,o⟩ := by
    cases chain
    · obtain ⟨⟨_,_⟩,left,beginChain⟩ := returned beginChain
      obtain ⟨⟨_,_⟩,alloc,beginChain⟩ := returned beginChain
      obtain ⟨_,_,beginChain⟩ := returned beginChain
      cases Result.ok_injective beginChain
      have prior := ok.operand left
      exact prior.arena (prior.entries.chain alloc)
    cases Result.ok_injective beginChain
    exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,right,run⟩ := returned run
  obtain ⟨_,link,run⟩ := returned run
  have rhs := mid.operand right
  have state := rhs.arena (rhs.entries.link link)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨continues,_,run⟩ := returned run
    cases continues
    · exact state.chained run trivial
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    obtain ⟨_,plan,run⟩ := returned run
    exact ((state.input (rhs.tape.advance take).2).push plan trivial).push run trivial
  exact state.chained run trivial

theorem binary {left op} (ok : Safe w d p)
    (run : Parser.binary p left op = .ok q) : Safe w d q := by
  rw [Parser.binary] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,lhs,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨star,_,run⟩ := returned run
  obtain ⟨⟨s,_,_⟩,adjust,run⟩ := returned run
  have mid : Safe w d s := by
    cases star
    · cases Result.ok_injective adjust;exact ok.operand lhs
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨_,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact ok.operand lhs
  obtain ⟨⟨_,_⟩,rhs,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact (mid.operand rhs).chained run trivial

theorem operators {min} (ok : Safe w d p)
    (run : Parser.operators p min = .ok q) : Safe w d q := by
  rw [Parser.operators] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ok
  split at run
  · cases Result.ok_injective run;exact ok
  obtain ⟨continues,_,run⟩ := returned run
  cases continues
  · cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  have next := (ok.input (ok.tape.advance take).2).push plan trivial
  obtain ⟨s,step,run⟩ := returned run
  have state : Safe w d s := by
    split at step <;> exact next.push step trivial
  obtain ⟨_,_,run⟩ := returned run
  exact state.push run trivial

end RustM4.ParserRoom.Safe
