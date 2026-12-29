import Proofs.M4.ExpressionDot

/-! Successive postfix handlers carry the same arena facts even when
a retired selector is recovered or a chain is rejected at its limit. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.expression

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

open Access.Root

private theorem spreads : ∀ r, SameTape.Saved w r (Parser.postfix_spread_loop r) := by
  apply Parser.postfix_spread_loop.fixpoint_induct
    (motive := fun loop => ∀ r, SameTape.Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · cases Result.ok_injective run;exact old
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact old
  obtain ⟨spread,_,run⟩ := returned run
  cases spread
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

theorem spread {n} (ok : Safe w d p)
    (run : Parser.postfix_spread p n = .ok q) : Safe w d q := by
  rw [Parser.postfix_spread] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  have tape := (ok.tape.advance take).2
  obtain ⟨attached,_,run⟩ := returned run
  cases attached
  · obtain ⟨_,loop,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,err,run⟩ := returned run
    obtain ⟨_,own,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.input (((spreads _ _ loop tape).error err).own own)
  obtain ⟨_,_,run⟩ := returned run
  exact (ok.input tape).chained run trivial

theorem postfix_step (ok : Safe w d p)
    (run : Parser.postfix p = .ok q) : Safe w d q := by
  rw [Parser.postfix] at run
  obtain ⟨continues,_,run⟩ := returned run
  cases continues
  · cases Result.ok_injective run;exact ok
  obtain ⟨t,_,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨attached,_,run⟩ := returned run
    cases attached
    · cases Result.ok_injective run;exact ok
    obtain ⟨_,plan,run⟩ := returned run
    exact (ok.expression (x := .Postfix) trivial plan).spread run
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨callable,_,run⟩ := returned run
    cases callable
    · cases Result.ok_injective run;exact ok
    obtain ⟨_,plan,run⟩ := returned run
    exact (ok.expression (x := .Postfix) trivial plan).arguments (supply := .Call n) trivial run
  case LBracket =>
    obtain ⟨owned,_,run⟩ := returned run
    cases owned
    · obtain ⟨_,plan,run⟩ := returned run
      exact (ok.expression (x := .Postfix) trivial plan).brackets run
    cases Result.ok_injective run;exact ok
  case Colon =>
    obtain ⟨_,plan,run⟩ := returned run
    have mid := ok.expression (x := .Postfix) trivial plan
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    have moved := mid.input (mid.tape.advance take).2
    obtain ⟨i,_,run⟩ := returned run
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case' true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨operand,_,run⟩ := returned run
      cases operand
      case true =>
        obtain ⟨_,step,run⟩ := returned run
        have next := moved.expression (x := .Retired i p.input.at) trivial step
        exact next.expression (x := .Primary) trivial run
    all_goals
      obtain ⟨_,err,run⟩ := returned run
      cases Result.ok_injective run
      exact (moved.input (moved.tape.error err)).result
  case Dot =>
    obtain ⟨_,plan,run⟩ := returned run
    have mid := ok.expression (x := .Postfix) trivial plan
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    exact (mid.input (mid.tape.advance take).2).dot run
  case Tilde =>
    obtain ⟨_,plan,run⟩ := returned run
    exact (ok.expression (x := .Postfix) trivial plan).reject_grace run
  all_goals cases Result.ok_injective run;exact ok

end RustM4.ParserRoom.Safe
