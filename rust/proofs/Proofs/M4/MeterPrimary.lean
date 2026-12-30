import Proofs.M4.MeterProducer
import Proofs.M4.MeterSpelling
import Proofs.M4.MeterOpening

/-! Exhaust the primary dispatch. A bracket can reserve a new
list only after reading an actual opening bracket. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

set_option maxHeartbeats 1600000 in
theorem primary (h : Start w p q)
    (run : grammar.Parser.primary p = .ok q) : Issued p (.Expr .Primary) q := by
  rw [grammar.Parser.primary.eq_def] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false =>
    have before : Stage p p := ⟨(Flow.refl _ _).raise (by decide),Journal.Tracked.refl _⟩
    have ok := h.prior
  case' true =>
    obtain ⟨⟨b,m⟩,recover,run⟩ := returned run
    have before : Stage p m := ⟨recover_operand _ _ recover,Journal.recover_operand _ _ recover⟩
    have ok := before.move.bound h.prior
    cases b
    case true =>
      cases Result.ok_injective run
      by_cases lt : clock p.input < clock q.input
      · exact paid lt rfl before.cost (by decide)
      exact h.closed rfl (fun hot => lt (recover_moves h.prior hot recover)) before.cost (by decide)
  all_goals
    obtain ⟨t,current,run⟩ := returned run
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      cases payload : t.payload <;> rw [payload] at run
      · simp at run
      · exact before.literal ok current (by simp [kind]) take (by intros; trivial) run
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      exact before.literal ok current (by simp [kind]) take (text_edge make) run
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact before.literal ok current (by simp [kind]) take (by intros; trivial) run
    case Identifier | Tilde =>
      exact before.finish (spelling_progress ok current (by simp [kind]) run)
        (identifier _ _ run) (by decide)
    case LParen | LBrace =>
      exact before.finish (delimited_progress ok current (by simp [kind]) _ run)
        (delimited _ _ _ run) (by decide)
    case LBracket =>
      exact before.finish (brackets_progress ok current (by simp [kind]) _ run)
        (fresh_brackets _ _ _ run) (by decide)
    case Star =>
      exact before.finish (initial_star ok current (by simp [kind]) run)
        (leading_star _ _ _ run) (by decide)
    case KeywordNot =>
      obtain ⟨_,report,run⟩ := returned run
      have move := Journal.error _ _ _ _ report
      have lt := negation_progress ok current (by simp [kind]) move run
      have spend := prefix_not _ _ run
      exact before.finish lt spend (by decide)
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact before.finish (junk_moves ok current (by simp [kind]) run)
        (junk _ _ _ _ run) (by decide)
    case KeywordOpen | Semicolon | Colon =>
      exact before.finish (junk_moves ok current (by simp [kind]) run)
        (junk _ _ _ _ run) (by decide)
    all_goals exact before.other h current run

end RustM4.ParserRoom.Meter
