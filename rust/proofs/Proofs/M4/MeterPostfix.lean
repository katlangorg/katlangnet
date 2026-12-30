import Proofs.M4.MeterBriskNames
import Proofs.M4.MeterDot
import Proofs.M4.JournalOperators

/-! Postfix dispatch replaces its continuation at zero cost.
It reads a new token before installing any further continuations. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Journal

private theorem resumed {u : Parser} {f : Result Parser}
    (push : Parser.expression p .Postfix = .ok u)
    (step : f = .ok q) (move : Brisk u.input f)
    (work : Work u.tree u.stack i f) (price : i ≤ 92) : Issued p (.Expr .Postfix) q := by
  have lt := brisk_run move step
  rw [queued push] at lt
  exact paid lt rfl ((expression push).trans (work _ step))
    (show 0 + i ≤ 0 + 92 by omega)

theorem spread_progress {t lhs} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile) :
    Brisk p.input (expression.Parser.postfix_spread p lhs) := by
  intro q get
  rw [expression.Parser.postfix_spread.eq_def] at get
  obtain ⟨_,_,get⟩ := returned get
  refine brisk_run ?_ get
  apply tick ok current live
  intro _ _
  repeat' first | apply Journal.chained | apply Journal.postfix_spread_loop | parse_step

theorem call_progress {t supply} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile) :
    Brisk p.input (expression.Parser.arguments p supply) := by
  intro q get
  rw [expression.Parser.arguments] at get
  obtain ⟨b,_,get⟩ := returned get
  cases b <;> exact delimited_progress ok current live q get

set_option maxHeartbeats 960000 in
theorem postfix_step (h : Start w p q) (run : expression.Parser.postfix p = .ok q) :
    Issued p (.Expr .Postfix) q := by
  rw [expression.Parser.postfix.eq_def] at run
  obtain ⟨cont,_,run⟩ := returned run
  cases cont
  · cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
  obtain ⟨t,current,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨spread,_,run⟩ := returned run
    cases spread
    · cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
    obtain ⟨u,push,run⟩ := returned run
    refine resumed push run ?_ (Meter.postfix_spread u n) (by decide)
    apply spread_progress (w := w) (t := t)
    · rw [queued push]; exact h.prior
    · rw [queued push]; exact current
    · simp [kind]
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨call,_,run⟩ := returned run
    cases call
    · cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
    obtain ⟨u,push,run⟩ := returned run
    refine resumed push run ?_ (Meter.arguments u _) (by decide)
    refine call_progress (w := w) (t := t) ?_ ?_ (by simp [kind])
    · rw [queued push]; exact h.prior
    rw [queued push];exact current
  case LBracket =>
    obtain ⟨owned,_,run⟩ := returned run
    cases owned
    case true => cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
    obtain ⟨u,push,run⟩ := returned run
    refine resumed push run ?_ (Meter.fresh_brackets u _) (by decide)
    refine brackets_progress (w := w) (t := t) ?_ ?_ (by simp [kind])
    · rw [queued push]; exact h.prior
    rw [queued push];exact current
  case Colon | Dot =>
    obtain ⟨u,push,run⟩ := returned run
    refine resumed (i := 34) push run ?_ ?_ (by decide)
    · apply tick (w := w) (token := t)
      · rw [queued push];exact h.prior
      · rw [queued push];exact current
      · simp [kind]
      intro _ _
      repeat' first | apply Journal.expr | apply Journal.dot | parse_step
    repeat' charge_step (first | apply Meter.dot | apply Meter.expr)
  case Tilde =>
    obtain ⟨u,push,run⟩ := returned run
    exact h.closed rfl id ((expression push).trans (Meter.reject_grace u _ run)) (by decide)
  all_goals cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)

end RustM4.ParserRoom.Meter
