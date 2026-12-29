import Proofs.M4.Weights
import Proofs.M4.MeterValue

/-! A chain that exceeds the depth limit installs no new expression.
For each emitted expression the stored depth strictly exceeds
the measured child depth, even with saturating arithmetic. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

private theorem successor {prev cap : Nat} (high : 4294967295 ≤ cap)
    (low : min cap (prev + 1) ≤ 256) : prev < min cap (prev + 1) := by omega

theorem chained {f left op} {depth : Usize}
    (edge : ∀ k, depth.val < k → k ≤ 256 → Ranked p.tree → Edge p.tree f k) :
    Work p.tree p.stack 1 (expression.Parser.chained p f left depth op) := by
  intro q get
  rw [expression.Parser.chained] at get
  obtain ⟨d,compute,get⟩ := returned get
  cases Result.ok_injective compute
  split at get
  · obtain ⟨_,_,get⟩ := returned get
    cases Result.ok_injective get
    exact (Flow.refl _ _).raise (Nat.zero_le _)
  next small =>
    obtain ⟨_,_,get⟩ := returned get
    have le : (core.num.Usize.saturating_add depth 1#usize).val ≤ 256 :=
      Nat.le_of_not_gt small
    have lt : depth.val < (core.num.Usize.saturating_add depth 1#usize).val := by
      rw [Structural.saturated] at le ⊢
      exact successor Driver.platform le
    exact node (edge _ lt le) _ get

scoped macro "chained_step" : tactic => `(tactic|
  first | (apply Meter.chained; intros; trivial) | value_step)

theorem binary (p : Parser) (left op) :
    Work p.tree p.stack 1 (expression.Parser.binary p left op) := by
  unfold expression.Parser.binary
  repeat' charge_step chained_step

end RustM4.ParserRoom.Meter
