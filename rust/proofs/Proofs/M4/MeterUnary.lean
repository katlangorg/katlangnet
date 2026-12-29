import Proofs.M4.MeterLevel
import Proofs.M4.MeterValue
import Proofs.M4.JournalOperators

/-! A detached minus can enter recovery and requeue the unary
action. It has already consumed the minus, including on the error path. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Journal

private theorem with_minus {t} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (kind : t.kind = .Minus)
    {k : lexer.Token × reader.Reader → Result Parser}
    (call : Aeneas.Std.bind (reader.Reader.advance p.input) k = .ok q)
    (tail : ∀ t r, Keeps (stamp r) (k (t,r)))
    (work : Work p.tree p.stack 33 (Aeneas.Std.bind (reader.Reader.advance p.input) k)) :
    clock p.input < clock q.input ∧ Flow p.tree p.stack q.tree q.stack 33 :=
  ⟨tick ok current (by simp [kind]) tail q call,work _ call⟩

set_option maxHeartbeats 960000 in
theorem unary (h : Start w p q)
    (step : expression.Parser.unary p = .ok q) : Issued p (.Expr .Unary) q := by
  rw [expression.Parser.unary] at step
  obtain ⟨⟨b,m⟩,enter,step⟩ := returned step
  obtain ⟨cost,move,stopped⟩ := entered enter
  cases b
  · cases Result.ok_injective step
    exact h.stop rfl cost (by price_step) (stopped rfl)
  obtain ⟨minus,isMinus,step⟩ := returned step
  cases minus
  · obtain ⟨_,first,step⟩ := returned step
    obtain ⟨_,second,last⟩ := returned step
    exact h.pass ((cost.trans (expression first)).trans (expression second)) last
      rfl (by price_step) id id
  obtain ⟨t,current,kind⟩ := current_when isMinus
  have work := with_minus (p := m) (move.bound h.prior) current kind step
    (by
      intro _ _
      repeat' first
        | apply Journal.after_token | apply Journal.expr
        | apply Journal.placeholder | apply Journal.negate | parse_step)
    (by repeat' charge_step (first | apply Meter.negate | value_step))
  exact paid ((monotone move).trans_lt work.1) rfl (cost.trans work.2) (by price_step)

end RustM4.ParserRoom.Meter
