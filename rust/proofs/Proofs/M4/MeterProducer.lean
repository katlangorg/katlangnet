import Proofs.M4.MeterBriskNames
import Proofs.M4.MeterRecover
import Proofs.M4.MeterUnexpected
import Proofs.M4.MeterBegins

/-! A primary can start after unsuccessful operand recovery.
Reserve one node for that attempt. On a stationary transition
only an unexpected token or completed recovery can supply a value. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

structure Stage (p m : Parser) : Prop where
  cost : Flow p.tree p.stack m.tree m.stack 1
  move : Tracked (stamp p.input) (stamp m.input)

variable {m : Parser}

theorem Stage.finish (before : Stage p m) (lt : clock m.input < clock q.input)
    (work : Flow m.tree m.stack q.tree q.stack i) (cap : i ≤ 400) :
    Issued p (.Expr .Primary) q :=
  paid ((monotone before.move).trans_lt lt) rfl (before.cost.trans work)
    (show 1 + i ≤ 32 + 412 by omega)

theorem Stage.other {t} (before : Stage p m) (h : Start w p q)
    (read : reader.Reader.current m.input = .ok t)
    (run : grammar.Parser.unexpected m t = .ok q) : Issued p (.Expr .Primary) q := by
  have work := before.cost.trans (unexpected _ _ _ run)
  by_cases lt : clock p.input < clock q.input
  · exact paid lt rfl work (by decide)
  refine h.closed rfl ?_ work (by decide)
  intro hot
  have wait : Start w p m := ⟨h.prior,h.live,before.move⟩
  have later : clock m.input ≤ clock q.input := monotone (Journal.unexpected _ _ _ run)
  have still := wait.ordinary (by have := wait.mono; omega) hot
  exact lt (wait.mono.trans_lt (unexpected_moves (before.move.bound h.prior) still read run))

theorem Stage.literal {t u f span} (before : Stage p m) (ok : Journal.OnTape w (stamp m.input))
    (current : reader.Reader.current m.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (take : reader.Reader.advance m.input = .ok (u,r))
    (edge : Ranked m.tree → Edge m.tree f 0)
    (run : expression.Parser.yield_node {m with input := r} f span 0#usize = .ok q) :
    Issued p (.Expr .Primary) q := by
  have lt := advance ok current live take
  have le : clock r ≤ clock q.input :=
    monotone (Journal.yield_node {m with input := r} _ _ _ _ run)
  exact before.finish (lt.trans_le le) (node (p := {m with input := r}) edge _ run) (by decide)

theorem text_edge {t f} (make : grammar.text_form t = .ok f) : Ranked a → Edge a f 0 := by
  rw [grammar.text_form] at make
  cases h : t.payload <;> rw [h] at make
  · simp at make
  · simp at make
  cases Result.ok_injective make
  exact fun _ => trivial

theorem leading_star (p : Parser) (t) :
    Work p.tree p.stack 32 (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' charge_step (first | apply Meter.placeholder | apply Meter.expr)

theorem negation_progress {t} (ok : Journal.OnTape w (stamp p.input))
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (move : Tracked (stamp p.input) (stamp r))
    (step : expression.Parser.prefix_not {p with input := r} = .ok q) :
    clock p.input < clock q.input := by
  rw [expression.Parser.prefix_not] at step
  obtain ⟨⟨_,_⟩,take,step⟩ := returned step
  obtain ⟨_,one,two⟩ := returned step
  rw [queued two,queued one]
  exact past ok read live move take

end RustM4.ParserRoom.Meter
