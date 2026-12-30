import Proofs.M4.MeterBrisk
import Proofs.M4.MeterWork
import Proofs.M4.BlockLevel
import Proofs.M4.UseTail

/-! Transferring credit down through a list or precedence level
requires a new leading producer on the live stack. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem entered {b : Bool} (run : expression.Parser.level p = .ok (b,q)) :
    Flow p.tree p.stack q.tree q.stack 0 ∧
    Tracked (stamp p.input) (stamp q.input) ∧ (b = false → q.input.stopped = true) := by
  rw [expression.Parser.level] at run
  obtain ⟨⟨flag,r⟩,entry,run⟩ := returned run
  have move : Tracked (stamp p.input) (stamp r) := Journal.enter _ _ _ entry
  cases flag
  · cases Result.ok_injective run
    exact ⟨Flow.refl _ _,move,fun _ => Blocks.Expr.rejected entry⟩
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨Flow.plan p.tree push rfl,move,by simp⟩

theorem queued {e} (run : Parser.expression p e = .ok q) : q.input = p.input := by
  rw [Parser.expression] at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

theorem front {m : Parser} {e} (flow : Flow p.tree p.stack m.tree m.stack i)
    (last : Parser.expression m e = .ok q) (stack : Machine.Pending p.stack xs)
    (after : Machine.Pending q.stack ys) (due : Due q.input (.Expr e)) :
    Credit q.input ys 288 := by
  obtain ⟨zs,ok,_⟩ := flow _ stack
  rw [Parser.expression] at last
  obtain ⟨_,push,last⟩ := returned last
  cases Result.ok_injective last
  rw [Uses.one_stack after (Targets.pushed ok push)]
  exact .due due

theorem Start.pass {m : Parser} {e} (h : Start w p q)
    (flow : Flow p.tree p.stack m.tree m.stack i)
    (step : Parser.expression m e = .ok q) (empty : key x = [])
    (price : i + fee (.Expr e) ≤ minimumFee x)
    (old : Due p.input x → Ordinary p.input)
    (new : Ordinary q.input → Due q.input (.Expr e)) : Issued p x q := by
  have cost := flow.trans (expression step)
  by_cases lt : clock p.input < clock q.input
  · exact paid lt empty cost (by omega)
  have equal := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  intro xs prior
  refine h.transfer empty cost price ?_ xs prior
  intro due ys after
  exact front (p := p) flow step prior after (new (h.ordinary equal (old due)))

theorem current_when {kind} (isKind : reader.Reader.is r kind = .ok true) :
    ∃ t, reader.Reader.current r = .ok t ∧ t.kind = kind := by
  rw [reader.Reader.is] at isKind
  obtain ⟨t,current,yes⟩ := returned isKind
  exact ⟨t,current,token_is yes⟩

end RustM4.ParserRoom.Meter
