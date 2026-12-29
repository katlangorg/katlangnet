import Proofs.M4.MeterWork
import Proofs.M4.MeterEmit

/-! Simple operands and leaf expressions need at most one node.
Stripping a misplaced spread only changes the register and reader. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem operand (p : Parser) (n issue) :
    Work p.tree p.stack 0 (expression.Parser.operand p n issue) := by
  unfold expression.Parser.operand
  repeat' free_step

theorem node {f span} {depth : Usize} (edge : Ranked p.tree → Edge p.tree f depth.val) :
    Work p.tree p.stack 1 (expression.Parser.yield_node p f span depth) := by
  intro q get
  rw [expression.Parser.yield_node] at get
  obtain ⟨⟨_,_⟩,make,get⟩ := returned get
  cases Result.ok_injective get
  exact (emit make edge).flow _

theorem placeholder (p : Parser) (pos) :
    Work p.tree p.stack 1 (expression.Parser.placeholder p pos) :=
  node (fun _ => trivial)

theorem after_token (p : Parser) (t) :
    Work p.tree p.stack 1 (expression.Parser.after_token p t) := placeholder _ _

scoped macro "value_step" : tactic => `(tactic|
  first
  | apply Meter.operand
  | (apply Meter.node; exact fun _ => trivial)
  | apply Meter.placeholder
  | apply Meter.after_token
  | storage_step)

theorem negate (p : Parser) (op) :
    Work p.tree p.stack 1 (expression.Parser.negate p op) := by
  unfold expression.Parser.negate
  repeat' charge_step value_step

end RustM4.ParserRoom.Meter
