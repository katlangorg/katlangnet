import Proofs.M4.MeterChained
import Proofs.M4.MeterPrivate

/-! A call can introduce one temporary argument bundle. Its
destination is fresh even when the tail contains many items.
Only the member case introduces a receiver edge. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem finish_call (p : Parser) (supply args start) :
    Work p.tree p.stack 2 (expression.Parser.complete_call p supply args start) := by
  intro q get
  rw [expression.Parser.complete_call.eq_def] at get
  cases supply with
  | Call callee =>
    cases args
    · simp at get
    obtain ⟨_,_,get⟩ := returned get
    exact (chained (p := p) (by intros; trivial) _ get).raise (by decide)
  | Member receiver spelling fallback dot =>
    obtain ⟨e,read,get⟩ := returned get
    refine (chained (p := p) ?_ _ get).raise (by decide)
    intro k lt le _
    exact ⟨le,e,Blocks.read_node read,lt⟩
  | SpreadReceiver receiver callee dot =>
    obtain ⟨⟨rows,a⟩,make,get⟩ := returned get
    obtain ⟨b,put,get⟩ := returned get
    obtain ⟨c,copy,get⟩ := returned get
    have bill : Spent p.tree c 1 := by
      cases args
      · cases Result.ok_injective copy;exact single make put
      exact extra make put copy
    obtain ⟨_,_,get⟩ := returned get
    exact (bill.flow p.stack).trans
      (chained (p := { p with tree := c }) (by intros; trivial) _ get)

theorem retired (p : Parser) (lhs op) :
    Work p.tree p.stack 2 (expression.Parser.retired p lhs op) := by
  intro q get
  rw [expression.Parser.retired.eq_def] at get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨r,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,make,get⟩ := returned get
  obtain ⟨a,save,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  exact ((single make save).flow p.stack).trans
    (chained (p := { p with input := r, tree := a }) (by intros;trivial) _ get)

theorem close_brackets (p : Parser) (lhs items start) :
    Work p.tree p.stack 1 (expression.Parser.close_brackets p lhs items start) := by
  unfold expression.Parser.close_brackets
  repeat' charge_step chained_step

end RustM4.ParserRoom.Meter
