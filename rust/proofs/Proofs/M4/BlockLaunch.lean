import Proofs.M4.BlockPath

/-! Composition for expressions. A successful handler ends with a
usable register, schedules a producer, or stops before dispatch. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

abbrev Launch (a : raw.Tree) (s : Stack) :=
  Returns (fun q => Tail a s true → Active q)

abbrev Continue (p : Parser) :=
  Returns (fun q => Carry p.tree p.stack p.result → Active q)

theorem skip {m : Result α} {k : α → Result Parser}
    (tail : ∀ u, Launch a s (k u)) : Launch a s (Aeneas.Std.bind m k) := by
  intro q get
  obtain ⟨_,_,endRun⟩ := returned get
  exact tail _ q endRun

theorem step [View α] {m : Result α} {k : α → Result Parser}
    (first : Path.Stays a s m)
    (tail : ∀ u, Launch (View.tree a u) (View.stack s u) (k u)) :
    Launch a s (Aeneas.Std.bind m k) := by
  intro q get ok
  obtain ⟨v,read,endRun⟩ := returned get
  have move := first _ read
  have next := tail v q endRun
  rw [move.stack] at next
  exact next (ok.move move.tree)

theorem impossible (a s e) : Launch a s (.fail e) := by
  intro q get
  simp at get

theorem schedule (p : Parser) (e)
    (before : consumes (.Expr e) = false) (after : produces (.Expr e) = true)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = []) :
    Launch p.tree p.stack (Parser.expression p e) :=
  fun _ get ok => Tail.active (Tail.expr get ok before after empty idle)

theorem suspend {e} {k : Parser → Result Parser}
    (before : consumes (.Expr e) = true) (after : produces (.Expr e) = true)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = [])
    (tail : ∀ y, Launch y.tree y.stack (k y)) :
    Launch p.tree p.stack (Aeneas.Std.bind (Parser.expression p e) k) := by
  intro q get ok
  obtain ⟨u,put,get⟩ := returned get
  exact tail _ q get (Tail.expr put ok before after empty idle)

theorem plain {f span chain}
    (call : expression.Parser.yield_node p f span chain = .ok q)
    (ok : Tail p.tree p.stack true)
    (noBlock : ∀ i, f = .Block i → False)
    (noSpread : ∀ i pos, f = .Spread i pos → False) : Active q := by
  obtain ⟨_,prior,valid,t⟩ := ok
  have ans := yielded call valid (fun i h => (noBlock i h).elim)
    (fun i pos h => (noSpread i pos h).elim)
  exact ans.active prior t

theorem build (p : Parser) (f span chain)
    (noBlock : ∀ i, f = raw.Form.Block i → False)
    (noSpread : ∀ i pos, f = raw.Form.Spread i pos → False) :
    Launch p.tree p.stack (expression.Parser.yield_node p f span chain) :=
  fun _ call ok => plain call ok noBlock noSpread

theorem combine (p : Parser) (f left depth span)
    (noBlock : ∀ i, f = raw.Form.Block i → False)
    (noSpread : ∀ i pos, f = raw.Form.Spread i pos → False) :
    Launch p.tree p.stack (expression.Parser.chained p f left depth span) := by
  rintro q call ⟨_,prior,ok,t⟩
  have ans := chained call ok (fun i h => (noBlock i h).elim)
    (fun i pos h => (noSpread i pos h).elim)
  exact ans.active prior t

theorem placeholder (p : Parser) (span) :
    Launch p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  exact build _ _ _ _ (fun _ h => nomatch h) fun _ _ h => nomatch h

theorem after_token (p : Parser) (token) :
    Launch p.tree p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

scoped macro "produce_step" : tactic => `(tactic|
  first
  | apply Expr.impossible
  | apply Expr.placeholder
  | apply Expr.after_token
  | (apply Expr.build <;> intros <;> contradiction)
  | (apply Expr.combine <;> intros <;> contradiction)
  | (apply Expr.schedule <;> rfl)
  | (apply Expr.suspend <;> [rfl; rfl; rfl; rfl; intro])
  | (apply Expr.step <;> [skip; port_arg])
  | (apply Expr.skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end RustM4.ParserRoom.Blocks.Expr
