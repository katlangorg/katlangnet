import Proofs.M4.ExtentPath

/-! An expression producer can emit a fresh node, schedule a
narrower producer or stop the reader. A completed node pays for
the consumer waiting for its result. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Expr

open Targets.Pass (View)
open Blocks (consumes produces)

variable {α : Type}

abbrev Wait (a : raw.Tree) (s : parser.Stack) := Tail a s true 0
abbrev Carry (a : raw.Tree) (s : parser.Stack) := Tail a s true 1
abbrev Launch (a : raw.Tree) (s : parser.Stack) :=
  Returns (fun q => Wait a s → Active q)
abbrev Continue (p : Parser) :=
  Returns (fun q => Carry p.tree p.stack → Active q)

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
    (empty : pending (.Expr e) = 0) (valid : Slot p.tree (.Expr e)) :
    Launch p.tree p.stack (Parser.expression p e) :=
  fun _ get ok => Tail.active (queue ok get before after valid (by rw [empty];exact le_rfl))

theorem suspend {e} {k : Parser → Result Parser}
    (before : consumes (.Expr e) = true) (after : produces (.Expr e) = true)
    (empty : pending (.Expr e) = 0) (valid : Slot p.tree (.Expr e))
    (tail : ∀ y, Launch y.tree y.stack (k y)) :
    Launch p.tree p.stack (Aeneas.Std.bind (Parser.expression p e) k) := by
  intro q get ok
  obtain ⟨u,put,get⟩ := returned get
  exact tail u q get (queue ok put before after valid (by rw [empty]))

theorem yielded {f span chain}
    (run : expression.Parser.yield_node p f span chain = .ok q)
    (valid : Indexed p.tree f) (ok : Wait p.tree p.stack) : Active q := by
  rw [expression.Parser.yield_node] at run
  obtain ⟨⟨_,_⟩,call,run⟩ := returned run
  cases Result.ok_injective run
  exact Tail.active (ok.pay (emit call valid))

theorem build (p : Parser) (f span chain) (valid : Indexed p.tree f) :
    Launch p.tree p.stack (expression.Parser.yield_node p f span chain) :=
  fun _ call => yielded call valid

theorem combine (p : Parser) (f left depth span) (valid : Indexed p.tree f) :
    Launch p.tree p.stack (expression.Parser.chained p f left depth span) := by
  intro q run ok
  rw [expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,stop,run⟩ := returned run
    rw [reader.Reader.reject_chain] at stop
    obtain ⟨_,_,stop⟩ := returned stop
    cases Result.ok_injective stop
    cases Result.ok_injective run
    exact Tail.stopped ok rfl
  obtain ⟨_,_,run⟩ := returned run
  exact yielded run valid ok

theorem placeholder (p : Parser) (span) :
    Launch p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  exact build _ _ _ _ trivial

theorem after_token (p : Parser) (token) :
    Launch p.tree p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

scoped macro "extent_produce" : tactic => `(tactic|
  first
  | apply Expr.impossible
  | apply Expr.placeholder
  | apply Expr.after_token
  | (apply Expr.build; exact trivial)
  | (apply Expr.combine; exact trivial)
  | (apply Expr.schedule <;> first | rfl | exact trivial)
  | (apply Expr.suspend <;> [rfl; rfl; rfl; exact trivial; intro])
  | (apply Expr.step <;> [skip; port_arg])
  | (apply Expr.skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end Expr

end RustM4.ParserRoom.Extent
