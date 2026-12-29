import Proofs.M4.UseClose
import Proofs.M4.UseFlow
import Proofs.M4.UseDelimiter

/-! Scheduling a producer from an ordinary continuation. A limit
stop cannot occur on a path to a clean document. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

def Valid (q : Parser) := Clean (stamp q.input) → Active q

theorem stopped (h : q.input.stopped = true) : Valid q :=
  fun ok => Bool.noConfusion (h.symm.trans ok.2)

abbrev Launch (a : raw.Tree) (s : parser.Stack) :=
  Returns (fun q => Tail a s true → Valid q)

theorem skip {m : Result α} {k : α → Result Parser}
    (tail : ∀ u, Launch a s (k u)) : Launch a s (Aeneas.Std.bind m k) := by
  intro q get
  obtain ⟨_,_,endRun⟩ := returned get
  exact tail _ q endRun

theorem impossible (a s e) : Launch a s (.fail e) := by
  intro q get
  simp at get

theorem schedule (p : Parser) (e)
    (before : consumes (.Expr e) = false) (after : produces (.Expr e) = true)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = [])
    (valid : ∀ z : Space, z.frame (.Expr e) = True) :
    Launch p.tree p.stack (Parser.expression p e) :=
  fun _ get ok _ => Tail.active (Tail.expr get ok before after empty idle valid)

theorem suspend {e} {k : Parser → Result Parser}
    (before : consumes (.Expr e) = true) (after : produces (.Expr e) = true)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = [])
    (valid : ∀ z : Space, z.frame (.Expr e) = True)
    (tail : ∀ y, Launch y.tree y.stack (k y)) :
    Launch p.tree p.stack (Aeneas.Std.bind (Parser.expression p e) k) := by
  intro q get ok
  obtain ⟨u,put,get⟩ := returned get
  exact tail _ q get (Tail.expr put ok before after empty idle valid)

theorem plain {f span chain}
    (call : expression.Parser.yield_node p f span chain = .ok q)
    (ok : Tail p.tree p.stack true)
    (leaf : ∀ z : Space, z.children f ∧ block f = []) : Valid q := by
  obtain ⟨xs,prior,valid,t⟩ := ok
  obtain ⟨use,held⟩ := leaf ⟨p.tree,xs,[]⟩
  have ans := yielded call valid use (by rw [held])
  exact fun _ => ans.active prior t

theorem placeholder (p : Parser) (span) :
    Launch p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  exact fun _ call ok => plain call ok (fun _ => ⟨trivial,rfl⟩)

theorem after_token (p : Parser) (token) :
    Launch p.tree p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

scoped macro "produce_step" : tactic => `(tactic|
  first
  | apply Expr.impossible
  | apply Expr.placeholder
  | apply Expr.after_token
  | (apply Expr.schedule <;> first | rfl | (intro; rfl))
  | (apply Expr.suspend <;> [rfl; rfl; rfl; rfl; (intro; rfl); intro])
  | (apply Expr.skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end RustM4.ParserRoom.Uses.Expr
