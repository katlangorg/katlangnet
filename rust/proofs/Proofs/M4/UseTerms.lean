import Proofs.M4.UseLaunch

/-! A consuming frame releases its register for ordinary use. An
operand that strips a spread must return one of the nested operands.
Each such address was already checked as a child. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

structure Term (p : Parser) (xs : List Action) (n : raw.Node) : Prop where
  stack : Machine.Pending p.stack xs
  typed : Typed xs true
  safe : Safe ⟨p.tree,xs,[]⟩
  value : Space.node ⟨p.tree,xs,[]⟩ n

theorem take {x} (start : Start p x) (need : consumes x = true) (next : produces x = true)
    (read : Parser.last p = .ok n) :
    ∃ xs, Term p xs n ∧ Space.frame ⟨p.tree,xs,[]⟩ x := by
  obtain ⟨ys,stack,t,ok,value⟩ := start.last need read
  rw [next] at t
  exact ⟨ys,⟨stack,t,ok.pop.safe,released value⟩,ok.pop.frame ok.held⟩

theorem strip (p : Parser) : ∀ start, Returns (fun j => Safe ⟨p.tree,xs,[]⟩ →
    Space.node ⟨p.tree,xs,[]⟩ start → Space.node ⟨p.tree,xs,[]⟩ j)
    (expression.Parser.strip_spreads p start) := by
  unfold expression.Parser.strip_spreads
  apply expression.Parser.strip_spreads_loop.fixpoint_induct p
    (motive := fun loop => ∀ start, Returns (fun j => Safe ⟨p.tree,xs,[]⟩ →
      Space.node ⟨p.tree,xs,[]⟩ start → Space.node ⟨p.tree,xs,[]⟩ j) (loop start))
  · frame_admissible
  intro loop ih start j run ok val
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Spread =>
    have child := ok.toIntact.read get
    rw [h] at child
    exact ih _ _ run ok child
  all_goals cases Result.ok_injective run;exact val

theorem operand {issue i} (run : expression.Parser.operand p n issue = .ok (i,q))
    (ok : Safe ⟨p.tree,xs,[]⟩) (use : Space.node ⟨p.tree,xs,[]⟩ n) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ q.result = p.result ∧
      Space.node ⟨p.tree,xs,[]⟩ i := by
  rw [expression.Parser.operand] at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Spread =>
    have child := ok.toIntact.read get
    rw [h] at child
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨_,peel,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl,strip {p with input := r} _ _ peel ok child⟩
  all_goals cases Result.ok_injective run;exact ⟨rfl,rfl,rfl,use⟩

theorem last_result (call : Parser.last p = .ok n) : p.result = some n := by
  rw [Parser.last] at call
  cases h : p.result <;> rw [h] at call
  · simp at call
  cases Result.ok_injective call
  rfl

theorem last_of_result (h : p.result = some n) : Parser.last p = .ok n := by
  rw [Parser.last,h]

theorem last_push {e} (call : Parser.expression p e = .ok q)
    (stack : Machine.Pending p.stack xs) (typed : Typed xs true) (ok : Safe ⟨p.tree,xs,[]⟩)
    (before : consumes (.Expr e) = true) (after : produces (.Expr e) = true)
    (idle : future (.Expr e) = []) (rows : reserved p.tree (.Expr e) = [])
    (valid : Space.frame ⟨p.tree,xs,[]⟩ (.Expr e)) : Tail q.tree q.stack true := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨_,Targets.pushed stack push,(ok.push idle rows valid).safe,typed.prepend before after⟩

end RustM4.ParserRoom.Uses.Expr
