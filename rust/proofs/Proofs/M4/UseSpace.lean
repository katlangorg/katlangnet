import Proofs.M4.BlockBudget

/-! Child addresses that must remain ordinary. A pending group can
return its only row as a block. Until that choice is made its rows
are reserved. A result held for a consuming action may also be
adopted, so exclude its direct block from the ordinary addresses. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

structure Space where
  tree : raw.Tree
  actions : List Action
  held : List Nat

def Space.ordinary (z : Space) (i : Nat) :=
  Free z.tree z.actions i ∧ i ∉ z.held

def Space.node (z : Space) (n : raw.Node) :=
  n.val < z.tree.nodes.val.length ∧ ∀ i ∈ direct z.tree n, z.ordinary i

def Space.bundle (z : Space) (id : raw.Bundle) :=
  id.val ∉ slots z.tree z.actions ∧ ∃ v, z.tree.bundles.val[id.val]? = some v ∧
    ∀ n ∈ v.val, z.node n

def Space.body (z : Space) (i : Nat) :=
  ∃ s, z.tree.bodies.val[i]? = some s ∧ z.bundle s.output

def Space.args (z : Space) : Option raw.Bundle → Prop
  | none => True
  | some id => z.bundle id

def Space.children (z : Space) : raw.Form → Prop
  | .Capture b | .List b => z.bundle b
  | .Call n b | .Select n b => z.node n ∧ z.bundle b
  | .Dot n _ b fb => z.node n ∧ z.args b ∧ z.node fb
  | .Grace n _ | .Spread n _ | .Unary _ n | .Comparison n _ => z.node n
  | .Binary _ i j => z.node i ∧ z.node j
  | .Block i => z.body i.val
  | .Resolve _ | .Number _ | .Text _ _ | .Boolean _
  | .Empty | .Load | .Placeholder => True

def Space.supply (z : Space) : expression.Supply → Prop
  | .Call n => z.node n
  | .Member n _ fb _ | .SpreadReceiver n fb _ => z.node n ∧ z.node fb

def Space.frame (z : Space) : Action → Prop
  | .Expr (.Binary n _) | .Expr (.Compare n ..) | .Expr (.Retired n _) => z.node n
  | .Expr (.Brackets lhs b _) => (∀ n, lhs = some n → z.node n) ∧ z.bundle b
  | .Expr (.Body .Block i _) => z.body i.val
  | .Expr (.Body (.Arguments s) i _) | .Expr (.Body (.Trailing s) i _) =>
      z.supply s ∧ z.body i.val
  | .Body (.More list) | .Body (.Target list) => z.bundle list.items
  | _ => True

structure Intact (z : Space) : Prop where
  children : ∀ e ∈ z.tree.nodes.val, z.children e.form
  links : ∀ v ∈ z.tree.links.val, ∀ l ∈ v.val, z.node l.operand
  opens : ∀ s ∈ z.tree.bodies.val, z.bundle s.opens
  root : z.body 0
  members : ∀ i ∈ claimed z.tree, z.body i
  frames : ∀ x ∈ z.actions, z.frame x

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

theorem Intact.read (ok : Intact z) {e} (get : raw.Tree.expr z.tree n = .ok e) :
    z.children e.form :=
  ok.children _ (List.mem_of_getElem? (read_node get))

theorem Space.output (ok : z.body i) {s} (get : z.tree.bodies.val[i]? = some s) :
    z.bundle s.output := by
  obtain ⟨_,hit,valid⟩ := ok
  cases Option.some.inj (hit.symm.trans get)
  exact valid

theorem Space.items (ok : z.bundle out) {list} (get : z.tree.bundles.val[out.val]? = some list)
    (mem : n ∈ list.val) : z.node n := by
  obtain ⟨_,_,hit,valid⟩ := ok
  cases Option.some.inj (hit.symm.trans get)
  exact valid _ mem

theorem Space.bound (ok : z.bundle out) : Bound z.tree out.val := by
  obtain ⟨_,_,hit,valid⟩ := ok
  exact ⟨_,hit,fun n h => (valid n h).1⟩

end RustM4.ParserRoom.Uses
