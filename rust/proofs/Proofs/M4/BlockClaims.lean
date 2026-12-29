import Proofs.M4.FamilyBudget

/-! Address accounting for the raw parser. A property or clause can
adopt the body of a sole block. Parentheses can also return such a block.
Keep in the count only the rows held by those pending callbacks. A
superseded wrapper in the node arena is not a second use. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

def prop : raw.Declaration → List Nat
  | .Property _ b _ _ => [b.val]
  | _ => []

def props (s : raw.Scope) := s.declarations.val.flatMap prop

def properties (a : raw.Tree) := a.bodies.val.flatMap props

def claimed (a : raw.Tree) := Registry.allArms a ++ properties a

def block : raw.Form → List Nat
  | .Block b => [b.val]
  | _ => []

def direct (a : raw.Tree) (n : raw.Node) :=
  a.nodes.val[n.val]?.toList.flatMap fun e => block e.form

def rows (a : raw.Tree) (k : Nat) :=
  a.bundles.val[k]?.toList.flatMap fun v => v.val.flatMap (direct a)

def future : Action → List Nat
  | .Expr (.Body _ i _) => [i.val]
  | _ => []

def reserved (a : raw.Tree) : Action → List Nat
  | .Expr (.Body .Group i _) => a.bodies.val[i.val]?.toList.map (fun s => s.output.val)
  | .Body (.Property _ _ _ _ v) => [v.val]
  | .Body (.Clause p) => [p.rows.val]
  | _ => []

def waiting (a : raw.Tree) (x : Action) := future x ++ (reserved a x).flatMap (rows a)

def pool (a : raw.Tree) (xs : List Action) := xs.flatMap (waiting a) ++ claimed a

def slots (a : raw.Tree) (xs : List Action) := xs.flatMap (reserved a)

def Free (a : raw.Tree) (xs : List Action) (j : Nat) :=
  j < a.bodies.val.length ∧ j ∉ pool a xs

def Bound (a : raw.Tree) (k : Nat) :=
  ∃ v, a.bundles.val[k]? = some v ∧ ∀ n ∈ v.val, n.val < a.nodes.val.length

structure Sound (a : raw.Tree) (xs : List Action) : Prop where
  unique : (pool a xs).Nodup
  inside : ∀ j ∈ pool a xs, j < a.bodies.val.length
  disjoint : (slots a xs).Nodup
  stored : ∀ k ∈ slots a xs, Bound a k
  opens : ∀ v ∈ a.bodies.val, v.opens.val < a.bundles.val.length ∧ v.opens.val ∉ slots a xs

/-- A retired selection can strip spreads and recover a block that
was the operand. Follow such links in the parser's result register. -/
inductive Available (a : raw.Tree) (xs : List Action) : raw.Node → Prop where
  | node {n : raw.Node} {e : raw.Expr} : a.nodes.val[n.val]? = some e →
    (∀ i, e.form = .Block i → Free a xs i.val) →
    (∀ inner pos, e.form = .Spread inner pos → Available a xs inner) → Available a xs n

def Register (a : raw.Tree) (xs : List Action) (last : Option raw.Node) :=
  ∀ n, last = some n → Available a xs n

/-- A frame either consumes a value from the preceding expression,
produces one for a later step, does both, or needs neither. Exit only
restores the nesting counter. -/
def consumes : Action → Bool
  | .Expr (.More ..) | .Expr (.Operators ..) | .Expr (.Binary ..) | .Expr (.Compare ..)
  | .Expr (.Negate ..) | .Expr .Power | .Expr .Postfix | .Expr (.Retired ..)
  | .Body (.More ..) => true
  | _ => false

def produces : Action → Bool
  | .Expr (.List ..) | .Expr (.More ..) => false
  | .Expr _ => true
  | _ => false

def Typed : List Action → Bool → Prop
  | [],_ => True
  | .Exit :: xs,ready => Typed xs ready
  | x :: xs,ready => (consumes x = true → ready = true) ∧ Typed xs (produces x)

def Running (p : Parser) (xs : List Action) (ready : Bool) :=
  Machine.Pending p.stack xs ∧ Sound p.tree xs ∧
  (p.input.stopped = false → Typed xs ready ∧ (ready = true → Register p.tree xs p.result))

def Active (p : Parser) := ∃ xs ready, Running p xs ready

end RustM4.ParserRoom.Blocks
