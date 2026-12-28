import Relations.M4.Declarations

/-! Written order at one lexical owner. A deconstruction contributes
its right side in place, before the next ordinary output. The holder
retains its own container, even though its bindings use this owner. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def assignment (holder : graph.Instance) (x : graph.Node) : scope.Row :=
  ⟨x,holder,.Assignment⟩

inductive Consecutive (owner : graph.Instance) :
    Nat → List graph.Node → List scope.Row → Prop where
  | endAt {i} : Consecutive owner i [] []
  | next {i : Usize} {x xs rows} :
      Consecutive owner (i.val+1) xs rows →
      Consecutive owner i.val (x::xs) (⟨x,owner,.Output i⟩::rows)

def containsRows (g : graph.Graph) (id : graph.Rows) (nodes : List graph.Node) : Prop :=
  ∃ v, g.rows.val[id.val]? = some v ∧ v.val = nodes

def beforeAssignment (a : graph.Algorithm) : Option Usize :=
  match a.assignment with
  | some (.Holder n) => some n
  | _ => none

inductive Woven (g : graph.Graph) (owner : graph.Instance) (nodes : List graph.Node) :
    List graph.Member → Nat → Nat → List scope.Row → Prop where
  | nil {i} : Woven g owner nodes [] i i []
  | skip {m : graph.Member} {p a ms i j rows} :
      g.members.val[m.val]? = some p → g.bodies.val[p.body.val]? = some a →
      beforeAssignment a = none → Woven g owner nodes ms i j rows →
      Woven g owner nodes (m::ms) i j rows
  | holder {m : graph.Member} {p a ms i j rows n part rhs} :
      g.members.val[m.val]? = some p → g.bodies.val[p.body.val]? = some a →
      beforeAssignment a = some n → containsRows g a.output rhs →
      Consecutive owner i ((nodes.drop i).take (n.val-i)) part →
      Woven g owner nodes ms (max i (min n.val nodes.length)) j rows →
      Woven g owner nodes (m::ms) i j (part ++ rhs.map (assignment p.body) ++ rows)

def Written (g : graph.Graph) (id : graph.Instance) (rows : List scope.Row) : Prop :=
  ∃ a nodes i left right, g.bodies.val[id.val]? = some a ∧ containsRows g a.output nodes ∧
    Woven g id nodes a.properties.val 0 i left ∧
    Consecutive id i (nodes.drop i) right ∧ rows = left ++ right

def HolderCost (g : graph.Graph) (m : graph.Member) (k : Nat) : Prop :=
  ∃ p a, g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a ∧
    match beforeAssignment a with
    | none => k = 0
    | some _ => ∃ xs, containsRows g a.output xs ∧ xs.length = k

end RustM4.Ownership
