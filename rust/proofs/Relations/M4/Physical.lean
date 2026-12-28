import Relations.M4.Ancestry

namespace RustM4.Access

open Aeneas.Std katlang_kernel

def lexicalParent (s : scope.Scopes) (b : scope.Level) : Seat :=
  match b.ingress with
  | some (.Block n) =>
    match s.sites.val[n.val]?.join with
    | some site => some site.container
    | none => b.parent
  | _ => b.parent

def placed (s : scope.Scopes) (a : graph.Algorithm) (b : scope.Level) : Level :=
  ⟨if a.module.isSome then b.parent else lexicalParent s b,
    match b.ingress with | some (.Arm _ _) => true | _ => false⟩

def specified (g : graph.Graph) (s : scope.Scopes) : List Level :=
  List.zipWith (placed s) g.bodies.val s.levels.val

def owned (g : graph.Graph) (ls : List Level) (p : graph.Property) : List Level :=
  match (g.bodies.val[p.body.val]?.bind (·.assignment)),ls[p.body.val]? with
  | some (.Holder _), some x => ls.set p.body.val {x with parent := some p.owner}
  | _, _ => ls

def physical (g : graph.Graph) (s : scope.Scopes) : List Level :=
  g.members.val.foldl (owned g) (specified g s)

structure Layout (g : graph.Graph) (s : scope.Scopes) : Prop where
  complete : g.bodies.val.length ≤ s.levels.val.length
  members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length

structure Ranked (links : List Level) (height : graph.Instance → Nat) : Prop where
  space : ∀ i : graph.Instance, i.val < links.length → 2 * (height i + 1) ≤ Usize.max
  down : ∀ (i : graph.Instance) (x : Level), links[i.val]? = some x →
      ∀ p, x.parent = some p → p.val < links.length ∧ height p < height i

end RustM4.Access
