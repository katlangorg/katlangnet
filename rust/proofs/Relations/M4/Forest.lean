import Relations.M4.Physical

namespace RustM4.Access

open Aeneas.Std katlang_kernel

/-- A nonempty path following physical parents. The endpoints are
indices in the level table, before expanding a clause's binder level. -/
inductive Ancestor (links : List Level) : Nat → Nat → Prop where
  | immediate {i x p} : links[i]? = some x → x.parent = some p → Ancestor links i p.val
  | further {i x p j} : links[i]? = some x → x.parent = some p → Ancestor links p.val j →
      Ancestor links i j

structure Forest (links : List Level) : Prop where
  inside : ∀ (i : Nat) x, links[i]? = some x → ∀ p, x.parent = some p → p.val < links.length
  acyclic : ∀ i, ¬Ancestor links i i

end RustM4.Access
