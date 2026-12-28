import Generated.KatlangKernel

/-! An exposure position counts every evaluator level. A clause has a
scope for the branch and a scope for its binders. A holder introduced
by assignment remains a physical level regardless of detection scope. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

abbrev Levels := exposure.levels.Levels
abbrev Level := exposure.levels.Level
abbrev Seat := Option graph.Instance
abbrev Path := List Seat

def layer (i : graph.Instance) (branch : Bool) (tail : Path) : Path :=
  if branch then none :: some i :: tail else some i :: tail

inductive Chain (levels : Levels) : Seat → Path → Prop where
  | endAt : Chain levels none []
  | next {i : graph.Instance} {l : Level} {tail : Path} :
      levels.links.val[i.val]? = some l → Chain levels l.parent tail →
      Chain levels (some i) (layer i l.branch tail)

def distance (owner : graph.Instance) : Path → Option Nat
  | [] => none
  | a::xs => if a = some owner then some 0 else (distance owner xs).map (·+1)

def Valid (l : Levels) (atSite : Seat) (xs : Path) : Prop :=
  Chain l atSite xs ∧ xs.length ≤ Usize.max

abbrev Site := graph.Instance → Path

def Tree (l : Levels) (paths : Site) : Prop :=
  ∀ i : graph.Instance, i.val < l.links.val.length → Valid l (some i) (paths i)

def allowed (paths : Site) (l : Levels) (f : exposure.Filter) (n : exposure.Need) : Bool :=
  match f with
  | .Trail => true
  | .At i => (distance n.owner (paths i)).isSome
  | .Outside i => (((l.links.val[i.val]?).bind (·.parent)).bind fun j =>
      distance n.owner (paths j)).isSome

def ValidFilter (l : Levels) : exposure.Filter → Prop
  | .Trail => True
  | .At i | .Outside i => i.val < l.links.val.length

end RustM4.Access
