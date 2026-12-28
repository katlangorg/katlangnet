import Relations.M4.HostRules

/-! The free names that can affect cycle detection under a part. Follow a declaration through
its children only until the first intervening scope that declares the head.
A module and a host parent cut the path even when they have no members.
The relation uses the submitted graph and its child edges. It makes no
reference to the validation order, memo table or region numbers. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel Structural ParentGraph

/-- All property declarations in the arena are considered, including
those supplied by parents. An extra alias may force an extra visit. -/
def MayContinue (g : graph.Graph) (n : graph.Name) : Prop :=
  ∃ prop ∈ g.members.val, prop.name = n ∧ (target g prop.body).isSome

/-- A bare read needs its lexical context for cycle checks only if a
property of that name can lead to another alias. A member path still
depends on its receiver, even when the receiver is ordinary. -/
def Needs (g : graph.Graph) (t : graph.Node) (n : graph.Name) : Prop :=
  ∀ e, g.nodes.val[t.val]? = some e → e.term = .Read n → MayContinue g n

def FromAlias (g : graph.Graph) (n : graph.Name) (p : Part) : Prop :=
  ∃ i t, p = .Body i ∧ target g i = some t ∧ Leads g t n ∧ Needs g t n

def level : Part → Option graph.Instance
  | .Body i => some i
  | _ => none

def Relevant (g : graph.Graph) : Part → Prop
  | .Body i => rooted g i ≠ true
  | .Level _ => False
  | _ => True

def Hidden (g : graph.Graph) (l : Option graph.Instance) (n : graph.Name) : Prop :=
  ∃ i, l = some i ∧ declared g i n ≠ none

inductive External (g : graph.Graph) (d : Network) (n : graph.Name) : Part → Prop where
  | direct {p} : Relevant g p → ¬ Hidden g (level p) n → FromAlias g n p → External g d n p
  | childHead {p e} : Relevant g p → ¬ Hidden g (level p) n →
      e ∈ d.children p → External g d n e.part → External g d n p

/-- Cut off precisely the intervening owners with no matching name.
At the first match the enclosing scopes still matter to an alias that
this owner may supply. -/
inductive Cut (g : graph.Graph) (reads : graph.Name → Prop) : Path → Path → Prop where
  | empty : Cut g reads [] []
  | keep {i path n} : reads n → declared g i n ≠ none →
      Cut g reads (i :: path) (i :: path)
  | drop {i path tail} : (∀ n, reads n → declared g i n = none) →
      Cut g reads path tail → Cut g reads (i :: path) tail

end RustM4.HostRules.Regions
