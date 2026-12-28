import Relations.M4.ExternalHeads
import Relations.M4.HostContexts
import Relations.M4.HostCost

/-! A sufficient allowance computed from the submitted graph. Paths carry
declaration identities. Cutting them at the innermost matching level
allows a large shared part that reads no alias heads to count only once.
The logical occurrence relation has no dependence on a validation result,
a meter, an executable traversal or a list of cache hits. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural ParentGraph

abbrev ContextKey := Part × Path

def parentWork (g : graph.Graph) : Part → Nat
  | .Level _ => g.levels.val.length
  | _ => 0

def armWork (g : graph.Graph) : Part → Nat
  | .Body i => ((body g i).map (fun b => b.arms.val.length)).getD 0
  | _ => 0

/-- Each pair of part and relevant context has one set of children.
The input path length is charged even when the lookup can reuse a key.
A host level can visit at most all registered parents on its way out. -/
def visitWork (g : graph.Graph) (d : Network) (heads height : Nat) (k : ContextKey) : Nat :=
  let p := k.1
  1 + (d.children p).length * (2 + heads * height) + armWork g p + parentWork g p

/-- Count a key and an activation for every new pair. A parent can
also create one activation per level of the supplied chain. -/
def visitStorage (g : graph.Graph) (k : ContextKey) := 6 + 3 * parentWork g k.1

/-- Finite upper bounds on the logical places reachable from an entry.
A witness may include extras. Every real alias step is in the set and
only an actual declaration that starts an alias path extends a chain. -/
structure Covers (g : graph.Graph) (d : Network) (root : Part) (keep : graph.Instance → Bool)
    (names : List graph.Name) (keys : List ContextKey) (places : List Place)
    (height steps : Nat) : Prop where
  levels : ∀ i, keep i = true ↔ Listed g d root i
  heads : ∀ q n, Reached d root q → Regions.FromAlias g n q → n ∈ names
  frames : ∀ f, Seen g keep root f →
    f.path.length ≤ height ∧
    ∃ tail, Regions.Cut g (fun n => Regions.External g d n f.part) f.path tail ∧
      (f.part,tail) ∈ keys
  aliases : ∀ i p label, Seen g keep root ⟨.Body i,p,label⟩ →
    (target g i).isSome = true → (⟨i,outside g i p⟩ : Place) ∈ places
  paths : ∀ x ∈ places, (inside g keep x.id x.path).length ≤ height ∧
    ∀ t, target g x.id = some t →
      (∃ h ns, Spine g t h ns ∧ ns.length ≤ steps) ∧
      ∀ y, Denotes g keep (inside g keep x.id x.path) t (some y) →
        (target g y.id).isSome = true → y ∈ places

/-- The first sum bounds external name collection on the distinct graph.
Then come the initial entry and final inspection, one set of children
per key, and one chase per alias place plus the closing cycle edge.
The size gates include unreachable storage. -/
def FitsContexts (g : graph.Graph) (root : Part) : Prop :=
  nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728 ∧
  ∃ d xs keep names keys places height steps,
    Admit.Walk.Table g d ∧ root ∈ d.nodes ∧ Tour d [] [root] xs ∧
    Covers g d root keep names keys places height steps ∧
    xs.length + (xs.flatMap (destinations d)).length * names.length +
        2 + names.length * height + (keys.map (visitWork g d names.length height)).sum +
        (places.length + 1) * (1 + steps + height) ≤
      min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384) ∧
    xs.length * (names.length / 8 + 1) + (keys.map (visitStorage g)).sum +
        ((places.length + 1) * (6 + 3 * (steps + 1)) : Nat) ≤ 16777216

end RustM4.HostRules
