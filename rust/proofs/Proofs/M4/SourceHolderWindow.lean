import Proofs.M4.SourceEarlierHolder
import Proofs.M4.SourceHolderEvents

/-! Appending a source divides the waiting stack into two disjoint
sets of physical nodes. Reflect old member reads through the append.
New members need their own output bound from lowering. The module
tag does not change either set of holder tests. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def NewOutputs (g h : graph.Graph) :=
  ∀ (m : graph.Member) (n : graph.Node), g.members.val.length ≤ m.val →
    SourceImage.Holds h n m → g.nodes.val.length ≤ n.val

def NewSites (g h : graph.Graph) (xs : Sites) :=
  ∀ site ∈ xs.val, ∀ key, site.form = .Static key → ∀ m : graph.Member,
    g.members.val.length ≤ m.val → SourceImage.Holds h site.node m → site.holder = some m

variable {g arena h : graph.Graph} {root : graph.Instance} {unit : graph.Unit}
  {todo : List Step} {r : Request} {xs : Sites}

private theorem previous (prior : DirectSites g (.Visit r.context r.literal :: todo))
    (nodes : PendingNodes g (.Visit r.context r.literal :: todo))
    (edges : Ownership.Edges g) (stay : Preserved g arena)
    (mark : Marked arena h root (some unit)) (fresh : NewOutputs g arena) (errors : Usize) :
    DirectSites h (.Complete r unit errors :: todo) := by
  have earlier := (source_earlier_holder edges stay).1
  have back : DirectSites h (.Visit r.context r.literal :: todo) := by
    intro task mem key form m held
    have old := holder_before_mark mark held
    rcases Nat.lt_or_ge m.val g.members.val.length with low | high
    · exact prior task mem key form m (earlier _ _ low old).1
    exact False.elim ((Nat.not_lt_of_ge (fresh m _ high old)) (nodes.inside task mem))
  intro task mem key form
  rcases List.mem_cons.mp mem with rfl | old
  · exact back (.Visit r.context r.literal) (List.mem_cons_self ..) key form
  exact back.tail task old key form

theorem DirectSites.child {key}
    (prior : DirectSites g (.Visit r.context r.literal :: todo))
    (nodes : PendingNodes g (.Visit r.context r.literal :: todo))
    (edges : Ownership.Edges g) (stay : Preserved g arena)
    (mark : Marked arena h root (some unit)) (fresh : NewOutputs g arena)
    (region : Region g h root)
    (scan : modules.discover.sites h key (Imported.start root) = .ok xs)
    (sites : NewSites g h xs) (held errors : Usize) :
    DirectSites h (Loading.visits (Imported.child unit r held) xs.val ++
      .Complete r unit errors :: todo) := by
  intro task mem url fixed m holder
  rcases List.mem_append.mp mem with new | old
  · obtain ⟨site,hit,rfl⟩ := List.mem_map.mp new
    rcases Nat.lt_or_ge m.val g.members.val.length with low | high
    · have before := (source_earlier_holder edges stay).1 _ _ low (holder_before_mark mark holder)
      have reached := source_site_reachable region.edges region.readable scan site hit
      have inside : g.nodes.val.length ≤ site.node.val := region.fresh _ reached.1
      exact False.elim (Nat.not_lt_of_ge inside before.2)
    exact sites site hit url fixed m high holder
  exact previous prior nodes edges stay mark fresh errors task old url fixed m holder

end RustM4.SourceAdmission.SourceBranches
