import Proofs.M4.SourceLoadReachable
import Proofs.M4.SourceLoadDistinct
import Proofs.M4.SourceLoadSites
import Proofs.M4.SourceLoadPublication

/-! A visit retains its physical source node until the corresponding
completion is popped. Newly installed imports put their own visits
before that completion. The address ranges, rather than URL equality,
separate those visits from the unfinished work of the caller. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def directive : Step → modules.discover.Load
  | .Visit _ x => x
  | .Complete r _ _ => r.literal

def pendingNode (step : Step) := (directive step).node

structure PendingNodes (g : graph.Graph) (todo : List Step) : Prop where
  once : (todo.map pendingNode).Nodup
  inside : ∀ step ∈ todo, (pendingNode step).val < g.nodes.val.length

structure ScanRows (base g : graph.Graph) (xs : Sites) : Prop where
  once : (xs.val.map modules.discover.Load.node).Nodup
  fresh : ∀ x ∈ xs.val, base.nodes.val.length ≤ x.node.val
  inside : ∀ x ∈ xs.val, x.node.val < g.nodes.val.length
  reads : ∀ x ∈ xs.val, SiteReads g x

variable {base g h : graph.Graph} {xs : Sites} {key : graph.Name}
  {st : modules.discover.Start} {todo : List Step} {step : Step}

theorem ScanRows.of_scan (region : Discovery.Region base g st.body)
    (root : st.body.val < g.bodies.val.length)
    (load : Words.Spells g.names key (.text (RustM2.Encoding.units "load")))
    (scan : modules.discover.sites g key st = .ok xs) : ScanRows base g xs := by
  have reached := source_site_reachable region.edges region.readable scan
  exact ⟨source_site_distinct region.edges region.readable root region.single scan,
    fun x hit => region.fresh _ (reached x hit).1,fun x hit => (reached x hit).2,
    fun _ hit => SiteReads.scan load scan hit⟩

theorem PendingNodes.move (p : PendingNodes g todo)
    (size : g.nodes.val.length ≤ h.nodes.val.length) : PendingNodes h todo :=
  ⟨p.once,fun x mem => (p.inside x mem).trans_le size⟩

theorem PendingNodes.pop (p : PendingNodes g (step :: todo)) :
    PendingNodes g todo ∧ ∀ x ∈ todo, pendingNode step ≠ pendingNode x := by
  obtain ⟨no,tail⟩ := List.nodup_cons.mp p.once
  exact ⟨⟨tail,fun x mem => p.inside x (List.mem_cons_of_mem _ mem)⟩,
    fun x mem eq => no (List.mem_map.mpr ⟨x,mem,eq.symm⟩)⟩

theorem ScanRows.prepend (p : ScanRows base g xs) (c : Context)
    (prior : PendingNodes base todo) (size : base.nodes.val.length ≤ g.nodes.val.length) :
    PendingNodes g (Loading.visits c xs.val ++ todo) := by
  constructor
  · rw [List.map_append,Loading.visits,List.map_map]
    change ((xs.val.map modules.discover.Load.node) ++ todo.map pendingNode).Nodup
    refine List.nodup_append.mpr ⟨p.once,prior.once,?_⟩
    intro n new m old same
    subst m
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp new
    obtain ⟨s,mem,eq⟩ := List.mem_map.mp old
    exact (Nat.not_lt_of_le (p.fresh x hit)) (eq ▸ prior.inside s mem)
  intro x mem
  rcases List.mem_append.mp mem with new | old
  · obtain ⟨y,hit,rfl⟩ := List.mem_map.mp new
    exact p.inside y hit
  exact (prior.inside x old).trans_le size

theorem ScanRows.child {r : Request} {u prior}
    (p : ScanRows base g xs) (c : Context)
    (before : PendingNodes base (.Visit r.context r.literal :: todo))
    (size : base.nodes.val.length ≤ g.nodes.val.length) :
    PendingNodes g (Loading.visits c xs.val ++ .Complete r u prior :: todo) := by
  apply p.prepend c _ size
  refine ⟨before.once,?_⟩
  intro step mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact before.inside (.Visit r.context r.literal) List.mem_cons_self
  exact before.inside step (List.mem_cons_of_mem _ old)

end RustM4.SourceAdmission.SourceBranches
