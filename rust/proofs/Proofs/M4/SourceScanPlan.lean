import Proofs.M4.SourceNewPaths
import Proofs.M4.SourceDeclaringScope

/-! Reduce both discovery scans to a single-visit fact for a
document in its own arena interval. New child addresses and wiring
follow from the preceding loader steps, before tagging the root.
The reachability of source declarations is a separate premise. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def OneDocument :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ unit, ∀ g h : graph.Graph, Words.Indexed g.names → Lowering.Counted g →
      Lowering.Budget unit g t d → Ownership.containsRows g 0#usize [] →
      lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
      ∀ root, lower.root (Lowering.baseOf unit g) d = .ok (some root) →
        (∀ j, Needed h root j → Since g j) → Single h root

theorem OneDocument.root (one : OneDocument) : SeparatedRoot := by
  intro t cap profile d read clean root hit g h empty call
  obtain ⟨index,budget⟩ := root_budget read empty
  obtain ⟨_,first,_,count,_⟩ := Lowering.start
  cases Result.ok_injective (first.symm.trans empty)
  have length := (ParserRoom.offsets empty).bodies
  have zero := List.length_eq_zero_iff.mp length
  have atRoot := (Lowering.root_address (g := g) zero d).trans (congrArg Result.ok hit)
  have row := (Reserved.empty empty).rows
  exact one _ _ _ _ read clean _ _ _ index count budget row call root atRoot
    (fresh_paths read index budget row call (by rw [length]; exact Nat.zero_le _))

theorem OneDocument.children (one : OneDocument) : ChildScans 380 := by
  intro o l g n units c x todo journey before live w pop tail eager t word item sel empty
    depth count room nest text response v log s sources saved clean low arena root a left put
  have limit := (before.work w).loaded.state.reserve.graph
  have start : SlotRoom g (futureSlots {l with work := w}) := journey.slots slot_price append_charge
  rw [← sent_cost (l := {l with work := w}) count log 380] at limit
  rw [← sent_slots (l := {l with work := w}) count log] at start
  have slots := (start.append slot_price append_charge limit saved clean put).space
  obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate limit
  have read := saved.parsed
  have same : s.text = text := congrArg modules.source.Source.text saved.entry
  rw [←same] at read
  have fit := Imported.budget (u := Imported.next l) read
    (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
  have prior := journey.registered
  have after := prior.append put read ready.indexed fit
  have access := prior.addresses journey.access after read ready.indexed fit
    put.appended.1 put.linked slots
  have paths := fresh_paths read ready.indexed fit prior.empty put.appended.1 put.fresh
  have single := one _ _ _ _ read clean _ _ _ ready.indexed ready.counted fit prior.empty
    put.appended.1 root put.appended.2.2.2 paths
  exact ⟨access.edges,access.safe,single,paths⟩

theorem walk_at_scopes (one : OneDocument) (scopes : ScopePaths) : WalkPlan 380 :=
  walk_from_documents one.root (document_owners scopes) native_excluded one.children

theorem supplied_at_scopes (one : OneDocument) (scopes : ScopePaths) : Supplied :=
  supplied_of_plan allocation_rate region_rate Imported.narrow one.root (walk_at_scopes one scopes)

theorem acquire_at_scopes (one : OneDocument) (scopes : ScopePaths)
    {t cap profile ops table d} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (policy : budget.Policy) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ Guarded l.program :=
  acquire_of_plan allocation_rate region_rate Imported.narrow one.root
    (walk_at_scopes one scopes) fit legal read clean policy

end RustM4.SourceAdmission.SourceBranches
