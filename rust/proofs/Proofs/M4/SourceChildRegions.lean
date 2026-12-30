import Proofs.M4.SourceSlotSteps
import Proofs.M4.SourceHolderReport

/-! Initial and imported source share the same structural question
on the result of lowering. The latter starts at nonzero offsets.
There is no demand on the fresh graph until a clean, rooted source
is actually added to the earlier arena. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def DocumentPaths :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ unit, ∀ g h : graph.Graph, Words.Indexed g.names → Lowering.Budget unit g t d →
      lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
      ∀ root, lower.root (Lowering.baseOf unit g) d = .ok (some root) →
        Single h root ∧ ∀ j, Needed h root j → Since g j

def AppendAccess :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ unit, ∀ g h : graph.Graph, GraphAccess g → Words.Indexed g.names →
      Lowering.Budget unit g t d → lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
      Host.Storage.Space h [] → GraphAccess h

theorem separate_root (paths : DocumentPaths) : SeparatedRoot := by
  intro t cap profile d read clean root hit g h empty call
  obtain ⟨index,budget⟩ := root_budget read empty
  have zero := List.length_eq_zero_iff.mp (ParserRoom.offsets empty).bodies
  have atRoot := (Lowering.root_address (g := g) zero d).trans (congrArg Result.ok hit)
  exact (paths _ _ _ _ read clean _ _ _ index budget call root atRoot).1

theorem child_regions (price : SlotPrice) (charge : AppendCharge)
    (access : AppendAccess) (paths : DocumentPaths) : ChildScans 380 := by
  intro o l g n units c x todo journey before live w pop tail eager t word item sel empty
    depth count room nest text response v log s sources saved clean low arena root a left put
  have limit := (before.work w).loaded.state.reserve.graph
  have start : SlotRoom g (futureSlots {l with work := w}) := journey.slots price charge
  rw [← sent_cost (l := {l with work := w}) count log 380] at limit
  rw [← sent_slots (l := {l with work := w}) count log] at start
  have slots := (start.append price charge limit saved clean put).space
  obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate limit
  have read := saved.parsed
  have same : s.text = text := congrArg modules.source.Source.text saved.entry
  rw [←same] at read
  have fit := Imported.budget (u := Imported.next l) read
    (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
  have link := access _ _ _ _ read clean _ _ _ journey.access ready.indexed fit
    put.appended.1 slots
  have jobs := paths _ _ _ _ read clean _ _ _ ready.indexed fit put.appended.1
    root put.appended.2.2.2
  exact ⟨link.edges,link.safe,jobs.1,jobs.2⟩

end RustM4.SourceAdmission.SourceBranches
