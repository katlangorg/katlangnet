import Proofs.M4.SourceBlockSites
import Proofs.M4.SourceDeclaredUses
import Proofs.M4.SourceReachableJobs
import Proofs.M4.SourceRawTerminal

/-! The table of reachable jobs has the required support. To pass from
support to multiplicity it suffices to account for live uses of rows
and block expressions. Retired nodes are irrelevant. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.Incoming

open Aeneas.Std katlang_kernel ParserRoom SourceImage.Discovery

structure LiveUses (d : raw.Document) (b : raw.Body) : Prop where
  blocksOnce : SingleBlocks d b
  reserved : ∀ rs : List Record, (∀ a ∈ rs, Original d.tree a) →
    (∀ a ∈ rs, Pursued d a.head) →
      List.Disjoint (b.val :: rs.flatMap blocks) (Blocks.claimed d.tree)
  rows : ∀ rs : List Record, (∀ a ∈ rs, Original d.tree a) →
    (∀ a ∈ rs, Pursued d a.head) → (rs.map Record.head).Nodup →
      ((rs.flatMap Record.below).filterMap row).Nodup

theorem balanced {t cap profile d b} (read : parser.parse t cap profile = .ok d)
    (root : d.root = some b) (uses : LiveUses d b) :
    Occurrences d.tree b := by
  obtain ⟨rs,original,once,heads,targets⟩ := source_reachable_jobs read root
  have reached : ∀ a ∈ rs, Pursued d a.head :=
    fun a hit => (heads _).mp (List.mem_map_of_mem hit)
  apply occurrences original once (fun j => (heads j).trans (targets j).symm)
    (source_declared_uses read original once) (uses.blocksOnce.distinct reached original once)
    _ (uses.rows rs original reached once)
  intro k hit mem
  rcases List.mem_append.mp mem with grouped | cell
  · exact uses.reserved rs original reached hit grouped
  exact outside_cells read root original hit cell

end RustM4.SourceAdmission.SourceBranches.Expansion.Incoming
