import Proofs.M4.SourceAppendFallback
import Proofs.M4.SourceFallbackCosts
import Proofs.M4.SourceStoredFallback
import Proofs.M4.SourceScanAddress
import Proofs.M4.SourcePreludePlacement

/-! Lower the root into the empty graph. A prelude installation
changes no expression, so the addresses of both a stored Grace
and its underlying read are still valid on departure. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel SourceAdmission SourceAdmission.SourceBranches SourceImage

theorem Fallbacks.lowered {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
    {g h : graph.Graph} (written : Fallbacks d.tree)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (old : ReadFallbacks g)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ReadFallbacks h :=
  source_append_fallback index fit old written call

theorem Fallbacks.initial {t cap profile d g h ops p v}
    (read : parser.parse t cap profile = .ok d) (written : Fallbacks d.tree)
    (stage : Initial t d ops g h p v) : ReadFallbacks v := by
  obtain ⟨index,budget⟩ := root_budget read stage.first
  have empty : g.nodes.val = [] := by
    have start := stage.first
    rw [graph.Graph.empty] at start
    iterate 3 obtain ⟨_,_,start⟩ := returned start
    cases Result.ok_injective start
    rfl
  have old : ReadFallbacks g := by
    intro e mem
    simp [empty] at mem
  unfold ReadFallbacks
  rw [(source_prelude_placement stage.install).1]
  exact written.lowered index budget old stage.appended

end RustM4.Clauses
