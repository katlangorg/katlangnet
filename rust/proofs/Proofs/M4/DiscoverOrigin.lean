import Proofs.M4.DiscoverLinks

/-! No caller-supplied graph or numeric bound. The remaining
structural requirement counts incoming edges from reachable
addresses on the lowered source, including the root. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Configured

variable {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {ops : Slice prelude.Operation} {table : modules.source.Inputs}

def Separated (t : Slice U16) (d : raw.Document) : Prop :=
  ∀ root, d.root = some root → ∀ g h, graph.Graph.empty = .ok g →
    lower.append 0#usize t d g = .ok (Lowering.baseOf 0#usize g,h) →
      Single h root

theorem entry (read : parser.parse t cap profile = .ok d)
    (data : CallerTables.Fits ops (some table)) (policy : budget.Policy)
    (skip : ∀ g h p v, Initial t d ops g h p v → SkipsFetch v p d)
    (separate : Separated t d) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ l.modules.requests.val = [] ∧
      Unloaded.EntryResult l policy := by
  apply local_entry read data policy skip
  intro root atRoot g h p v stage
  obtain ⟨links,inside⟩ := source_links stage read (Unloaded.without_resources data) policy
  exact sufficient links (inside _ atRoot) (separate _ atRoot _ _ stage.first stage.appended)

end RustM4.SourceImage.Discovery
