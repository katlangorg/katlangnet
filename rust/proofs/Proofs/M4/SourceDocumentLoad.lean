import Proofs.M4.SourceDocumentWalk
import Proofs.M4.SourceChildFootprint

/-! Connect the storage change of a successful append to the plan
for a supplied table. The aggregate text bound still requires a
combined price for the slots of one parsed document. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

theorem append_charge : AppendCharge := by
  intro unit t cap profile d g h read index fit call
  obtain ⟨cells,width,links⟩ := source_child_footprint read index fit call
  exact ⟨by simpa only [additions,Nat.add_assoc] using cells,width,links⟩

variable (price : SlotPrice) (access : AppendAccess) (paths : DocumentPaths)
    (owners : DocumentOwners)

include price access paths owners

theorem supplied_from_documents : Supplied :=
  supplied_of_plan allocation_rate region_rate Imported.narrow (separate_root paths)
    (document_walk price append_charge access paths owners)

theorem acquire_from_documents {t cap profile ops table d} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (policy : budget.Policy) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ Guarded l.program :=
  acquire_of_plan allocation_rate region_rate Imported.narrow (separate_root paths)
    (document_walk price append_charge access paths owners) fit legal read clean policy

end RustM4.SourceAdmission.SourceBranches
