import Proofs.M4.SourceDiscoveredHolder
import Proofs.M4.SourceHolderRoot

/-! Discharge the scan result for the physical owner reached along
the source path. Pending clauses keep their discovery context. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

theorem collect_holders : CollectHolders := by
  intro g root key xs edges safe single scan x mem url fixed m held seen
  obtain ⟨i,a,path,get,kind,field⟩ := seen
  exact source_discovered_holder edges safe single scan x mem url fixed m held
    i a path get kind field

theorem walk_from_documents (one : SeparatedRoot) (owners : DocumentOwners)
    (native : NativeExcluded) (children : ChildScans 380) : WalkPlan 380 :=
  walk_from_owners one owners native collect_holders children

end RustM4.SourceAdmission.SourceBranches
