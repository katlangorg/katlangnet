import Proofs.M4.SourceHolderOwner
import Proofs.M4.SourceNewHolder
import Proofs.M4.SourceWalkSites

/-! No freshly lowered member can redirect a retained visit.
Only the discovery scans themselves still have to account for the
holders of the sites they emit. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

theorem append_outputs : AppendOutputs := by
  intro unit text doc g arena index fit call
  exact source_new_holder index fit call

theorem scan_holders (one : SeparatedRoot) (roots : RootScanSites)
    (children : ChildScanSites) : HolderChecks 380 :=
  holders_from_scans allocation_rate one roots append_outputs children

theorem walk_from_scans (one : SeparatedRoot) (roots : RootScanSites)
    (members : ChildScanSites) (children : ChildScans 380) : WalkPlan 380 :=
  walk_at_sites one (scan_holders one roots members) children

end RustM4.SourceAdmission.SourceBranches
