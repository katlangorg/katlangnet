import Proofs.M4.SourcePhysicalSites
import Proofs.M4.SourceNarrowRates
import Proofs.M4.SourceLoadPlan

/-! The acquisition plan at the production allocation rate. The
root scan, written addresses, waiting source records and reads are
derived. The converse holder test and fresh child regions are
separate obligations on reachable visits. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

variable (one : SeparatedRoot) (holders : HolderChecks 380) (children : ChildScans 380)

include one holders children

theorem walk_at_sites : WalkPlan 380 :=
  plan_from_heads allocation_rate region_rate one root_regions
    (heads_of_sites allocation_rate one (physical_sites 380) holders children)

theorem supplied_at_sites : Supplied :=
  supplied_of_plan allocation_rate region_rate Imported.narrow one
    (walk_at_sites one holders children)

theorem acquire_at_sites {t cap profile ops table d} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (policy : budget.Policy) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ Guarded l.program :=
  acquire_of_plan allocation_rate region_rate Imported.narrow one
    (walk_at_sites one holders children) fit legal read clean policy

end RustM4.SourceAdmission.SourceBranches
