import Proofs.M4.SourceHolderAppend
import Proofs.M4.SourceHolderChild

/-! Initial discovery runs after native installation. New native
members are separate from earlier declarations. For an earlier
member, recover the original row and path, find its source owner
and transport that owner forward for the scan. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

def NativeExcluded :=
  ∀ (g h : graph.Graph) (ops : Slice prelude.Operation) (p : prelude.Prelude),
    prelude.install g ops = .ok (p,h) →
      ∀ (m : graph.Member) (n : graph.Node), g.members.val.length ≤ m.val →
        SourceImage.Holds h n m → False

theorem root_linked (one : SeparatedRoot) (owners : LinkedOwners)
    (native : NativeExcluded) (collect : CollectHolders) : RootScanSites := by
  intro t cap profile ops table fit d read clean g h p v stage root hit names embed
    region key xs scan x mem url fixed m fresh held
  rcases Nat.lt_or_ge m.val h.members.val.length with old | new
  · obtain ⟨index,budget⟩ := root_budget read stage.first
    obtain ⟨edges,safe,inside,stay⟩ := root_tables fit read stage hit embed
    have single := one _ _ _ _ read clean root hit _ _ stage.first stage.appended
    have count := Discovery.sufficient edges inside single
    have visit := (source_site_reachable region.edges region.readable scan x mem).1
    have prior := seen_before_install count safe stay visit
    obtain ⟨original,upper⟩ := (source_earlier_holder edges stay).1 _ _ old held
    obtain ⟨f,item,args,a,b,c,e,_,_,_,call,callee,_⟩ := source_static_call scan x mem url fixed
    have addr := source_written_call (v := {v with names}) (n := x.node) index budget
      stage.appended stay.1 (region.fresh _ visit) upper call callee
    have seen := owners _ _ _ _ read clean _ _ _ index budget stage.appended
      stage.linked root
      (stage.root.trans (congrArg Result.ok hit)) x.node m fresh addr prior original
    exact collect _ _ _ _ region.edges region.readable region.single scan x mem url fixed
      m held (seen.later stay safe)
  exact (native _ _ _ _ stage.install m x.node new held).elim

theorem root_holders (one : SeparatedRoot) (owners : DocumentOwners)
    (native : NativeExcluded) (collect : CollectHolders) : RootScanSites :=
  root_linked one owners.linked native collect

theorem walk_from_owners (one : SeparatedRoot) (owners : DocumentOwners)
    (native : NativeExcluded) (collect : CollectHolders) (children : ChildScans 380) :
    WalkPlan 380 :=
  walk_from_scans one (root_holders one owners native collect)
    (child_holders owners collect) children

end RustM4.SourceAdmission.SourceBranches
