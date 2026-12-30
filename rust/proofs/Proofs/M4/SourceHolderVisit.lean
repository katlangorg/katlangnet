import Proofs.M4.SourceHolderOwner

/-! Recover the earlier path to a site across installation of the
prelude. The original scan has a record for each reached address.
The address determines the same children in the extended graph. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

variable {g h : graph.Graph} {root : graph.Instance} {j : Job}

private def listedAt (g : graph.Graph) : Job → Option Record
  | .body i => atBody g i
  | .row i => atNode g i
  | .rest .. => none

private theorem listedAt_eq {x} (record : Written g x) :
    listedAt g x.head = some x := by
  cases record with
  | body read => simp [listedAt,atBody,read]
  | @row n e es read order =>
    have key : (expression n es e.term).head = .row n := by cases e.term <;> rfl
    rw [key]
    simp [listedAt,atNode,read,order]

theorem seen_before_install {limit} (complete : Covered g root limit)
    (safe : Configured.Absent.Readable g) (stay : Preserved g h) (path : Needed h root j) :
    Needed g root j := by
  obtain ⟨rs,rest,writes,counts,_⟩ := complete
  unfold Balance at counts
  have lookup {k} (mem : k ∈ rs.map Record.head) :
      ∃ x ∈ rs, listedAt h k = some x := by
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨x,hit,listedAt_eq ((writes _ hit).kept stay safe)⟩
  suffices j ∈ rs.map Record.head ∧ Needed g root j from this.2
  induction path with
  | start => exact ⟨counts.symm.subset (List.mem_append_left _ List.mem_cons_self),.start⟩
  | @next item _ stored _ child ih =>
    obtain ⟨x,hit,read⟩ := lookup ih.1
    cases Option.some.inj (read.symm.trans (listedAt_eq stored))
    exact ⟨counts.symm.subset (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨item,hit,child⟩)),.next (writes _ hit) ih.2 child⟩

end RustM4.SourceAdmission.SourceBranches
