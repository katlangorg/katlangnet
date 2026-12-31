import Proofs.M4.SourceSchedulePriority
import Proofs.M4.SourceJoinPasses
import Proofs.M4.SourceCopyPass
import Proofs.M4.AssignedPrefix

/-! The two comparison loops share the actual declaration catalog.
The preorder reads only labels installed by the postorder. Its first
index starts empty, so the complete preorder fits even at capacity. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel ParentGraph SourceAdmission Clauses

theorem comparisons {g : graph.Graph} {root : preflight.Part} {s : admission.order.Order}
    {r : Network} (scan : admission.order.declarations g root = .ok s)
    (post : Admit.Walk.Finishes (selected g r) s.after.val)
    (valid : ∀ p ∈ s.after.val, CopyKeys.Inputs g r p)
    (bounds : Written.Keys.Room g empty_access) (room : 2 * s.after.val.length ≤ Usize.max) :
    Comparisons g empty_access s := by
  intro flag
  obtain ⟨start,new,ok,limit⟩ := Written.Keys.freshTracker g empty_access
  obtain ⟨_,make,aligned,first,empty,blank⟩ := Written.initialTracker
  cases Result.ok_injective (make.symm.trans new)
  obtain ⟨filled,build⟩ :=
    CopyKeys.pass post valid ok.catalog bounds (Written.Keys.smaller limit room)
  obtain ⟨table,_,entries⟩ := (listed_scan scan).labels blank build
  obtain ⟨os,packed⟩ := stored_sequence entries
  obtain ⟨_,run,_,_,_,next⟩ := source_join_tracker (order := s) (seen := []) build table packed
    (by simp) aligned first (by simp [empty])
  exact ⟨_,by simp [admission.declarations.conflict,flag,new,run],next⟩

end RustM4.Configured.Schedule
