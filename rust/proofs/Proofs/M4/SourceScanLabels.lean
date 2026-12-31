import Proofs.M4.SourceJoinRecords
import Proofs.M4.SourceJoinLabels

/-! The retained tracker has the labels from the first postorder pass.
The later pass extends those labels. The pending bit edit never changes
a body logged in the earlier declaration order. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys

def ListedScan (g : graph.Graph) (s : admission.order.Order) :=
  ∀ i ∈ s.before.val, Finished g s.after.val (.Body i) ∧
    preflight.Part.Body i ∈ s.after.val ∧ ∃ a, g.bodies.val[i.val]? = some a ∧
      a.pending = false ∧ ∀ k, a.kind ≠ .Native k

variable {g : graph.Graph} {s : admission.order.Order}
  {t u : admission.declarations.Tracker} {ans : Option admission.Conflict}

theorem ListedScan.labels (done : ListedScan g s)
    (ok : Ownership.Aligned t.exact.table)
    (pass : admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref s.after,0⟩ t g empty_access = .ok u) :
    Ownership.Aligned u.exact.table ∧ Includes t.exact u.exact ∧
      ∀ j ∈ s.before.val, ∃ o, Stored g u.exact j o := by
  obtain ⟨aligned,prior,each⟩ := source_join_labels (rest_start _) ok pass
  rw [deref_val] at each
  refine ⟨aligned,prior,?_⟩
  intro j hit
  obtain ⟨final,here,a,read,_,written⟩ := done j hit
  exact LabelsAt.stored each final here read written

theorem ListedScan.initial (done : ListedScan g s)
    (new : admission.declarations.Tracker.new = .ok t)
    (call : admission.declarations.Tracker.add t g empty_access s = .ok (ans,u)) :
    Ownership.Aligned u.exact.table ∧ ∀ j ∈ s.before.val, ∃ o, Stored g u.exact j o := by
  obtain ⟨_,make,valid,blank,empty,ok⟩ := initialTracker
  cases Result.ok_injective (make.symm.trans new)
  have run := call
  simp only [admission.declarations.Tracker.add,core.slice.Slice.iter,bind_ok] at run
  obtain ⟨v,pass,_⟩ := returned run
  obtain ⟨aligned,_,entries⟩ := done.labels ok pass
  obtain ⟨os,packed⟩ := stored_sequence entries
  obtain ⟨_,again,same,_⟩ := source_join_tracker (order := s) (seen := [])
    pass aligned packed (by simp) valid blank (by simp [empty])
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (again.symm.trans call))
  rw [same]
  exact ⟨aligned,entries⟩

end RustM4.Clauses
