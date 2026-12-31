import Proofs.M4.SourceArmSubtree
import Proofs.M4.SourceComparisonRoom
import Proofs.M4.SourceKeySpace
import Proofs.M4.SourceJoinCatalog
import Proofs.M4.SourceJoinFinishedOnce
import Proofs.M4.SourceJoinRowUse

/-! The submitted copy already carries the first comparison table.
Bound both of its indices by the first postorder and charge the
second traversal against the same physical address spaces. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Host.Storage HostRules Written SourceAdmission
  SourceAdmission.SourceBranches RustM3.Projection

private theorem length_of_scan
    {g : graph.Graph} {i : graph.Instance} {s : admission.order.Order}
    (empty : g.levels.val = []) (scan : admission.order.declarations g (.Body i) = .ok s) :
    s.after.val.length ≤ min (cells g) (3 * nodeUnits g) := by
  exact row_ceiling empty (source_join_children scan) (source_join_row_use scan)
    (source_join_finished_once scan)

theorem scanned_copy
    {a : Analysis} {host : admission.joining.Submitted} {changes} {i : graph.Instance}
    (admitAt : a.admission = some .Admitted) (submit : admission.joining.submit a changes = .ok host)
    (accepted : host.result = .Admitted) (parents : a.program.levels.val = [])
    (room : Keys.Room a.program empty_access)
    (scope : ∀ x, host.program.bodies.val[i.val]? = some x → x.pending = true →
      Subtree host.program i) : Scanned host i := by
  intro x read waiting
  have prior := initial_copy admitAt submit accepted
  have frame := submit_payload admitAt submit accepted
  have empty : host.program.levels.val = [] :=
    List.length_eq_zero_iff.mp (by rw [frame.levels,parents];rfl)
  have known := (scope x read waiting).reveal read
  obtain ⟨s,later⟩ := known.scan empty
  obtain ⟨d,layout,here,depth,_⟩ := known
  obtain ⟨r,finish,valid⟩ := comparison_scan layout here depth empty later
  obtain ⟨_,_,_,first,_,_,new,scan,add⟩ := prior.right
  obtain ⟨ok,keys,labels⟩ := source_join_catalog new add
  obtain ⟨t,run⟩ := compare_again (first := first) (s := s) prior frame read room
    ok keys labels (length_of_scan empty scan) (length_of_scan empty later)
    finish valid
  exact ⟨s,t,later,run⟩

end RustM4.Clauses
