import Proofs.M4.SourceScheduleCatalog
import Proofs.M4.SourceScanBound

/-! The selected order supplies the repeated site, while comparison
still reads the original unfiltered children. No part behind a pending
edge needs to appear in the comparison catalog for that edge. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Structural ParentGraph SourceAdmission Completion
  Host.Storage Clauses

theorem on_order {g : graph.Graph} {i : graph.Node} {s : admission.order.Order}
    {d : Diagram} {r : Network} (empty : g.levels.val = [])
    (layout : Layout g .Evaluation d) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (bounds : Written.Keys.Room g empty_access) (room : 2 * cells g ≤ Usize.max)
    (ps : Slice graph.Parent) (plain : ps.val = [])
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (order : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (validate : ValidationRun g i empty_access s) :
    ∃ v, admission.identified g empty_access (.Expression i) ps = .ok v := by
  obtain ⟨xs,tour,_,result⟩ := order.visit
  apply priority empty ps plain scan _ _ validate
  · intro m found
    exact Admit.Walk.repeated (result.duplicate.symm.trans found)
  have size := scan_bound active order
  apply comparisons scan order.post _ bounds (by omega)
  intro p mem
  have inside : p ∈ r.nodes :=
    (List.mem_filter.mp (Labels.included active tour ((order.same _ tour).mem_iff.mpr mem))).1
  obtain ⟨read,arcs⟩ := edges p inside
  refine ⟨read,?_⟩
  intro e hit j body
  have child := layout.closed p (nodes ▸ inside) e (arcs.mem_iff.mp hit)
  rw [body] at child
  have kids : Children g false (.Body j) (d.edges (.Body j)) := layout.arcs _ child
  generalize d.edges (.Body j) = row at kids
  cases kids with
  | body get => exact ⟨_,get⟩

end RustM4.Configured.Schedule
