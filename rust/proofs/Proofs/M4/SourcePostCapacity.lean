import Proofs.M4.SourceJoinEdges
import Proofs.M4.HostAddresses
import Proofs.M4.SourceCopyResult

/-! A completed child scan bounds the addresses read even when the
submitted copy has no global host diagram. A head reads no vector
itself. Its patterns child is what certifies the address. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Structural Host.Storage RustM2

variable {g : graph.Graph} {xs : List Part} {p : Part}

private theorem group {j} (finished : Finished g xs (.Patterns j)) :
    j.val < g.patterns.val.length := by
  obtain ⟨k,last,_⟩ := finished
  change preflight.edges.nested g j k = .ok none at last
  obtain ⟨_,read,_⟩ := returned last
  by_contra outside
  simp [graph.Graph.items,fetch,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at read

theorem Finished.inside (each : ∀ q ∈ xs, Finished g xs q) (done : Finished g xs p) :
    InRange g p := by
  obtain ⟨k,last,prior⟩ := done
  cases p with
  | Body i =>
    change preflight.edges.body g i k true = .ok none at last
    obtain ⟨_,read,_⟩ := returned last
    exact (List.getElem?_eq_some_iff.mp ((Admit.body_iff ..).mp read)).choose
  | Level j =>
    rw [preflight.edges.child] at last
    obtain ⟨_,read,_⟩ := returned last
    change j.val < g.levels.val.length
    by_contra outside
    simp [graph.Graph.level,fetch,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at read
  | Expr i =>
    change preflight.edges.expression g i k = .ok none at last
    obtain ⟨_,read,_⟩ := returned last
    exact (List.getElem?_eq_some_iff.mp ((Admit.expr_iff ..).mp read)).choose
  | Rows i _ =>
    change preflight.edges.row g i k = .ok none at last
    obtain ⟨_,read,_⟩ := returned last
    change i.val < g.rows.val.length
    by_contra outside
    simp [graph.Graph.bundle_items,fetch,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at read
  | Patterns j => exact group (g := g) (xs := xs) (j := j) ⟨k,last,prior⟩
  | Head j =>
    have nz : k ≠ 0#usize := by
      intro eq
      subst k
      simp [preflight.edges.child,preflight.edges.one] at last
    have pos : (0#usize).val < k.val := by
      by_contra h
      exact nz (UScalar.eq_of_val_eq (by simp at h ⊢;exact h))
    obtain ⟨e,get,here⟩ := prior _ pos
    simp [preflight.edges.child,preflight.edges.one] at get
    subst e
    exact group (each (.Patterns j) (here fun _ => nofun))

theorem post_capacity (each : ∀ q ∈ xs, Finished g xs q) (once : xs.Nodup) :
    xs.length ≤ cells g := by
  rw [←size]
  exact once.length_le_of_subset fun q hit => (within g q).mpr ((each q hit).inside each)

theorem shown_cells (g : graph.Graph) (i : graph.Instance) (a : graph.Algorithm) :
    cells (shown g i a) = cells g := by
  simp [cells,shown,RustM3.write_val]

end RustM4.Clauses
