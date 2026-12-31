import Proofs.M4.SourceCopyPass
import Proofs.M4.SourcePostWalk

/-! A comparison started at a clause body uses that body as its entry,
without the expression wrapper. The stopped walk accounts for the
pending bodies, including the edges used to read their identities. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Structural Completion ParentGraph SourceAdmission

variable {g : graph.Graph} {d : Diagram} {r : Network} {i : graph.Instance}
  {s : admission.order.Order}

private theorem addresses (layout : Layout g .Evaluation d) (p : Part)
    (hit : p ∈ d.nodes) (read : Children g true p (r.children p))
    (arcs : (r.children p).Perm (d.edges p)) : CopyKeys.Inputs g r p := by
  refine ⟨read,?_⟩
  intro e mem j eq
  have inside := layout.closed p hit e (arcs.mem_iff.mp mem)
  rw [eq] at inside
  have stored : Children g false (.Body j) (d.edges (.Body j)) :=
    layout.arcs _ inside
  generalize d.edges (.Body j) = edges at stored
  cases stored with
  | body get => exact ⟨_,get⟩

private theorem traced (layout : Layout g .Evaluation d)
    (start : .Body i ∈ d.nodes) (depth : Below d (.Body i) 300)
    (parents : g.levels.val = []) (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (scan : admission.order.declarations g (.Body i) = .ok s) :
    Admit.Walk.Finishes (SourceAdmission.selected g r) s.after.val ∧
      ∀ p ∈ s.after.val, CopyKeys.Inputs g r p := by
  have cap : r.nodes.length + 2 ≤ Usize.max := nodes.symm ▸ layout.capacity
  have bounded : ∀ p ∈ r.nodes, (r.children p).length ≤ Usize.max :=
    fun p h => (edges p h).2.length_eq.le.trans (layout.bounded p (nodes ▸ h))
  have closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes := by
    intro p mem e hit
    rw [nodes]
    exact layout.closed p (nodes ▸ mem) e ((edges p mem).2.mem_iff.mp hit)
  obtain ⟨o,make,_,emptyLog,_⟩ := Admit.Walk.initial g r
  obtain ⟨marks,new,track⟩ := first_marks r
  obtain ⟨u,init,empty⟩ := Stack.fresh Task
  obtain ⟨w,add,stack⟩ := Stack.push empty (.Enter (.Body i)) (by simp; omega)
  simp only [admission.order.declarations,admission.order.traverse,make,new,init,add,bind_ok] at scan
  obtain ⟨z,run,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  cases Result.ok_injective scan
  obtain ⟨xs,tour,_,order,same,_⟩ := Post.tables_free parents
    (fun _ _ h read => Post.noParent parents (fun p hit => (edges p hit).1) closed h read)
    cap edges bounded closed
    track stack (.enter (by rwa [nodes]) .nil le_rfl) ⟨depth,trivial⟩ (.empty _ _ _)
    (s := o) (List.length_eq_zero_iff.mp emptyLog) run
  refine ⟨order,?_⟩
  intro p mem
  have reached := (tour.exact p).mp (List.mem_filter.mp (same.mem_iff.mpr mem)).1
  clear mem
  have inside : p ∈ r.nodes := by
    induction reached with
    | here => rwa [nodes]
    | @next q _ _ arc ih =>
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp arc
      by_cases live : available g q = true
      · exact closed _ ih _ (by simpa [stopped,live] using he)
      simp [stopped,live] at he
  exact addresses layout p (nodes ▸ inside) (edges p inside).1 (edges p inside).2

theorem comparison_scan (layout : Layout g .Evaluation d)
    (start : .Body i ∈ d.nodes) (depth : Below d (.Body i) 300)
    (parents : g.levels.val = [])
    (scan : admission.order.declarations g (.Body i) = .ok s) :
    ∃ r, Admit.Walk.Finishes (SourceAdmission.selected g r) s.after.val ∧
      ∀ p ∈ s.after.val, CopyKeys.Inputs g r p := by
  classical
  have each (p : Part) : ∃ xs, p ∈ d.nodes → Children g true p xs ∧ xs.Perm (d.edges p) := by
    by_cases inside : p ∈ d.nodes
    · obtain ⟨xs,read⟩ := Host.Storage.parent_last (layout.arcs p inside)
      exact ⟨xs,fun _ => read⟩
    exact ⟨[],fun hit => (inside hit).elim⟩
  choose arcs order using each
  exact ⟨⟨d.nodes,arcs⟩,traced layout start depth parents rfl order scan⟩

end RustM4.Clauses
