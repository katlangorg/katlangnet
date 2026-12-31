import Proofs.M4.SourcePostWalk

/-! The two declaration logs concern precisely the same active parts.
First encounter selects the conflict. Postorder constructs the labels
that comparison reads. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph

theorem scan_tables {g : graph.Graph}
    {i : graph.Node} {d : Diagram} {r : Network}
    {s : admission.order.Order} (parents : g.levels.val = []) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300)
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (encounters : ∃ xs, Tour (stopped g r) [] [.Expr i] xs ∧
      Admit.Walk.ResultOf g (xs.filter (Completion.available g)) s)
    (call : admission.order.declarations g (.Expr i) = .ok s) :
    Admit.Walk.Sequence g (selected g r) (.Expr i) s ∧
      (∃ ps, Tracked r s.shared ps) ∧
      (∀ q, Admit.Walk.Marked s.shared q ↔ Multiple (stopped g r) (.Expr i) q) := by
  obtain ⟨ys,path,log⟩ := encounters
  have cap : r.nodes.length + 2 ≤ Usize.max := by rw [nodes]; exact layout.capacity
  have bounded : ∀ p ∈ r.nodes, (r.children p).length ≤ Usize.max :=
    fun p h => (edges p h).2.length_eq.le.trans (layout.bounded p (nodes ▸ h))
  have closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes := by
    intro p mem e hit
    rw [nodes]
    exact layout.closed p (nodes ▸ mem) e ((edges p mem).2.mem_iff.mp hit)
  obtain ⟨o,make,tally,emptyLog,blank⟩ := Admit.Walk.initial g r
  obtain ⟨marks,new,track⟩ := first_marks r
  obtain ⟨u,init,empty⟩ := Stack.fresh Task
  obtain ⟨w,add,stack⟩ := Stack.push empty (.Enter (.Expr i)) (by simp; omega)
  simp only [admission.order.declarations,admission.order.traverse,make,new,init,add,bind_ok] at call
  obtain ⟨z,run,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨xs,tour,one,ordered,same,count⟩ := Post.walk_tables parents bounds cap edges bounded closed
    track stack (.enter (by rwa [nodes]) .nil le_rfl) ⟨depth,trivial⟩ (.empty _ _ _)
    (s := o) (List.length_eq_zero_iff.mp emptyLog) run
  cases path.unique tour
  have actual : Tour (selected g r) [] [.Expr i] (ys.filter (available g)) := retain_tour path
  obtain ⟨marks,crossings⟩ := count tally.shared
  refine ⟨⟨⟨_,actual,one.filter _,log⟩,ordered,?_⟩,marks,crossings.exact path blank⟩
  intro parts traversal
  rw [traversal.unique actual]
  exact same

theorem source_tables {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    {s : admission.order.Order} (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (call : admission.order.declarations g (.Expr i) = .ok s) :
    Admit.Walk.Sequence g (selected g r) (.Expr i) s ∧
      (∃ ps, Tracked r s.shared ps) ∧
      (∀ q, Admit.Walk.Marked s.shared q ↔ Multiple (stopped g r) (.Expr i) q) := by
  exact scan_tables facts.parents bounds layout start depth nodes edges
    (source_declaration_order g id v i acc facts bounds d r layout start depth active
      nodes edges s call) call

theorem source_sequence {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    {s : admission.order.Order} (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (call : admission.order.declarations g (.Expr i) = .ok s) :
    Admit.Walk.Sequence g (selected g r) (.Expr i) s := by
  exact (source_tables facts bounds layout start depth active nodes edges call).1

end RustM4.SourceAdmission
