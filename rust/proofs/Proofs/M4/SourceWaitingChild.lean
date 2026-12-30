import Proofs.M4.SourceSharing
import Proofs.M4.SourceWaitingStep

/-! A pending source child contributes no fault. On a returned loop
with a clean final meter its validation frame can be removed, retaining
the earlier catalog entries and the exact loop answer. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules

theorem pending_child {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    {s : admission.order.Order} (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (call : admission.order.declarations g (.Expr i) = .ok s)
    {j : graph.Instance} {a : graph.Algorithm} {keep : graph.Instance → Bool}
    {state : Validation} {k label rest R m err}
    (read : g.bodies.val[j.val]? = some a) (wait : a.pending = true)
    (reg : Regions.Storage g (selected g r) (.Expr i) R s.after.val)
    (live : Live g keep R state)
    (stack : Stack state.todo (.Enter ⟨.Body j,k,label,0#usize⟩ :: rest))
    (endAt : admission.validation.check_loop g s state = .ok (m,err))
    (clean : m.failure = none) :
    (∀ p n, Passes g keep ⟨.Body j,p,n⟩) ∧
      ∃ z, Calm g (selected g r) s keep R state z rest ∧
        admission.validation.check_loop g s z = .ok (m,err) := by
  obtain ⟨seq,⟨_,tracked⟩,_⟩ :=
    source_tables facts bounds layout start depth active nodes edges call
  refine ⟨Waiting.passes facts.parents bounds read wait,?_⟩
  rcases Waiting.step facts.parents bounds active seq read wait tracked.valid reg live stack with
    ⟨_,_,halt,_,failed⟩|⟨z,calm⟩
  · cases Result.ok_injective (halt.symm.trans endAt)
    obtain ⟨_,_,bad⟩ := failed clean
    contradiction
  exact ⟨z,calm,calm.run.symm.trans endAt⟩

end RustM4.SourceAdmission
