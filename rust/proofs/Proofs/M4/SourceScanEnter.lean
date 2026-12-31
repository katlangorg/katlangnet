import Proofs.M4.SourceScanRecord
import Proofs.M4.SourcePostTrail

/-! Preconditions for traversal under a body or expression. Charge
properties only on the part set of interest. Unrelated bodies in the
arena can share property lists with the selected subtree. -/

namespace RustM4.SourceAdmission.Scan

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk

structure Plan (g : graph.Graph) (d : Diagram) (r : Network) : Prop where
  layout : Layout g .Evaluation d
  inside : r.nodes ⊆ d.nodes
  cap : r.nodes.length + 2 ≤ Usize.max
  arcs : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p)
  closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes
  empty : g.levels.val = []
  names : ∀ xs : List Part, xs.Nodup → xs ⊆ r.nodes → count g xs ≤ Usize.max

variable {g : graph.Graph} {d : Diagram} {r : Network} {s : Order} {w : Work}
  {jobs : List Task} {p : Part} {seen : List Part}

theorem Plan.bounded (plan : Plan g d r) (q : Part) (hq : q ∈ r.nodes) :
    (r.children q).length ≤ Usize.max :=
  (plan.arcs q hq).2.length_eq.le.trans (plan.layout.bounded q (plan.inside hq))

theorem enter (plan : Plan g d r) (mem : p ∈ r.nodes) (depth : Below d p 300)
    {marks} (extra : Tracked r marks (seen ++ [p]))
    (t : Capacity s seen.length (count g seen)) (stack : Stack w jobs)
    (room : jobs.length ≤ seen.length) :
    ∃ z v, admission.order.enter g s p w false = .ok (z,v) ∧
      Capacity z (seen ++ [p]).length (count g (seen ++ [p])) ∧
      z.after = s.after ∧ z.shared = s.shared ∧
      (if available g p then Stack v (.More p 0#usize::jobs) else Stack v jobs) := by
  have cap := plan.cap
  have len := extra.bound
  simp only [List.length_append,List.length_singleton] at len ⊢
  obtain ⟨y,push,more⟩ := Stack.push stack (.More p 0#usize) (by omega)
  have same : Capacity s (seen.length + 1) (count g (seen ++ [p])) :=
    t.more (by omega) (by simp [count])
  have arcs := (plan.arcs _ mem).1
  generalize r.children p = es at arcs
  cases arcs with
  | @body i a ms body props _ =>
    have get := (Admit.body_iff ..).mpr body
    cases pending : a.pending with
    | true =>
      have absent := Post.noParent plan.empty (fun q h => (plan.arcs q h).1)
        plan.closed mem body
      exact ⟨s,w,by simp [admission.order.enter,get,pending,absent],same,rfl,rfl,
        by simpa [available,body,pending] using stack⟩
    | false =>
      have price : count g (seen ++ [.Body i]) = count g seen + a.properties.val.length := by
        simp [count,group,stored,body]
      obtain ⟨z,run,next,after,shared⟩ :=
        record plan.layout (plan.inside mem) depth body (HostRules.known_members props)
          t (by omega) (by rw [← price]; exact plan.names _ extra.unique extra.inside)
      exact ⟨z,y,by simp [admission.order.enter,get,pending,run,push],price.symm ▸ next,
        after,shared,by simpa [available,body,pending] using more⟩
  | level level _ _ _ => simp [plan.empty] at level
  | expr | rows | head | patterns =>
    exact ⟨s,y,by simp [admission.order.enter,push],same,rfl,rfl,more⟩

end RustM4.SourceAdmission.Scan
