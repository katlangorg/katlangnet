import Proofs.M4.SourceRegionStart
import Proofs.M4.SourceScanBound

/-! Inspect the actual source validation meter after building regions.
A limit here has an exact charge trace but the source stop specification
also requires a table containing the root. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules

variable {g : graph.Graph} {s : admission.order.Order} {i : graph.Node} {out : admission.Verdict}

def Ready (g : graph.Graph) (s : admission.order.Order) : Prop :=
  nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728 ∧
  ∃ clock R m, InitialMeter g clock ∧
    admission.regions.Regions.new g s clock = .ok (R,m) ∧ Account g m ∧ m.failure = none

theorem validation_start {id v acc d r}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (check : admission.validation.check g s (.Expr i) = .ok out) :
    Ready g s ∨ Exhausted g out ∧ Measured g s (.Expr i) out := by
  have seq := source_sequence facts bounds layout start depth active nodes edges scan
  obtain ⟨_,tour,_⟩ := seq.visit
  have reads : ∀ p ∈ s.after.val, ∃ es, Children g true p es ∧ es.length ≤ Usize.max := by
    intro p hit
    have mem := Labels.included active tour ((seq.same _ tour).mem_iff.mpr hit)
    have whole := (List.mem_filter.mp mem).1
    have full := edges p whole
    exact ⟨_,full.1,full.2.length_eq.le.trans (layout.bounded p (nodes ▸ whole))⟩
  obtain ⟨clock,R,m,initial,build,adv,stop⟩ := SourceMeter.start reads check
  cases failed : m.failure with
  | some reason => exact .inr (stop reason failed).2
  | none =>
    have ok := adv.clean failed
    rw [initial.source] at ok
    split at ok
    · contradiction
    next small =>
      refine .inl ⟨?_,?_,clock,R,m,initial,build,adv.charge (.start initial),failed⟩
      · exact le_of_not_gt (not_or.mp small).1
      · exact le_of_not_gt (not_or.mp small).2

theorem pending_requires_ready {id v acc d r}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (pending : ∃ a ∈ g.bodies.val, a.pending = true)
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (check : admission.validation.check g s (.Expr i) = .ok out)
    (decision : Decision g i s out) : Ready g s := by
  rcases validation_start facts bounds layout start depth active nodes edges scan check with
    ok|⟨⟨_,why,_,_,limit⟩,_⟩
  · exact ok
  rcases decision with stop|⟨_,_,judged⟩
  · obtain ⟨_,_,table,_⟩ := (stopped_iff facts.node rfl).mp stop
    obtain ⟨a,mem,wait⟩ := pending
    exact Bool.noConfusion (wait.symm.trans (table.direct a mem))
  exact False.elim (judged.no_limit why limit)

end RustM4.SourceAdmission
