import Proofs.M4.Volume
import Proofs.M4.Architecture
import Relations.M4.HostRules

/-! A dotted alias head follows only argumentless receiver edges. Its
continuation is a structural child, hence has a smaller derivation even
if the weighting policy does not charge that edge. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Diagram}

private theorem child_if_dot {n : graph.Node} (layout : Layout g .Evaluation d)
    (here : preflight.Part.Expr n ∈ d.nodes) :
    ∃ e, graph.Graph.expr g n = .ok e ∧
      ∀ r k slot f, e.term = .Dot r k slot none f → rowEdge r ∈ d.edges (.Expr n) := by
  have edges : Children g false (.Expr n) (d.edges (.Expr n)) := layout.arcs _ here
  generalize d.edges (.Expr n) = arcs at edges ⊢
  cases edges with
  | @expr _ e _ read _ =>
    refine ⟨e,(expr_iff ..).mpr read,?_⟩
    intro r k slot f shape
    simp [shape,termEdges]

/-- The walk to the head follows the path. -/
theorem head_loop {n h : graph.Node} {ns : List graph.Name} (path : HostRules.Spine g n h ns) :
    admission.order.alias_head_loop g n = .ok h := by
  induction path with
  | @head n e get stop =>
    rw [admission.order.alias_head_loop,(expr_iff ..).mpr get,bind_ok]
    cases shape : e.term <;> try rfl
    rename_i r k slot args f
    cases args with
    | some _ => rfl
    | none => exact (stop _ _ _ _ shape).elim
  | @dot n e r m s f h ns get shape _ ih =>
    rw [admission.order.alias_head_loop,(expr_iff ..).mpr get,bind_ok]
    simpa [shape] using ih

theorem dot_trace {p m} (layout : Layout g .Evaluation d) (here : p ∈ d.nodes)
    (below : Below d p m) (n : graph.Node) (eq : p = .Expr n) :
    ∃ h ns e, HostRules.Spine g n h ns ∧ g.nodes.val[h.val]? = some e := by
  induction below generalizing n with
  | @node p m _ _ _ ih =>
    subst p
    obtain ⟨e,read,child⟩ := child_if_dot layout here
    have get := (expr_iff ..).mp read
    by_cases path : ∃ r k slot f, e.term = .Dot r k slot none f
    · obtain ⟨r,k,slot,f,shape⟩ := path
      have mem := child _ _ _ _ shape
      obtain ⟨h,ns,e',path,last⟩ := ih _ mem (layout.closed _ here _ mem) r rfl
      exact ⟨h,_,e',.dot get shape path,last⟩
    · exact ⟨n,[],e,.head get fun r k s f eq => path ⟨r,k,s,f,eq⟩,get⟩

theorem alias_path {r : Network} {n : graph.Node} (table : Table g r)
    (here : preflight.Part.Expr n ∈ r.nodes) :
    ∃ h ns e, HostRules.Spine g n h ns ∧ g.nodes.val[h.val]? = some e := by
  obtain ⟨a,layout,ok⟩ := table.below
  obtain ⟨inside,below,_⟩ := ok _ here
  exact dot_trace layout inside below n rfl

end RustM4.Admit.Walk
