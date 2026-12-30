import Proofs.M4.SourceDirectDecision

/-! Bound the postorder by the graph itself. The head of a clause
uses the address of its pattern group, which was visited earlier. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph Host.Storage

variable {g : graph.Graph} {i : graph.Node} {r : Network} {s : admission.order.Order}

theorem scan_bound (active : Active g i r) (seq : Admit.Walk.Sequence g r (.Expr i) s) :
    s.after.val.length ≤ cells g := by
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have same := seq.same _ tour
  have inside : s.after.val ⊆ r.nodes :=
    fun _ h => Labels.included active tour (same.mem_iff.mpr h)
  rw [←size]
  apply (same.nodup_iff.mp one).length_le_of_subset
  intro p mem
  rw [within]
  obtain ⟨_,read,_⟩ := active.direct p (inside mem)
  cases read with
  | body get | level get | expr get | patterns get | rows get =>
    exact (List.getElem?_eq_some_iff.mp get).choose
  | @head q =>
    have group := Labels.head_group active seq.post inside mem
    obtain ⟨_,kids,_⟩ := active.direct (.Patterns q) (inside group)
    cases kids with
    | patterns get => exact (List.getElem?_eq_some_iff.mp get).choose

/-- Sufficient capacities for applying the registered walk to an
unfiltered graph. They still need to be established by the caller. -/
structure DirectSpace (g : graph.Graph) : Prop where
  parts : 2 * cells g + 2 ≤ Usize.max
  volume : Admit.Walk.total g ≤ Usize.max
  words : g.names.words.val.length < Usize.max

theorem decide_direct {id v acc d out} (wrap : Wrapper g id v i acc)
    (bounds : Remaining g) (direct : ∀ a ∈ g.bodies.val, a.pending = false)
    (space : DirectSpace g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p))
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (call : admission.validation.check g s (.Expr i) = .ok out) :
    Decision g i s out := by
  have seq := source_sequence wrap bounds layout start depth active nodes edges scan
  have len := scan_bound active seq
  have parts := space.parts
  exact direct_decision wrap.parents direct bounds layout depth active nodes edges seq
    (by omega) space.volume space.words scan call

end RustM4.SourceAdmission
