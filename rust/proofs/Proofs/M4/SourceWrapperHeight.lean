import Proofs.M4.SourceWrapperChild

/-! The selected scan bounds the stack below the wrapper. Take a
minimal height for the wrapper itself so its unfinished catalog
entry cannot witness a hit at the smaller height of the child. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children bare Part)

private theorem child_height {d : Network} {root q : Part} {k : Nat}
    (edge : Kid d root q) (whole : Tall (Kid d) k root) :
    ∃ h, h < k ∧ Tall (Kid d) h q ∧ ¬ Tall (Kid d) h root := by
  induction k with
  | zero => cases whole
  | succ k ih =>
    by_cases earlier : Tall (Kid d) k root
    · obtain ⟨h,lt,below,no⟩ := ih earlier
      exact ⟨h,by omega,below,no⟩
    cases whole with
    | intro children => exact ⟨k,Nat.lt_succ_self _,children _ edge,earlier⟩

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    {s : admission.order.Order} {a : graph.Algorithm}

theorem wrapper_body (facts : Wrapper g id v i acc) (layout : Layout g .Evaluation d)
    (start : .Expr i ∈ d.nodes) : ∃ a, g.bodies.val[id.val]? = some a := by
  have one : Children g false (.Expr i) [bare (.Body id)] :=
    .expr (e := ⟨.Block id,none,none⟩) (xs := []) facts.node rfl
  have eq := children_same one (layout.arcs _ start)
  have mem := layout.closed _ start (bare (.Body id)) (eq ▸ List.mem_cons_self)
  have kids : Children g false (.Body id) (d.edges (.Body id)) := layout.arcs _ mem
  generalize d.edges (.Body id) = es at kids
  cases kids with
  | body read => exact ⟨_,read⟩

theorem wrapper_height (facts : Wrapper g id v i acc) (layout : Layout g .Evaluation d)
    (active : Active g i (selected g r)) (nodes : r.nodes = d.nodes)
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (read : g.bodies.val[id.val]? = some a) (now : a.pending = false) :
    Reached (selected g r) (.Expr i) (.Body id) ∧
      ∃ h, h + 2 ≤ Usize.max ∧ Tall (Kid (selected g r)) h (.Body id) ∧
        ¬ Tall (Kid (selected g r)) h (.Expr i) := by
  obtain ⟨es,kids,eq⟩ := active.direct _ active.start
  have edge : bare (.Body id) ∈ (selected g r).children (.Expr i) := by
    rw [eq,children_same kids facts.child]
    exact List.mem_filter.mpr ⟨List.mem_cons_self,by simp [bare,available,read,now]⟩
  have next : Reached (selected g r) (.Expr i) (.Body id) :=
    .next .here (List.mem_map.mpr ⟨_,edge,rfl⟩)
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have cover : xs ⊆ d.nodes := fun _ h => nodes ▸ (List.mem_filter.mp (Labels.included active tour h)).1
  have bound := one.length_le_of_subset cover
  have root := finishes_tall seq.post _ ((seq.same _ tour).mem_iff.mp ((tour.exact _).mpr .here))
  obtain ⟨h,lt,child,no⟩ := child_height (q := .Body id) ⟨_,edge,rfl⟩ root
  have len := (seq.same _ tour).length_eq
  have cap := layout.capacity
  exact ⟨next,h,by omega,child,no⟩

end RustM4.SourceAdmission
