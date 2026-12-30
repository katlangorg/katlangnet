import Proofs.M4.SourceSequence

/-! Sharing is recorded before the availability test. The marks can
include pending bodies. For every available part the count still agrees
with the selected walk, including the root and every repeated edge. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph
open scoped Classical

variable {g : graph.Graph} {r : Network} {i : graph.Node} {q : Part}

private theorem kept_count (live : available g q = true) (xs : List Part) :
    (xs.filter (available g)).countP (fun p => decide (p = q)) =
      xs.countP (fun p => decide (p = q)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases same : p = q
    · subst p
      simp [live,ih]
    cases h : available g p <;> simp [h,same,ih]

private theorem kept_edges (xs : List Part) :
    (xs.filter (available g)).flatMap (destinations (selected g r)) =
      (xs.flatMap (destinations (stopped g r))).filter (available g) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filter_append,←ih]
    cases h : available g p <;>
      simp [destinations,selected,stopped,h,List.filter_map,Function.comp_def]

theorem selected_multiple {xs} (tour : Tour (stopped g r) [] [.Expr i] xs)
    (live : available g q = true) :
    Multiple (stopped g r) (.Expr i) q ↔ Multiple (selected g r) (.Expr i) q := by
  have reduced : Tour (selected g r) [] [.Expr i] (xs.filter (available g)) := retain_tour tour
  constructor
  · rintro ⟨parts,path,many⟩
    rw [path.unique tour] at many
    refine ⟨_,reduced,?_⟩
    rwa [kept_edges,List.countP_cons,kept_count live,←List.countP_cons]
  rintro ⟨parts,path,many⟩
  rw [path.unique reduced,kept_edges,List.countP_cons,kept_count live,←List.countP_cons] at many
  exact ⟨_,tour,many⟩

theorem source_sharing {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    {s : admission.order.Order} (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (call : admission.order.declarations g (.Expr i) = .ok s) :
    Ownership.Aligned s.shared ∧
      ∀ p, available g p = true →
        (Admit.Walk.Marked s.shared p ↔ Multiple (selected g r) (.Expr i) p) := by
  obtain ⟨_,⟨_,tracked⟩,exactly⟩ :=
    source_tables facts bounds layout start depth active nodes edges call
  obtain ⟨_,tour,_⟩ := source_declaration_order g id v i acc facts bounds d r layout start
    depth active nodes edges s call
  exact ⟨tracked.valid,fun p live => (exactly p).trans (selected_multiple tour live)⟩

end RustM4.SourceAdmission
