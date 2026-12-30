import Proofs.M4.SourceVisitEdges

/-! Free names only come from completed rows. A child with a free
name therefore supplies a real selected edge, even if some of its
siblings have no region at all. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Part Arc Children Diagram Layout)
open HostRules.Regions

structure VisitNames (g : graph.Graph) (i : graph.Node) (r : Network)
    (R : Store) (keep : graph.Instance → Bool) : Prop where
  active : Active g i (selected g r)
  needs : ∀ q, Reached (selected g r) (.Expr i) q → ∀ n,
    Free R q n ↔ External g (selected g r) n q
  listed : ∀ j, keep j = true ↔ Listed g (selected g r) (.Expr i) j
  present : ∀ p n, Free R p n → available g p = true

variable {g : graph.Graph} {i : graph.Node} {r : Network} {p q : Part}
    {R : Store} {n : graph.Name} {j : graph.Instance} {keep : graph.Instance → Bool}

theorem visit_names {id v acc} {d : Diagram} {s : Order}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    (reg : Storage g (selected g r) (.Expr i) R s.after.val)
    (needs : ∀ q, Reached (selected g r) (.Expr i) q → ∀ n,
      Free R q n ↔ External g (selected g r) n q) : VisitNames g i r R keep := by
  refine ⟨active,needs,source_selection facts bounds layout start depth active nodes edges
    scan keep marks.marks,?_⟩
  intro p n free
  by_cases hit : p ∈ s.after.val
  · exact (source_part facts bounds layout start depth active nodes edges scan p).2 hit
  have read : ReadsAt R p 0#usize [] := ⟨⟨none,reg.absent p hit,rfl⟩,reg.zero⟩
  cases (read.free reg.ok).mp free

variable (vis : VisitNames g i r R keep)

include vis in
theorem VisitNames.protect (here : OpenAt (selected g r) (.Expr i) (.Body j))
    {xs} (read : Children g true (.Body j) xs)
    (edge : ∃ e ∈ xs, e.part = q) (need : Free R q n) :
    Protected g keep (Incoming g R) j n := by
  have link := active_edge vis.active here read edge (vis.present _ _ need)
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp link
  exact source_protects vis.active vis.needs vis.listed here (.inr ⟨e,mem,need⟩)

include vis in
theorem VisitNames.up (here : OpenAt (selected g r) (.Expr i) p)
    {xs} (read : Children g true p xs) (edge : ∃ e ∈ xs, e.part = q)
    (live : Relevant g p) (empty : level p = none) (need : Free R q n) : Free R p n :=
  external_up vis.needs here live empty
    (active_edge vis.active here read edge (vis.present _ _ need)) need

end RustM4.SourceAdmission
