import Proofs.M4.ExpressionEdges

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {g : graph.Graph}

theorem row_edges {r : graph.Rows} {xs} (get : g.rows.val[r.val]? = some xs) (i : Usize) :
    preflight.edges.row g r i = .ok ((xs.val.map rowEdge)[i.val]?) := by
  simp [preflight.edges.row,graph.Graph.bundle_items,fetch,get]
  cases xs.val[i.val]? <;> rfl

theorem nested_edges {p : graph.Patterns} {xs} (get : g.patterns.val[p.val]? = some xs)
    (i : Usize) : preflight.edges.nested g p i = .ok ((xs.val.map subgroup)[i.val]?) := by
  simp [preflight.edges.nested,graph.Graph.items,fetch,get]
  cases xs.val[i.val]? with
  | none => rfl
  | some item => cases shape : item.kind <;> simp [shape,subgroup,preflight.edges.one,bare]

theorem head_edges (p : graph.Patterns) (i : Usize) (last : Bool) :
    preflight.edges.child g (.Head p) i last = .ok ([bare (.Patterns p)][i.val]?) := by
  by_cases zero : i = 0#usize
  · simp [preflight.edges.child,zero,preflight.edges.one,bare]
  have pos : 1 ≤ i.val := by have := Ownership.step_one zero;omega
  rw [preflight.edges.child,ite_eq_right zero,List.getElem?_eq_none (by simpa using pos)]

end RustM4.Structural
