import Relations.M4.StructuralEdges
import Proofs.M4.ChildOrder
import Proofs.M4.Weights

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {n : graph.Node} {e : graph.Expression}
variable {xs : List Ownership.Address}

private theorem nodes {t : graph.Term} (list : Ownership.children g t = some xs) (i : Usize) :
    (do
      let o ← walk.child g t i
      match o with
      | none => .ok none
      | some x => preflight.edges.one (.Expr x.1) : Result (Option Arc)) =
      .ok ((xs.map (fun x => rowEdge x.1))[i.val]?) := by
  obtain ⟨o,call,eq⟩ := Ownership.child_order list i
  rw [call,bind_ok,List.getElem?_map,←eq]
  cases o with
  | none => rfl
  | some x => cases h : x.2 <;> simp [Ownership.address,preflight.edges.one,rowEdge,bare,h]

theorem expression_edges (stored : g.nodes.val[n.val]? = some e)
    (list : Ownership.children g e.term = some xs) (i : Usize) :
    preflight.edges.expression g n i = .ok ((termEdges e.term xs)[i.val]?) := by
  rw [preflight.edges.expression,(Admit.expr_iff _ _ _).mpr stored,bind_ok]
  cases written : e.term
  case Block id =>
    by_cases zero : i = 0#usize
    · simp [zero,preflight.edges.one,termEdges,bare]
    have pos : 1 ≤ i.val := by have := Ownership.step_one zero;omega
    simp [zero,walk.child,List.getElem?_eq_none (by simpa [termEdges] using pos :
      (termEdges (.Block id) xs).length ≤ i.val)]
  case Capture r | List r =>
    by_cases zero : i = 0#usize
    · simp [zero,preflight.edges.one,termEdges,bare]
    have pos : 1 ≤ i.val := by have := Ownership.step_one zero;omega
    simp only [ite_eq_right zero]
    rw [List.getElem?_eq_none (by simpa [termEdges] using pos)]
  case Select a r | Call a r =>
    rcases i.val with _|(_|_) <;> rfl
  case Dot a b c args k =>
    rcases i.val with _|(_|(_|_)) <;> cases args <;> rfl
  all_goals
    have read := nodes list i
    rw [written] at read
    exact read

end RustM4.Structural
