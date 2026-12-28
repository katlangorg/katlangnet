import Proofs.M4.BodyEdges

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

theorem child {g : graph.Graph} {p : Part} {xs : List Arc} {last : Bool}
    (ordered : Children g last p xs) (i : Usize) :
    preflight.edges.child g p i last = .ok (xs[i.val]?) := by
  cases ordered with
  | body get look room =>
    rw [preflight.edges.child]
    exact body_edges get look room i last
  | level level get look room =>
    rw [preflight.edges.child]
    simp [graph.Graph.level,fetch,level,level_edges get look room]
  | expr get atoms => rw [preflight.edges.child];exact expression_edges get atoms i
  | rows get => rw [preflight.edges.child];exact row_edges get i
  | patterns get => rw [preflight.edges.child];exact nested_edges get i
  | head => exact head_edges _ _ _

end RustM4.Structural
