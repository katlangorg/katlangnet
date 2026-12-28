import Proofs.M4.Architecture
import Proofs.M4.AllChildren
import Proofs.M4.Finish

namespace RustM4.Structural

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {q : Profile} {d : Diagram}

theorem inspection {f : preflight.Frame} (order : Inspected g q f.part (d.edges f.part)) :
    Outgoing g q f ((d.edges f.part)[f.next.val]?) := by
  exact child order _

theorem atExpr {k : graph.Node} {xs : List Arc} (known : Inspected g q (.Expr k) xs) :
    ∃ e, g.nodes.val[k.val]? = some e ∧
      preflight.edges.child g (.Expr k) 0#usize false = .ok (xs[0]?) := by
  unfold Inspected at known
  have call := child known 0#usize
  cases known with
  | expr read _ => exact ⟨_,read,call⟩

theorem spine_shape (t : graph.Term) : preflight.spine t = .ok (iterative t) := by
  cases t <;> rfl

end RustM4.Structural
