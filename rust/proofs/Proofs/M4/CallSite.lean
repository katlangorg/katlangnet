import Relations.M4.Spread
import Proofs.M4.Iteration

namespace RustM4.Spread

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {m : overlay.Map} {n : graph.Node}

theorem usage {s : signature.Selection} {u} (read : s.system.uses.val[n.val]? = some u) :
    signature.System.usage s.system n = .ok u := by simp [signature.System.usage,fetch,read]

theorem expression {e} (atN : g.nodes.val[n.val]? = some e) :
    graph.Graph.expr g n = .ok e := by simp [graph.Graph.expr,fetch,atN]

theorem entry {p} (atN : m.places.val[n.val]? = some p) :
    overlay.Map.at m n = .ok p := by simp [overlay.Map.at,fetch,atN]

theorem source {p} (atN : m.places.val[n.val]? = some p) :
    overlay.Map.source m n = .ok (written p) := by
  rw [overlay.Map.source,entry atN,bind_ok]
  unfold written
  cases p.origin <;> rfl

theorem call {e p} (atN : g.nodes.val[n.val]? = some e)
    (status : m.places.val[n.val]? = some p) :
    rewrite.Rewrites.marked_call g m n = .ok (invoked e.term p.route) := by
  rw [rewrite.Rewrites.marked_call,expression atN,bind_ok]
  cases h : e.term with
  | Dot v w x args y =>
    cases args with
    | some => rfl
    | none =>
      simp [entry status,invoked]
      cases p.route with
      | Extension miss => cases miss <;> rfl
      | _ => rfl
  | _ => rfl

end RustM4.Spread
