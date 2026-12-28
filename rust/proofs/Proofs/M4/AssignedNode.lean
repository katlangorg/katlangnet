import Proofs.M4.AssignedExpression

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem bodyAddress {d : ParentGraph.Network} (table : Admit.Walk.Table g d)
    {i : graph.Instance} (here : preflight.Part.Body i ∈ d.nodes) :
    ∃ b, g.bodies.val[i.val]? = some b := by
  have kids := table.read _ here
  generalize d.children (.Body i) = xs at kids
  cases kids with
  | body read _ _ => exact ⟨_,read⟩

theorem nodeVisit {i : graph.Node} {e : graph.Expression} {paths}
    (read : g.nodes.val[i.val]? = some e)
    (ok : Sound g acc s) (bounds : Room g acc) (room : Limit s (2+n))
    (edges : Ownership.children g e.term = some paths)
    (ready : Scheduled g s (termEdges e.term paths))
    (nested : ∀ b, e.term = .Block b → ∃ a, g.bodies.val[b.val]? = some a) :
    Completed g acc s (.Expr i) n := by
  obtain ⟨k,build,words⟩ := expression read ok.catalog bounds edges ready nested
  have desc : Described g acc s 0#usize i k := by
    intro l marked
    simp [description,read,words l marked]
  obtain ⟨t,put,all,space,keep,known⟩ := remember ok (smaller room (m := 1+n) (by omega)) desc
  exact ⟨t,by simp [admission.written.Shapes.visit,build,put],all,space,keep,known⟩

end RustM4.Written.Keys
