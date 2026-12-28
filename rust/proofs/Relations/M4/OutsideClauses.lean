import Relations.M4.Children

/-! Eager reachability in the lowered graph. A family exposes its opens
but entering an arm crosses the boundary of the initial scan. Stored
fallback names are not written children of a dot for this purpose. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel Ownership

inductive Place where
  | body (id : graph.Instance)
  | term (node : graph.Node)

inductive Outside (g : graph.Graph) (root : graph.Instance) : Place → Prop where
  | first : Outside g root (.body root)
  | opened {i : graph.Instance} {a v n} : Outside g root (.body i) →
      g.bodies.val[i.val]? = some a → g.rows.val[a.opens.val]? = some v →
      n ∈ v.val → Outside g root (.term n)
  | output {i : graph.Instance} {a v n} : Outside g root (.body i) →
      g.bodies.val[i.val]? = some a → a.kind ≠ .Family →
      g.rows.val[a.output.val]? = some v → n ∈ v.val → Outside g root (.term n)
  | property {i : graph.Instance} {a} {m : graph.Member} {p} : Outside g root (.body i) →
      g.bodies.val[i.val]? = some a → a.kind ≠ .Family → m ∈ a.properties.val →
      g.members.val[m.val]? = some p → Outside g root (.body p.body)
  | block {n : graph.Node} {e i} : Outside g root (.term n) →
      g.nodes.val[n.val]? = some e → e.term = .Block i → Outside g root (.body i)
  | inside {n : graph.Node} {e xs m pos} : Outside g root (.term n) →
      g.nodes.val[n.val]? = some e → children g e.term = some xs →
      address (m,pos) ∈ xs → pos ≠ .Fallback → Outside g root (.term m)

structure OnlyInClauses (g : graph.Graph) (root : graph.Instance) (keyName : graph.Name) : Prop where
  operands : ∀ (n : graph.Node) e, Outside g root (.term n) → g.nodes.val[n.val]? = some e →
    ∃ xs, children g e.term = some xs
  absent : ∀ (n : graph.Node) e f args callee, Outside g root (.term n) →
    g.nodes.val[n.val]? = some e → e.term = .Call f args →
    g.nodes.val[f.val]? = some callee → callee.term ≠ .Read keyName

end RustM4.Loading
