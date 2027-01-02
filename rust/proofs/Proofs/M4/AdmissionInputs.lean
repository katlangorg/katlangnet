import Proofs.M4.HostLayout

/-! Storage and layout at the input to the declaration walk.
The order proof applies to any graph with these physical bounds. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Host.Storage

structure Remaining (g : graph.Graph) : Prop where
  room : Space g []
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  chains : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

/-- The program ends in the block of its root and has no host records. -/
structure Prepared (g : graph.Graph) (id : graph.Instance) (i : graph.Node)
    (acc : Slice host.Access) : Prop where
  last : i.val + 1 = g.nodes.val.length
  node : g.nodes.val[i.val]? = some ⟨.Block id,none,none⟩
  parents : g.levels.val = []
  blank : acc.val = []
  tables : Remaining g → Addressed g g.bodies.val.length

end RustM4.SourceAdmission
