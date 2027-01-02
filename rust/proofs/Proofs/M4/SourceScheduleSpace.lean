import Proofs.M4.SourceScheduleVolume
import Proofs.M4.HostLayout

/-! Physical bounds needed to use an arena before appending
the admission wrapper. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Host.Storage

/-- Only records that can be changed or added by rewriting. -/
structure Arena (g : graph.Graph) : Prop where
  size : 2 * cells g + 4 ≤ Usize.max
  lists : ∀ ps ∈ g.patterns.val, 2 * ps.val.length ≤ Usize.max
  chains : ∀ ls ∈ g.links.val, 2 + 2 * ls.val.length ≤ Usize.max
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  operands : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

end RustM4.Configured.Schedule
