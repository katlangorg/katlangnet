import Proofs.M4.SourceScheduleArena

/-! The facts about a stored program that do not depend on its size. After a stopped meter the
bound on the whole program can fail on 32 bit, but only an eligible program is walked as a whole. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Host.Storage

/-- `Arena` without the bound on the whole program. -/
structure Handles (g : graph.Graph) : Prop where
  lists : ∀ ps ∈ g.patterns.val, 2 * ps.val.length ≤ Usize.max
  chains : ∀ ls ∈ g.links.val, 2 + 2 * ls.val.length ≤ Usize.max
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  operands : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

variable {g : graph.Graph}

theorem Arena.handles (h : Arena g) : Handles g :=
  ⟨h.lists,h.chains,h.bodies,h.terms,h.rows,h.operands,h.patterns⟩

theorem Handles.arena (h : Handles g) (size : 2 * cells g + 4 ≤ Usize.max) : Arena g :=
  ⟨size,h.lists,h.chains,h.bodies,h.terms,h.rows,h.operands,h.patterns⟩

end RustM4.Configured.Schedule
