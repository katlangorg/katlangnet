import Relations.M4.HostBounds
import Relations.M4.Registration
import Relations.M4.ParentGraph

/-! Storage facts at submission. The member indices of an algorithm,
the level views and the empty pattern sentinel are builder-owned.
Expression operands, declarations and cyclic references supplied by
the host have no validity premise. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel

def WellFormed (s : host.Submission) (e : host.Entry) (g : graph.Graph)
    (a : Registration.Accesses) :=
  s.invalid = false ∧ Bounds.Valid g (alloc.vec.Vec.deref a) s.arena.bodies.val.length e

end RustM4.Host

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural

def cells (g : graph.Graph) := g.bodies.val.length + g.levels.val.length +
  g.nodes.val.length + 2 * g.rows.val.length + 2 * g.patterns.val.length

structure Stored (g : graph.Graph) : Prop where
  groups : 0 < g.patterns.val.length
  members : ∀ a ∈ g.bodies.val, ∀ i ∈ a.properties.val, i.val < g.members.val.length
  direct : ∀ a ∈ g.bodies.val, a.pending = false
  levels : ∀ l ∈ g.levels.val, l.view.val < g.bodies.val.length

structure Space (g : graph.Graph) (ps : Registration.Parents) : Prop where
  slots : cells g + 2 * ps.length + 2 ≤ Usize.max
  arms : ∀ a ∈ g.bodies.val,
    a.properties.val.length + 2 * a.arms.val.length + 4 ≤ Usize.max
  parents : ∀ p ∈ ps, p.1.declarations.val.length + 4 ≤ Usize.max
  links : ∀ chain ∈ g.links.val, chain.val.length < Usize.max

def InRange (g : graph.Graph) : Part → Prop
  | .Body i => i.val < g.bodies.val.length
  | .Level k => k.val < g.levels.val.length
  | .Expr n => n.val < g.nodes.val.length
  | .Rows r _ => r.val < g.rows.val.length
  | .Head p | .Patterns p => p.val < g.patterns.val.length

end RustM4.Host.Storage
