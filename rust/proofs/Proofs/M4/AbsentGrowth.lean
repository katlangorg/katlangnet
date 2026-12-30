import Proofs.M4.AbsentWorkload
import Relations.M4.HostStorage

/-! The unavailable-module scan and structural preflight index
different parts of the same graph. Preserve both estimates at each
operation. The fanout bound applies to each body separately. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel
open Host.Storage (cells)

def fanout (a : graph.Algorithm) := a.properties.val.length + 2 * a.arms.val.length

def Narrow (g : graph.Graph) (n : Nat) := ∀ a ∈ g.bodies.val, fanout a ≤ n

structure Growth (g h : graph.Graph) (n k : Nat) : Prop extends Frame g h n where
  slots : cells h ≤ cells g + k
  arms : ∀ {p}, Narrow g p → Narrow h (p + k)
  links : h.links = g.links
  levels : h.levels = g.levels

variable {g h j : graph.Graph} {n m k l i p : Nat}

theorem Growth.trans (a : Growth g h n k) (b : Growth h j m l) :
    Growth g j (n + m) (k + l) where
  toFrame := a.toFrame.trans b.toFrame
  slots := by have := a.slots; have := b.slots; omega
  arms := fun ok => by rw [←Nat.add_assoc];exact b.arms (a.arms ok)
  links := b.links.trans a.links
  levels := b.levels.trans a.levels

theorem Growth.raise (a : Growth g h n k) (le : n ≤ i) (high : k ≤ p) :
    Growth g h i p where
  toFrame := a.toFrame.raise le
  slots := a.slots.trans (Nat.add_le_add_left high _)
  arms := fun ok x m => (a.arms ok x m).trans (Nat.add_le_add_left high _)
  links := a.links
  levels := a.levels

theorem Growth.refl (g : graph.Graph) : Growth g g 0 0 :=
  ⟨.same rfl rfl rfl rfl,le_rfl,fun ok => ok,rfl,rfl⟩

theorem Growth.names (g : graph.Graph) (a : graph.Names) : Growth g {g with names := a} 0 0 :=
  ⟨.names g a,le_rfl,fun ok => ok,rfl,rfl⟩

end RustM4.Configured.Absent
