import Relations.M4.HostStorage

/-! Address space for the three variable-length pieces of a level
description. It suffices that each input vector can be stored in a
quarter of the address space, measured in elements. Parameter,
declaration and expression records are each larger than four bytes.
The parent suffix is bounded separately by the evaluation profile. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel

def Small (xs : List α) := 4 * xs.length ≤ Usize.max

structure Payloads (g : graph.Graph) : Prop where
  groups : ∀ ps ∈ g.patterns.val, Small ps.val
  rows : ∀ xs ∈ g.rows.val, Small xs.val
  members : ∀ a ∈ g.bodies.val, Small a.properties.val

structure WordSpace (s : host.Submission) : Prop where
  storage : Payloads s.arena
  declarations : ∀ p ∈ s.parents.val, Small p.1.declarations.val

end RustM4.Host
