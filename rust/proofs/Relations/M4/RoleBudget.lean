import Relations.M4.DotRoles
import Relations.M4.IndexLayout

/-! A closed caller can ask several times whether the same signature is
available. Every slot in the reserve pays for one distinct cache miss,
even when the answer is no. Hits cost no additional binder reads. -/

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership

abbrev Gates := scope.Index Bool
abbrev Pair := Usize × Usize

structure Reserve (m : Inputs) (t : Gates) (w : budget.Meter) (keys : List Pair) : Prop where
  index : IndexLayout t
  sound : ∀ i j b, Entry t i j b → b = m.supplied (i,j)
  covered : ∀ n k, m.gate n = some k → k ∈ keys ∨ Entry t k.1 k.2 (m.supplied k)
  slots : t.entries.val.length + keys.length ≤ Usize.max
  reads : w.reads.val + (keys.map m.cost).sum ≤ w.max_reads.val
  clear : w.failure = none

def Funded (m : Inputs) (t : Gates) (w : budget.Meter) : Prop :=
  ∃ keys, Reserve m t w keys

end RustM4.Roles
