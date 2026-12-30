import Proofs.M4.FactEdits

/-! Resolving an open target records the path in reference slots.
The level index is extended only on the first occurrence of a
provider in the new list. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {base f t : «structure».Facts} {bound : Nat}

theorem Kept.target {g s n c r b} (h : Kept base f bound)
    (run : opens.Facts.target f g s n c = .ok (r,t,b)) : Kept base t bound := by
  have eq := path_record run
  unfold References at eq
  rw [eq]
  exact ⟨⟨h.size,h.candidates,h.absent,h.branches,h.recovered,h.offered,h.provided,h.answers⟩,
    h.prior.declaring,h.prior.offered,h.prior.recovered,h.prior.candidates,h.prior.branches,
    h.prior.posted,h.prior.listed⟩

theorem Kept.providers {g s id c b} (h : Kept base f bound)
    (run : opens.Facts.providers f g s id c = .ok (t,b)) : Kept base t bound := by
  rcases refreshed h.provided run with same | scan
  · rw [same]; exact h
  refine ⟨?_,h.prior.trans scan.retained⟩
  have keys := scan.aligned
  have size := scan.length.trans h.size
  rw [scan.shape]
  exact ⟨size,h.candidates,h.absent,h.branches,h.recovered,h.offered,keys,h.answers⟩

theorem Keys.target {g s n c r b} (h : Keys f bound)
    (run : opens.Facts.target f g s n c = .ok (r,t,b)) : Keys t bound :=
  (h.start.target run).toKeys

theorem Keys.providers {g s id c b} (h : Keys f bound)
    (run : opens.Facts.providers f g s id c = .ok (t,b)) : Keys t bound :=
  (h.start.providers run).toKeys

end RustM4.Lookup.Census
