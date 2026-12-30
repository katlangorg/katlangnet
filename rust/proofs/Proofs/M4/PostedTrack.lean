import Proofs.M4.PostedFrame
import Proofs.M4.FactKeys

/-! Bind the physical invariant to the census whose declarations are
being consulted. A proof can start at any valid table. The extra
conclusion records what subsequent solver operations preserve. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t x y : Facts} {id : graph.Instance}

structure Kept (base out : Facts) (bound : Nat) : Prop extends Keys out bound where
  prior : Retained base out

variable {base : Facts} {bound : Nat}

theorem Keys.start (h : Keys f bound) : Kept f f bound := ⟨h,.refl _⟩

theorem Kept.put {i a back} (h : Kept base f bound)
    (write : Facts.edit f i = .ok (a,back)) (v : Summary)
    (same : v.providers = a.providers) : Kept base (back v) bound := by
  refine ⟨?_,h.prior.trans (Retained.edit write v same)⟩
  rw [(edited write v).2]
  exact ⟨by simp [RustM3.write_val,h.size],h.candidates,h.absent,h.branches,
    h.recovered,h.offered,h.provided,h.answers⟩

theorem Kept.reference {i x back} (h : Kept base f bound)
    (write : Facts.at f i = .ok (x,back)) (v : Reference) : Kept base (back v) bound := by
  have fresh : References f f := rfl
  have stored := fresh.write write v
  unfold References at stored
  rw [stored]
  exact ⟨⟨h.size,h.candidates,h.absent,h.branches,h.recovered,h.offered,h.provided,h.answers⟩,
    h.prior.declaring,h.prior.offered,h.prior.recovered,h.prior.candidates,h.prior.branches,
    h.prior.posted,h.prior.listed⟩

end RustM4.Lookup.Census
