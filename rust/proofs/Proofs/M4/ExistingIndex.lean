import Proofs.M4.Index

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {α : Type} {t : scope.Index α} {a b : Usize}

/-- Reusing a known key does not need a spare index. -/
theorem reuse (h : Aligned t) (x : α) (old : ∃ y, Entry t a b y) :
    scope.Index.insert t a b x = .ok (false,t) := by
  obtain ⟨k,pack,_,_⟩ := pair a b
  obtain ⟨prior,stored⟩ := old
  obtain ⟨answer,get,ok⟩ := indexed h a b
  have found := (ok prior).mpr stored
  obtain ⟨o,read,_⟩ := RustM3.Names.find h.keys k
  cases o with
  | none =>
    rw [scope.Index.get,pack,bind_ok,read,bind_ok] at get
    cases Result.ok_injective get
    contradiction
  | some i => simp [scope.Index.insert,pack,catalog.Catalog.intern,read]

end RustM4.Ownership
