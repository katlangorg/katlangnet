import Proofs.M4.Index
import Proofs.M4.RootSlot

/-! Growth of the capture index. An existing key can still be reused
at the maximum size. In the fresh case the successful push itself
provides the bound needed for the insertion theorem. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

theorem Aligned.inserted {α : Type} {s t : scope.Index α} {i j fresh x}
    (prior : Aligned s) (call : scope.Index.insert s i j x = .ok (fresh,t)) :
    Aligned t := by
  obtain ⟨k,pack,_,_⟩ := pair i j
  obtain ⟨o,read,_⟩ := RustM3.Names.find prior.keys k
  cases o with
  | some id =>
    simp [scope.Index.insert,pack,catalog.Catalog.intern,read] at call
    exact call.2 ▸ prior
  | none =>
    have step := call
    simp only [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read] at step
    obtain ⟨⟨⟨_,_⟩,_⟩,inside,_⟩ := returned step
    obtain ⟨v,push,_⟩ := returned inside
    have room := v.property
    rw [Access.Root.appended push,List.length_append,prior.size] at room
    obtain ⟨_,_,entry,ok,_⟩ := insert prior i j x (by simp at room;omega)
    cases Result.ok_injective (entry.symm.trans call)
    exact ok

end RustM4.Ownership
