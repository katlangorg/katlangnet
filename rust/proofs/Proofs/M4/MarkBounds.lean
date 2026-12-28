import Proofs.M4.Index
import Proofs.M4.ParentMarks

/-! A repeated insertion at one address cannot consume another slot. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

abbrev Order := admission.order.Order

structure Bounded (i : Marks) (n : Nat) : Prop where
  ok : Aligned i
  size : i.entries.val.length ≤ n

theorem Bounded.weaken {i n m} (a : Bounded i n) (h : n ≤ m) : Bounded i m :=
  ⟨a.ok,a.size.trans h⟩

theorem Bounded.next {i n} (a : Bounded i n) (p q : Usize) (room : n < Usize.max) :
    ∃ b j, scope.Index.insert i p q () = .ok (b,j) ∧ Bounded j (n + 1) ∧
      (b = true ↔ ¬Entry i p q ()) ∧
      ∀ u v, Entry j u v () ↔ Entry i u v () ∨ u = p ∧ v = q := by
  obtain ⟨b,j,put,ok,fresh,write⟩ := Ownership.insert a.ok p q () (Nat.lt_of_le_of_lt a.size room)
  have no : b = true ↔ ¬Entry i p q () :=
    ⟨fun h e => fresh.mp h ⟨(),e⟩,fun h => fresh.mpr fun ⟨_,e⟩ => h e⟩
  refine ⟨b,j,put,⟨ok,?_⟩,no,?_⟩
  · have := a.size
    split at write
    · simp [write.1];omega
    rw [write]
    omega
  split at write
  · simp [write.2]
  next h =>
    have old : Entry i p q () := by simpa [h] using no
    rw [write]
    intro u v
    exact ⟨.inl,fun choice => choice.elim id fun ⟨e,f⟩ => e.symm ▸ f.symm ▸ old⟩

theorem Bounded.same {i n} (a : Bounded i n) (p q : Usize) (mem : Entry i p q ())
    (room : n < Usize.max) : scope.Index.insert i p q () = .ok (false,i) := by
  obtain ⟨b,j,put,_,fresh,write⟩ := Ownership.insert a.ok p q () (Nat.lt_of_le_of_lt a.size room)
  cases b with
  | true => exact (fresh.mp rfl ⟨(),mem⟩).elim
  | false =>
    have back : j = i := write
    rwa [back] at put

end RustM4.Admit.Walk
