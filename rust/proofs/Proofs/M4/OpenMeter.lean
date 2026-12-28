import Proofs.M4.Weights
import Relations.M4.OpenIndex

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel «structure» solve Structural

def charge (c : Changes) := {c with reads := core.num.Usize.saturating_add c.reads 1#usize}

structure Bill (c d : Changes) (n : Nat) : Prop where
  allowance : d.allowance = c.allowance
  lower : c.reads.val ≤ d.reads.val
  upper : d.reads.val ≤ c.reads.val + n
  deps : d.dependencies = c.dependencies
  log : d.answers = c.answers

variable {c d : Changes} {n : Nat}

theorem Bill.same (c : Changes) (n : Nat) : Bill c c n := ⟨rfl,le_rfl,by omega,rfl,rfl⟩

theorem Bill.step (h : Bill (charge c) d n) : Bill c d (n+1) := by
  obtain ⟨a,l,u,t,v⟩ := h
  have room : c.reads.val ≤ Usize.max := by scalar_tac
  simp [charge,saturated] at l u
  exact ⟨a,by omega,by omega,t,v⟩

theorem within (c : Changes) : Changes.within c = .ok (decide (c.reads.val ≤ c.allowance.val)) := by
  simp [Changes.within,UScalar.le_equiv]

theorem charged (c : Changes) : Changes.read c =
    .ok (decide ((charge c).reads.val ≤ (charge c).allowance.val),charge c) := by
  rw [Changes.read,Changes.reserve,lift,bind_ok,within,bind_ok]
  rfl

end RustM4.Lookup
