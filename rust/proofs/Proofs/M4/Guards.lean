import Proofs.M4.System
import Proofs.M4.Index

namespace RustM4.Equations

open Aeneas.Std katlang_kernel Ownership RustM2

def slot : Option signature.Key → Usize
  | none => 0#usize
  | some k => core.num.Usize.saturating_add k 1#usize

def fits (g : Option signature.Key) : Prop := ∀ k, g = some k → k.val < Usize.max

def Table (t : scope.Index Unit) (seen : List Trigger) : Prop :=
  ∀ i g, fits g → ((i,g) ∈ seen ↔ Entry t i (slot g) ())

theorem unique {g h} (one : fits g) (two : fits h) :
    slot g = slot h ↔ g = h := by
  have pos (k : signature.Key) (bound : k.val < Usize.max) :
      (slot (some k)).val = k.val + 1 := by
    simpa [slot] using RustM3.add_val k 1#usize (by simp; omega)
  cases g <;> cases h
  · simp
  · rename_i j
    rw [eqval,pos j (two _ rfl)]
    simp [slot]
  · rename_i i
    rw [eqval,pos i (one _ rfl)]
    simp [slot]
  rename_i i j
  rw [eqval,pos i (one _ rfl),pos j (two _ rfl)]
  simp [eqval]

variable {seen : List Trigger} {t : scope.Index Unit}

theorem firstRead (index : Aligned t) (table : Table t seen) (i : graph.Instance) :
    scope.Index.get t i 0#usize = .ok (if (i,none) ∈ seen then some () else none) := by
  apply searchable index
  intro u
  cases u
  have test := table i none (by intro j e; cases e)
  change (if (i,none) ∈ seen then some () else none) = some () ↔ Entry t i (slot none) ()
  rw [←test]
  split <;> simp_all

theorem remember (index : Aligned t) (table : Table t seen)
    {g} (bounded : fits g) (i : graph.Instance) (room : t.entries.val.length < Usize.max) :
    ∃ b u, scope.Index.insert t i (slot g) () = .ok (b,u) ∧ Aligned u ∧
      (b = true ↔ (i,g) ∉ seen) ∧ Table u (if b then (i,g)::seen else seen) ∧
      u.entries.val.length ≤ t.entries.val.length + 1 := by
  obtain ⟨b,u,insert,valid,new,add⟩ := Ownership.insert index i (slot g) () room
  have yes : b = true ↔ (i,g) ∉ seen := by
    rw [new,table i g bounded]
    exact not_congr ⟨fun ⟨x,h⟩ => h,fun h => ⟨(),h⟩⟩
  refine ⟨b,u,insert,valid,yes,?_⟩
  cases b
  · change u = t at add
    subst u
    exact ⟨table,by omega⟩
  obtain ⟨len,lookup⟩ := add
  refine ⟨?_,by simp [len]⟩
  intro j h within
  simp only [ite_true,List.mem_cons]
  rw [table j h within,lookup,unique within bounded]
  simp [or_comm]

end RustM4.Equations
