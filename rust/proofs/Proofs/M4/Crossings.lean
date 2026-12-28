import Relations.M4.Multiplicity
import Proofs.M4.OrderTables

/-! Count the work still to be inspected and the new edges contributed
by first visits. The shared index records exactly the second encounters.
An old handle contributes a prior occurrence even before the inspection
of the pending stack begins. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel Structural Ownership ParentGraph
open scoped Classical

variable {d : Network} {xs seen out : List Part} {i j k : Marks} {p : Part}

def Crossings (d : Network) (seen xs out : List Part) (i k : Marks) : Prop :=
  ∀ q, Marked k q ↔ Marked i q ∨
    2 + (seen.flatMap (destinations d)).countP (fun a => decide (a = q)) ≤
      (if q ∈ seen then 1 else 0) +
      (xs ++ out.flatMap (destinations d)).countP (fun a => decide (a = q))

theorem new_positions (walk : Tour d seen xs out) (q : Part) :
    (seen.flatMap (destinations d)).countP (fun a => decide (a = q)) ≤
    (out.flatMap (destinations d)).countP (fun a => decide (a = q)) := by
  induction walk with
  | halt => exact Nat.le_refl _
  | skip _ _ ih => exact ih
  | enter _ _ ih =>
    rw [List.flatMap_append,List.countP_append] at ih
    omega

theorem Crossings.empty (d : Network) (seen) (i : Marks) : Crossings d seen [] seen i i := by
  intro q
  simp only [List.nil_append]
  refine ⟨Or.inl,?_⟩
  rintro (prior|many)
  · exact prior
  split at many <;> omega

theorem Crossings.skipped (t : Crossings d seen xs out j k) (walk : Tour d seen xs out)
    (old : p ∈ seen) (put : ∀ q, Marked j q ↔ Marked i q ∨ q = p) :
    Crossings d seen (p::xs) out i k := by
  intro q
  rw [t,put]
  by_cases same : q = p
  · subst q
    have le := new_positions walk p
    constructor
    · intro _
      right
      simp [old]
      omega
    · exact fun _ => .inl (.inr rfl)
  · simp [Ne.symm same,same]

theorem Crossings.added (fresh : p ∉ seen)
    (t : Crossings d (seen ++ [p]) (destinations d p ++ xs) out j k) (eq : j = i) :
    Crossings d seen (p::xs) out i k := by
  subst j
  intro q
  rw [t]
  apply or_congr Iff.rfl
  by_cases same : q = p
  · subst q
    simp [fresh]
    omega
  · simp [same,Ne.symm same]
    omega

theorem Crossings.exact (walk : Tour d [] [p] out)
    (t : Crossings d [] [p] out i k) (blank : ∀ q, ¬Marked i q) (q : Part) :
    Marked k q ↔ Multiple d p q := by
  rw [t]
  simp only [blank, false_or,List.flatMap_nil,List.countP_nil,List.not_mem_nil,ite_false,
    Nat.zero_add,Nat.add_zero,List.singleton_append]
  exact ⟨fun h => ⟨out,walk,h⟩,fun ⟨_,u,h⟩ => u.unique walk ▸ h⟩

end RustM4.Admit.Walk
