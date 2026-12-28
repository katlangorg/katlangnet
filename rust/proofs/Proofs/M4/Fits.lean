import Proofs.M4.Withdraw

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {ks : List Key} {prior chosen : List Nat} {b : Assignment} {v : Marking} {c : Meaning}

theorem reduction (d : ks.Nodup) (valid : validClass ks prior) (len : b.values.val.length = ks.length)
    (marks : Marks b (classOf prior) 0 ks) (within : Within b.values.val v) :
    without prior (removedBy ks prior v) = classOf (pick ks v) := by
  funext k
  by_cases mem : k ∈ ids ks
  · have included : classOf (pick ks v) k = true → classOf prior k = true := by
      obtain ⟨i,found,rfl⟩ := List.mem_map.mp mem
      obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp found
      rw [represents_pick d v j _ get]
      exact (scope_iff len marks).mp within j _ get
    apply Bool.eq_iff_iff.mpr
    simp [without,removedBy,lost,loss,classOf,show k ∈ ks.map UScalar.val from mem] at included ⊢
    grind
  have no : k ∉ prior := fun h => mem (from_subset valid h)
  simp [without,classOf,no,pick,mem]

theorem permitted (len : b.values.val.length = ks.length)
    (marks : Marks b (classOf prior) 0 ks) (chosen : List Nat) :
    Within b.values.val (withdraw ks prior chosen) := by
  apply (scope_iff len marks).mpr
  intro i k get
  simp [withdraw,get,without]
  exact fun h _ => h

theorem admissible_iff (d : ks.Nodup) (marks : Marks b (classOf prior) 0 ks) :
    KeepsSupport ks c b v ↔ (removedBy ks prior v).any (stillCalculation (c v)) = false := by
  simp only [List.any_eq_false]
  constructor
  · intro survive k mem
    obtain ⟨atKey,yes,no⟩ := (show k ∈ ids ks ∧ classOf prior k = true ∧ classOf (pick ks v) k = false
      by simpa [removedBy,lost,ids,loss] using mem)
    obtain ⟨i,atI,rfl⟩ := List.mem_map.mp atKey
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp atI
    rw [represents_pick d v j i hit] at no
    have old := marks j _ hit
    rw [Nat.zero_add,yes] at old
    have neq := survive j i hit old no
    cases actual : c v i.val <;> simp [bit,actual,undecidedLink,stillCalculation] at neq ⊢
    exact neq
  intro h j k read old absent
  have assigned := marks j _ read
  simp [old] at assigned
  have mem : k.val ∈ removedBy ks prior v := by
    have member : k.val ∈ ids ks := List.mem_map.mpr ⟨k,List.mem_of_getElem? read,rfl⟩
    simp [removedBy,lost,loss,show k.val ∈ ks.map UScalar.val from member,assigned,
      represents_pick d v j k read,absent]
  have zero := h k.val mem
  simp [bit,zero]

end RustM4.Support
