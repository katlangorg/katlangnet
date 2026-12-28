import Relations.M4.Challenges
import Proofs.M4.DistinctMask

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {ks : List Key} {prior chosen : List Nat} {b : Assignment} {v : Marking}

theorem only_removed (ks : List Key) (prior : List Nat) (v : Marking) :
    removedBy ks prior v = (active ks prior).filter (fun k => !classOf (pick ks v) k) := by
  simp [removedBy,active,lost,ids,List.filter_filter,Bool.and_comm]
  rfl

theorem choices (ks : List Key) (prior : List Nat) (v : Marking) :
    removedBy ks prior v ∈ subsetsOf (active ks prior) := by
  rw [only_removed]
  exact filtered ..

theorem without_pick (d : ks.Nodup) (valid : validClass ks prior) (chosen : List Nat) :
    classOf (pick ks (withdraw ks prior chosen)) = without prior chosen := by
  funext k
  by_cases mem : k ∈ ids ks
  · obtain ⟨i,found,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp found
    rw [represents_pick d _ j _ get]
    simp [withdraw,get]
  have no : k ∉ prior := fun h => mem (from_subset valid h)
  simp [classOf,pick,without,mem,no]

theorem removed_exact (d : ks.Nodup) (valid : validClass ks prior)
    (test : chosen ∈ subsetsOf (active ks prior)) :
    removedBy ks prior (withdraw ks prior chosen) = chosen := by
  rw [only_removed,without_pick d valid]
  have ok : (active ks prior).Nodup := (unique_ids d).filter _
  refine Eq.trans ?_ (recover ok test)
  apply List.filter_congr
  intro i hi
  have yes := (List.mem_filter.mp hi).2
  simp [without,yes]

theorem scope_iff (len : b.values.val.length = ks.length)
    (marks : Marks b (classOf prior) 0 ks) :
    Within b.values.val v ↔ ∀ j k, ks[j]? = some k → v j = true → classOf prior k.val = true := by
  constructor
  · intro fit j k atJ yes
    have old := marks j k atJ
    simp only [Nat.zero_add] at old
    cases t : classOf prior k.val with
    | true => rfl
    | false =>
      rw [t] at old
      exact False.elim (Bool.false_ne_true ((fit j old).symm.trans yes))
  intro ok j blank
  have pos := (List.getElem?_eq_some_iff.mp blank).choose
  rw [len] at pos
  have atJ := List.getElem?_eq_getElem pos
  have old := marks j _ atJ
  by_contra bad
  have yes := ok j _ atJ (by simpa using bad)
  simp [yes,blank] at old

end RustM4.Support
