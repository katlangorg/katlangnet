import Proofs.M4.TableRows
import Proofs.M4.Votes

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {a : Assignment} {xs ys : SearchSpace} {seen : Rows}
variable {mask : List Nat} {left : Masks} {read : Votes.Decoding} {s : Votes.Rule}

theorem count_rest (d : h.keys.Nodup) (all : h.total) (count : Votes.Count read s seen)
    (valid : ∀ mask ∈ left, validClass h.keys mask)
    (discarded : ∀ mask ∈ left, ¬h.goal (positions h.keys mask)) :
    Votes.Count read s (seen ++ left.map h.row) := by
  induction left generalizing seen with
  | nil => simpa
  | cons m ms ih =>
    rw [List.map_cons,rejected_row d all (valid m (by simp)) (discarded m (by simp))]
    simpa using ih (Votes.refuted count)
      (fun x mem => valid x (List.mem_cons_of_mem _ mem))
      (fun x mem => discarded x (List.mem_cons_of_mem _ mem))

theorem complete_count (d : h.keys.Nodup) (all : h.total) (count : Votes.Count read s seen)
    (pool : Pool h xs seen left) (scan : Scan h.keys.length h.goal xs ys none) :
    Votes.Covered read s h.rows :=
  .inl (reorder pool.permutation.symm (count_rest d all count pool.valid (no_more scan pool)))

theorem ambiguous (d : h.keys.Nodup) (all : h.total) (count : Votes.Count read s seen)
    (pool : Pool h xs seen left) (two : 2 ≤ s.grounded.val) : Votes.Covered read s h.rows := by
  refine .inr ⟨two,?_,?_⟩
  · rw [List.any_eq_false]
    intro row mem
    obtain ⟨mask,valid,eq⟩ := List.mem_map.mp mem
    rw [←eq,no_exhausted d all valid]
    simp
  rw [(pool.permutation.filter Row.isGrounded).length_eq,List.filter_append,List.length_append]
  rw [count.grounded] at two
  omega

end RustM4.Support
