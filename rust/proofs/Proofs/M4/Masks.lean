import Relations.M4.Masks
import Proofs.M4.Decisions

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {xs ys : List Nat} {ks : List Key} {v : Marking}

theorem from_subset (h : ys ∈ subsetsOf xs) : ys ⊆ xs := by
  induction xs generalizing ys with
  | nil => simp [subsetsOf] at h; simp [h]
  | cons x xs ih =>
    rw [subsetsOf,List.mem_append] at h
    rcases h with old | new
    · exact fun _ mem => List.mem_cons_of_mem _ (ih old mem)
    obtain ⟨zs,ok,rfl⟩ := List.mem_map.mp new
    exact List.cons_subset_cons _ (ih ok)

theorem filtered (xs : List Nat) (f : Nat → Bool) : xs.filter f ∈ subsetsOf xs := by
  induction xs with
  | nil => simp [subsetsOf]
  | cons x xs ih =>
    rw [List.filter_cons,subsetsOf,List.mem_append]
    split
    · exact .inr (List.mem_map.mpr ⟨xs.filter f,ih,rfl⟩)
    exact .inl ih

theorem subsets_distinct (h : xs.Nodup) : (subsetsOf xs).Nodup := by
  induction xs with
  | nil => simp [subsetsOf]
  | cons x xs ih =>
    obtain ⟨fresh,ok⟩ := List.nodup_cons.mp h
    rw [subsetsOf,List.nodup_append]
    refine ⟨ih ok,(ih ok).map (fun _ _ eq => (List.cons.inj eq).2),?_⟩
    intro ys mem other mapped eq
    subst other
    obtain ⟨zs,_,rfl⟩ := List.mem_map.mp mapped
    exact fresh (from_subset mem List.mem_cons_self)

theorem recover (distinct : xs.Nodup) (valid : ys ∈ subsetsOf xs) :
    xs.filter (classOf ys) = ys := by
  induction xs generalizing ys with
  | nil => simp [subsetsOf] at valid; simp [valid]
  | cons x xs ih =>
    obtain ⟨fresh,ok⟩ := List.nodup_cons.mp distinct
    rw [subsetsOf,List.mem_append] at valid
    rcases valid with old | new
    · have h : x ∉ ys := fun mem => fresh (from_subset old mem)
      rw [List.filter_cons]
      simp [classOf,h,ih ok old]
    obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp new
    rw [List.filter_cons,ite_eq_left (by simp [classOf])]
    congr 1
    have same := ih ok mem
    suffices h : xs.filter (classOf (x::zs)) = xs.filter (classOf zs) from h.trans same
    apply List.filter_congr
    intro t ht
    have neq : t ≠ x := fun e => fresh (e ▸ ht)
    simp [classOf,neq]

end RustM4.Support
