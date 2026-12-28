import Relations.M4.Pool
import Proofs.M4.DistinctMask

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {a : Assignment} {xs ys : SearchSpace} {seen : Rows} {left : Masks}
variable {mask : List Nat} {s : Votes.Rule} {read : Votes.Decoding}

theorem fresh_pool (distinct : h.keys.Nodup) (all : ∀ v, Extends a.values.val v) :
    Pool h [a] [] h.choices := by
  refine ⟨List.Perm.refl _,subsets_distinct (unique_ids distinct),fun _ x => x,?_⟩
  intro mask valid
  have found : mask ∈ h.choices := valid
  simp [compatible,Contains,all,found]

theorem any_perm {α : Type} {xs ys : List α} (perm : xs.Perm ys) (test : α → Bool) :
    xs.any test = ys.any test := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨i,m,e⟩ => ⟨i,perm.mem_iff.mp m,e⟩,fun ⟨i,m,e⟩ => ⟨i,perm.mem_iff.mpr m,e⟩⟩

theorem reorder {xs ys : Rows} (perm : xs.Perm ys) (count : Votes.Count read s xs) :
    Votes.Count read s ys := by
  have filter := perm.filter Row.isGrounded
  refine ⟨(any_perm perm _).symm.trans count.complete,
    count.grounded.trans filter.length_eq,count.unresolved.trans (any_perm perm _),
    count.unsupported.trans (any_perm perm _),count.meaningless.trans (any_perm perm _),?_⟩
  intro f single
  apply count.value
  rw [single] at filter
  exact List.perm_singleton.mp filter

theorem move {α : Type} (head : α) (left right : List α) :
    (left ++ head::right).Perm (head :: (left ++ right)) := by
  induction left with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (ih.cons x).trans (List.Perm.swap _ _ _)

theorem arrived (scan : Scan h.keys.length h.goal xs ys (some a)) (distinct : h.keys.Nodup)
    (pool : Pool h xs seen left) :
    ∃ choice ∈ left, belongs h.keys a choice ∧ h.goal (positions h.keys choice) := by
  obtain ⟨closed,width,_⟩ := scan.emitted _ rfl
  obtain ⟨v,fits⟩ := extend a
  let chosen := pick h.keys v
  have valid : validClass h.keys chosen := filtered ..
  have hit : belongs h.keys a chosen := fit_pick distinct width fits
  have yes := (pool.remains chosen valid).mpr (scan.hit hit)
  exact ⟨chosen,yes.1,hit,yes.2⟩

end RustM4.Support
