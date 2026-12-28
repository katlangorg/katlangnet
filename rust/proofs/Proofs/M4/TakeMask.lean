import Proofs.M4.Pool

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {a : Assignment} {xs ys : SearchSpace} {seen : Rows}
variable {mask : List Nat} {left front rest : Masks}

theorem split_mask (pool : Pool h xs seen (front ++ mask::rest)) :
    h.rows.Perm (seen ++ [h.row mask] ++ (front ++ rest).map h.row) ∧
    (front ++ rest).Nodup ∧
    ∀ x, x ∈ front ++ rest ↔ x ∈ front ++ mask::rest ∧ x ≠ mask := by
  have pm := move mask front rest
  have unique := pm.nodup_iff.mp pool.once
  obtain ⟨single,nodup⟩ := List.nodup_cons.mp unique
  refine ⟨pool.permutation.trans ?_,nodup,?_⟩
  · simpa only [List.map_cons,List.append_assoc,List.singleton_append] using
      (pm.map h.row).append_left seen
  intro x
  rw [pm.mem_iff,List.mem_cons]
  exact ⟨fun h => ⟨.inr h,fun eq => single (eq ▸ h)⟩,
    fun ⟨h,ne⟩ => h.resolve_left ne⟩

theorem take (scan : Scan h.keys.length h.goal xs ys (some a)) (distinct : h.keys.Nodup)
    (pool : Pool h xs seen left) (hit : mask ∈ left) (fit : belongs h.keys a mask) :
    ∃ smaller, Pool h ys (seen ++ [h.row mask]) smaller := by
  obtain ⟨front,rest,rfl⟩ := List.append_of_mem hit
  obtain ⟨perm,once,kept⟩ := split_mask pool
  refine ⟨front ++ rest,perm,once,fun x mem => pool.valid x ((kept x).mp mem).1,?_⟩
  intro y valid
  have step : Extends a.values.val (positions h.keys y) ↔ y = mask := by
    obtain ⟨closed,width,_⟩ := scan.emitted _ rfl
    exact ⟨fun h => single_class distinct closed width valid (pool.valid _ hit) h fit,
      fun eq => eq.symm ▸ fit⟩
  rw [kept,scan.remove,←pool.remains y valid,step]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩⟩

theorem no_more (scan : Scan h.keys.length h.goal xs ys none) (pool : Pool h xs seen left) :
    ∀ x ∈ left, ¬h.goal (positions h.keys x) := by
  intro x mem goal
  exact scan.none _ ((pool.remains x (pool.valid x mem)).mp ⟨mem,goal⟩)

end RustM4.Support
