import Proofs.M4.FlatMembers

/-! Each slot group can be billed only once. The traversal can therefore
store its entire name table in the sum of the input groups, even if a
subtree has many incoming edges. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network}

private theorem contained {xs ys : List α} (f : α → List β)
    (one : xs.Nodup) (sub : xs ⊆ ys) :
    (xs.flatMap f).length ≤ (ys.flatMap f).length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨new,prior⟩ := List.nodup_cons.mp one
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    obtain ⟨us,vs,rfl⟩ := List.mem_iff_append.mp mem
    have inside : xs ⊆ us ++ vs := by
      intro i hit
      rcases List.mem_append.mp (rest hit) with left|right
      · exact List.mem_append_left _ left
      rcases List.mem_cons.mp right with rfl|tail
      · exact (new hit).elim
      exact List.mem_append_right _ tail
    have h := ih prior inside
    simp only [List.flatMap_cons,List.flatMap_append,List.length_append] at h ⊢
    omega

private def bundle (bs : List graph.Algorithm) (i : Nat) :=
  bs[i]?.toList.flatMap (·.properties.val)

private theorem consecutive (bs : List graph.Algorithm) :
    (List.range bs.length).flatMap (bundle bs) = bs.flatMap (·.properties.val) := by
  induction bs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change bundle (a::xs) 0 ++ (List.range xs.length).flatMap (bundle xs) = _
    rw [ih]
    simp [bundle]

private theorem groups (xs : List Part) :
    (xs.filterMap (index g)).flatMap (bundle g.bodies.val) = xs.flatMap (group g) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases hit : stored g p <;> simp [index,hit,bundle,group] at ih ⊢ <;> exact ih

theorem volume {xs : List Part} (table : Table g d) (one : xs.Nodup) (inside : xs ⊆ d.nodes) :
    count g xs ≤ Usize.max := by
  have full := contained (bundle g.bodies.val) (distinct table one inside) (index_bound table inside)
  rw [consecutive,groups] at full
  exact full.trans table.space.names

theorem charge {xs : List Part} {p : Part} (table : Table g d)
    (one : (xs ++ [p]).Nodup) (inside : xs ++ [p] ⊆ d.nodes) :
    count g xs + (group g p).length ≤ Usize.max := by
  simpa [count] using volume table one inside

end RustM4.Admit.Walk
