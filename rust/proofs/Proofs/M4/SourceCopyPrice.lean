import Proofs.M4.SourceCopyCredit

/-! Price a finite list of expression occurrences. A catalog supplies
one address for each root and each child in the scan, and may also
contain unused addresses. Consuming a root puts its children on the
list. Equal handles get the same price even if they occur twice. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel

variable {xs ys : List graph.Node} {children : graph.Node → List graph.Node}

structure Prices (children : graph.Node → List graph.Node)
    (xs ys : List graph.Node) (price : graph.Node → Nat) (seen : List graph.Node) : Prop where
  roots : xs ⊆ seen
  used : seen ⊆ ys
  valid : ∀ i ∈ seen, children i ⊆ seen ∧ price i = ((children i).map price).sum + 1
  bound : (xs.map price).sum ≤ ys.length

private theorem prices {extra : List graph.Node}
    (balance : ys.Perm ((xs ++ ys.flatMap children) ++ extra)) :
    ∃ price seen, Prices children xs ys price seen := by
  generalize size : ys.length = n
  induction n using Nat.strongRecOn generalizing ys xs with
  | ind n ih =>
    cases xs with
    | nil =>
      exact ⟨fun _ => 0,[],List.nil_subset _,List.nil_subset _,by simp,by simp⟩
    | cons i xs =>
      rw [List.cons_append,List.cons_append] at balance
      have inside := balance.symm.subset (List.mem_cons_self ..)
      let rest := ys.erase i
      have split : ys.Perm (i :: rest) := List.perm_cons_erase inside
      have len := split.length_eq
      rw [List.length_cons] at len
      have change : (ys.flatMap children).Perm ((i :: rest).flatMap children) :=
        split.flatMap (fun _ _ => .refl _)
      have pending := (split.symm.trans balance).cons_inv.trans
        ((change.append_left xs).append_right extra)
      rw [List.flatMap_cons,←List.append_assoc] at pending
      obtain ⟨f,seen,prior⟩ :=
        ih rest.length (by omega) pending rfl
      have left : xs ⊆ seen := fun {_} h => prior.roots (List.mem_append_left _ h)
      have right : children i ⊆ seen := fun {_} h => prior.roots (List.mem_append_right _ h)
      let amount := ((children i).map f).sum + 1
      let g := fun j => if j = i then amount else f j
      have same : ∀ j ∈ seen, g j = f j := by
        intro j m
        by_cases eq : j = i
        · subst j
          exact (ite_eq_left rfl).trans (prior.valid i m).2.symm
        exact ite_eq_right eq
      have keep : ∀ zs : List graph.Node, zs ⊆ seen → zs.map g = zs.map f :=
        fun _ sub => List.map_congr_left (fun j m => same j (sub m))
      refine ⟨g,i :: seen,?_,?_,?_,?_⟩
      · exact List.cons_subset_cons i left
      · exact fun {_} hit => split.symm.subset (List.cons_subset_cons i prior.used hit)
      · intro j hit
        rcases List.mem_cons.mp hit with rfl | m
        · exact ⟨fun {_} h => List.mem_cons_of_mem _ (right h),by rw [keep _ right]; exact ite_eq_left rfl⟩
        obtain ⟨sub,eq⟩ := prior.valid j m
        exact ⟨fun {_} h => List.mem_cons_of_mem _ (sub h),by rw [keep _ sub,same j m,eq]⟩
      have lower := prior.bound
      rw [List.map_append,List.sum_append] at lower
      rw [List.map_cons,List.sum_cons,keep _ left,show g i = amount from ite_eq_left rfl]
      unfold amount
      omega

theorem price_rows (supply : (xs ++ ys.flatMap children).Subperm ys) :
    ∃ price seen, Prices children xs ys price seen := by
  obtain ⟨_,order,part⟩ := supply
  obtain ⟨_,split⟩ := part.exists_perm_append
  exact prices (split.trans (order.append_right _))

end RustM4.Clauses.CopyWalk
