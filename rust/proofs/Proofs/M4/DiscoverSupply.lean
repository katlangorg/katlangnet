import Proofs.M4.DiscoverCost

/-! Sufficient occurrence counts for a scan. If the recorded
occurrences cover the roots and all the children exactly, consuming
one record transfers its children to the list of roots. This needs
neither a topological order nor unique node identifiers. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership

structure Record where
  head : Job
  below : List Job
  cost : Nat

def Valid (g : graph.Graph) (r : Record) :=
  ∀ k u, Compact g r.below k u → ∃ v, Compact g [r.head] (k + r.cost) v ∧ v ≤ u + 1

def Balance (rs : List Record) (xs : List Job) :=
  (rs.map Record.head).Perm (xs ++ rs.flatMap Record.below)

variable {g : graph.Graph} {xs : List Job} {rs : List Record}

theorem finite (rules : ∀ r ∈ rs, Valid g r) (balance : Balance rs xs) :
    ∃ k u, Compact g xs k u ∧ k ≤ (rs.map Record.cost).sum ∧ u ≤ rs.length := by
  classical
  generalize eq : rs.length = size
  induction size using Nat.strongRecOn generalizing rs xs with
  | ind size ih =>
    cases xs with
    | nil => exact ⟨_,_,.empty,Nat.zero_le _,Nat.zero_le _⟩
    | cons j xs =>
      unfold Balance at balance
      rw [List.cons_append] at balance
      have present := balance.symm.subset (List.mem_cons_self ..)
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp present
      let tail := rs.erase r
      have same : rs.Perm (r :: tail) := List.perm_cons_erase mem
      have count := same.length_eq
      rw [List.length_cons] at count
      have update : (rs.flatMap Record.below).Perm ((r :: tail).flatMap Record.below) :=
        same.flatMap (fun _ _ => .refl _)
      have pending := (same.map Record.head).symm.trans
        (balance.trans ((update.append_left xs).cons r.head))
      rw [List.map_cons,List.flatMap_cons,← List.append_assoc] at pending
      have later : Balance tail (r.below ++ xs) :=
        pending.cons_inv.trans (List.perm_append_comm.append_right _)
      have ok : ∀ a ∈ tail, Valid g a :=
        fun a seen => rules a (same.symm.subset (.tail _ seen))
      obtain ⟨k,u,tree,limit,slots⟩ := ih tail.length (by omega) ok later rfl
      obtain ⟨a,b,c,d,lower,others,spent,share⟩ := tree.split
      have total := (same.map Record.cost).sum_eq
      rw [List.map_cons,List.sum_cons] at total
      obtain ⟨_,one,space⟩ := rules r mem a c lower
      exact ⟨_,_,one.append others,by omega,by omega⟩

end RustM4.SourceImage.Discovery
