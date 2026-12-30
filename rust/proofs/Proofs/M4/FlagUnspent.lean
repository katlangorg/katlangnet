import Proofs.M4.FlagRoutes

/-! A reader list is billed until the first time its key is reached.
Removing a list from the bill pays for pushing all its readers.
Repeated visits to the key never spend that list again. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

def price (c : Clause) (i : Nat) : Nat := (c.uses.val[i]?.map width).getD 0

def Unspent (c : Clause) (ids : List Nat) :=
  ∀ a b k, Entry c.readers a b k → ¬Entry c.reached a b () → k.val ∈ ids

variable {c : Clause} {ids : List Nat} {a b k : Usize} {u : scope.Index Unit}

theorem all_lists (c : Clause) :
    total (price c) (List.range c.uses.val.length) = total width c.uses.val := by
  unfold total
  congr 1
  apply List.ext_getElem
  · simp
  intro j hj _
  have low : j < c.uses.val.length := by simpa using hj
  simp [price,List.getElem?_eq_getElem low]

theorem Unspent.extend (old : Unspent c ids)
    (keep : ∀ i j, Entry c.reached i j () → Entry u i j ()) :
    Unspent {c with reached := u} ids :=
  fun i j l read clear => old i j l read (fun found => clear (keep i j found))

theorem Unspent.spend (old : Unspent c ids) (lookup : Readers c.readers c.uses)
    (key : Entry c.readers a b k) (fresh : ¬Entry c.reached a b ())
    (keep : ∀ i j, Entry c.reached i j () → Entry u i j ())
    (now : Entry u a b ()) {xs : Vec graph.Node} (read : c.uses.val[k.val]? = some xs) :
    ∃ rest, Unspent {c with reached := u} rest ∧
      total (price c) ids = xs.val.length + total (price c) rest := by
  obtain ⟨left,right,splitAt⟩ := List.append_of_mem (old a b k key fresh)
  refine ⟨left ++ right,?_,?_⟩
  · intro i j l hit clear
    have ne : l.val ≠ k.val := by
      intro eq
      cases UScalar.eq_of_val_eq eq
      obtain ⟨rfl,rfl⟩ := lookup.unique i j a b _ hit key
      exact clear now
    have mem := old i j l hit (fun found => clear (keep i j found))
    simpa [splitAt,ne] using mem
  rw [splitAt]
  have cost : price c k.val = xs.val.length := by simp [price,read,width]
  simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons,cost]
  omega

end RustM4.FixedMiss
