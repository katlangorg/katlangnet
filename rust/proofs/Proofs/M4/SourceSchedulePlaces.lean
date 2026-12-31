import Proofs.M4.RegionWrite

/-! Addresses in the physical region store always denote readable
lists. The default row exists before any child has been visited.
Repeated writes keep their previous row. -/

namespace RustM4.Configured.Schedule.Collection

open Aeneas.Std katlang_kernel Structural Ownership HostRules HostRules.Regions

variable {r t : Store} {k : Usize}

structure Places (r : Store) : Prop where
  ok : Aligned r.places
  zero : 0 < r.lists.val.length
  valid : ∀ i j k, Entry r.places i j k → k.val < r.lists.val.length

theorem Places.read (valid : Places r) (p : Part) :
    ∃ k ns, ReadsAt r p k ns := by
  obtain ⟨o,_,spec⟩ := indexed valid.ok (address p).1 (address p).2
  have bound : (o.getD 0#usize).val < r.lists.val.length := by
    cases o with
    | none => exact valid.zero
    | some j => exact valid.valid _ _ _ ((spec j).mp rfl)
  exact ⟨_,_,⟨o,spec,rfl⟩,_,List.getElem?_eq_getElem bound,rfl⟩

structure Pick (r : Store) (k : Usize) (t : Store) : Prop where
  store : Places t
  bound : k.val < t.lists.val.length
  same : t.places = r.places
  growth : t.lists.val.length ≤ r.lists.val.length + 1

theorem Places.idle (old : Places r) : Pick r 0#usize r :=
  ⟨old,old.zero,rfl,Nat.le_succ _⟩

theorem Pick.write (pick : Pick r k t) (p : Part) (w : Meter)
    (room : r.places.entries.val.length < Usize.max) :
    ∃ a, save p t w k = .ok (a,w) ∧ Places a ∧
      a.places.entries.val.length ≤ r.places.entries.val.length + 1 ∧
      a.lists.val.length ≤ r.lists.val.length + 1 := by
  by_cases zero : k = 0#usize
  · exact ⟨t,by simp [save,zero],pick.store,by simp [pick.same],pick.growth⟩
  obtain ⟨fresh,u,put,held,_,more⟩ := Ownership.insert pick.store.ok
    (address p).1 (address p).2 k (by rwa [pick.same])
  refine ⟨{t with places := u},?_,?_,?_,pick.growth⟩
  · cases pair : address p with
    | mk a b =>
      rw [pair] at put
      simp [save,zero,key,pair,put]
  · refine ⟨held,pick.store.zero,?_⟩
    cases fresh
    · change u = t.places at more
      subst u
      exact pick.store.valid
    simp only [↓reduceIte] at more
    intro i j y hit
    rcases (more.2 i j y).mp hit with old | ⟨_,_,rfl⟩
    · exact pick.store.valid i j y old
    exact pick.bound
  · cases fresh
    · change u = t.places at more
      simp [more,pick.same]
    simp only [↓reduceIte] at more
    simp [more.1,pick.same]

end RustM4.Configured.Schedule.Collection
