import Proofs.M4.HostChaseRoom

/-! Publishing a successful trail retains every earlier place and
registers all its locations under their exact context numbers. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Ownership

variable {c d : Chains} {ls : List Location} {seen places spare : List Place}

theorem published {it : Iter Location} (tail : Rest it ls)
    (aligned : Aligned c.known) (room : c.known.entries.val.length + ls.length ≤ Usize.max)
    (call : admission.aliases.Chains.chase_loop1 it c = .ok d) :
    d.slots = c.slots ∧ ∀ i k, Entry c.known i k () ∨
      (∃ l ∈ ls, l.id = i ∧ l.context = k) → Entry d.known i k () := by
  induction ls generalizing it c with
  | nil =>
    rw [admission.aliases.Chains.chase_loop1,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨rfl,fun _ _ h => by simpa using h⟩
  | cons l ls ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at room
    obtain ⟨b,t,put,held,novel,more⟩ := insert aligned l.id l.context () (by omega)
    rw [admission.aliases.Chains.chase_loop1,get,bind_ok,uncurry_apply_pair] at call
    simp only [put,bind_ok,uncurry_apply_pair] at call
    have length : t.entries.val.length + ls.length ≤ Usize.max := by
      split at more
      · rw [more.1,List.length_append,List.length_singleton]
        omega
      rw [more]
      omega
    obtain ⟨same,add⟩ := ih (c := {c with known := t}) rest held length call
    refine ⟨same,?_⟩
    intro i k evidence
    apply add
    have keep : Entry c.known i k () → Entry t i k () := by
      split at more
      · exact fun h => (more.2 _ _ _).mpr (.inl h)
      rw [more]
      exact id
    rcases evidence with hit|⟨a,mem,rfl,rfl⟩
    · exact .inl (keep hit)
    rcases List.mem_cons.mp mem with rfl|old
    · left
      split at more
      · exact (more.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)
      next no =>
        by_contra absent
        exact no (novel.mpr (by rintro ⟨_,hit⟩; exact absent (keep hit)))
    exact .inr ⟨_,old,rfl,rfl⟩

theorem LeftToVisit.publish {it : Iter Location} (prior : LeftToVisit c places seen spare)
    (pairs : Pairs c.slots.val ls seen) (tail : Rest it ls)
    (aligned : Aligned c.known) (room : c.known.entries.val.length + ls.length ≤ Usize.max)
    (call : admission.aliases.Chains.chase_loop1 it c = .ok d) :
    LeftToVisit d places [] spare := by
  obtain ⟨same,posted⟩ := published tail aligned room call
  intro x mem
  rcases prior x mem with ⟨r,code,hit⟩|onPath|left
  · exact .inl ⟨r,by rw [same]; exact code,posted _ _ (.inl hit)⟩
  · obtain ⟨l,inl,eq,code⟩ := pairs.forth onPath
    exact .inl ⟨l.context,by rw [same]; exact code,posted _ _ (.inr ⟨l,inl,eq,rfl⟩)⟩
  exact .inr (.inr left)

end RustM4.HostRules.Allowance
