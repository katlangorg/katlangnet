import Proofs.M4.NativePairs
import Proofs.M4.PreludeOrigin

/-! The two namespaces use the empty pattern vector at index zero.
Keep a bound on every published body so the next allocation is fresh
for all prior entries, regardless of the order in the catalogue. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering

variable {g h t : graph.Graph} {i owner : graph.Instance} {n : Nat}
  {xs ys : List graph.Instance}

structure Roster (g : graph.Graph) (xs : List graph.Instance) : Prop where
  unique : xs.Nodup
  inside : ∀ j ∈ xs, j.val < g.bodies.val.length

theorem Roster.append (prior : Roster g xs) (new : Fresh g h ys)
    (more : g.bodies.val.length ≤ h.bodies.val.length) : Roster h (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨prior.unique,new.unique,?_⟩,?_⟩
  · intro j before k after eq
    subst k
    exact (Nat.not_lt_of_le (new.inside _ after).1) (prior.inside _ before)
  · intro j hit
    rcases List.mem_append.mp hit with left | right
    · exact (prior.inside j left).trans_le more
    · exact (new.inside j right).2

theorem Roster.insert (prior : Roster g (owner::xs)) (pos : i.val = g.bodies.val.length)
    (lt : i.val < h.bodies.val.length) : Roster h (owner::i::xs) := by
  have fresh : i ∉ owner::xs := fun hit => by have := prior.inside _ hit; omega
  obtain ⟨ne,absent⟩ := not_or.mp (mt List.mem_cons.mpr fresh)
  obtain ⟨out,tail⟩ := List.nodup_cons.mp prior.unique
  refine ⟨List.nodup_cons.mpr ⟨by simp [Ne.symm ne,out],List.nodup_cons.mpr ⟨absent,tail⟩⟩,?_⟩
  intro j hit
  simp only [List.mem_cons] at hit
  rcases hit with rfl | rfl | later
  · have := prior.inside _ (List.mem_cons_self ..)
    omega
  · exact lt
  · have := prior.inside j (List.mem_cons_of_mem _ later)
    omega

theorem transfer {α β} {old new : α → β → Prop} {items : List α} {bs : List β}
    (prior : List.Forall₂ old items bs)
    (keep : ∀ a b, b ∈ bs → old a b → new a b) : List.Forall₂ new items bs := by
  induction prior with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (keep _ _ (List.mem_cons_self ..) head)
      (ih fun _ _ mem => keep _ _ (List.mem_cons_of_mem _ mem))

theorem namespace_slot (s : Prepared g (1+n)) (blank : Reserved g)
    (call : graph.Graph.slot g (.Native .Namespace) = .ok (owner,h)) :
    owner.val = g.bodies.val.length ∧ Native h owner .Namespace [] [] := by
  obtain ⟨v,push,eq⟩ := slot g (.Native .Namespace) (by have := s.space.bodies;omega)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (push.symm.trans call))
  obtain ⟨ps,get,full⟩ := blank.signature
  refine ⟨by simp,_,ps,at_end eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,get,[],.nil,?_⟩
  generalize ps.val = ys at full ⊢
  cases full
  exact .empty

end RustM4.SourceImage.Allocation
