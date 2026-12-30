import Proofs.M4.StoredMembers
import Proofs.M4.MemberKeys

/-! The first public declaration table can acquire entries only
for the body being inspected. Existing entries survive insertion,
including at capacity for a repeated key. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» RustM2

theorem insert_capacity {α : Type} {v w : Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok w) : v.val.length < Usize.max := by
  have eq : w.val = v.val ++ [x] := by
    rw [alloc.vec.Vec.push] at h
    split at h
    · cases Result.ok_injective h
      simp
    simp at h
  have bound := w.property
  rw [eq] at bound
  simp at bound
  omega

theorem entry_frame {α : Type} {t u : scope.Index α} {a b : Usize} {x : α} {fresh : Bool}
    (h : Aligned t) (run : scope.Index.insert t a b x = .ok (fresh,u)) :
    Aligned u ∧ ∀ i j y, (Entry t i j y → Entry u i j y) ∧
      (Entry u i j y → Entry t i j y ∨ i = a ∧ j = b ∧ y = x) := by
  have space : t.entries.val.length < Usize.max ∨ u = t := by
    obtain ⟨k,pack,_,_⟩ := pair a b
    obtain ⟨answer,look,_⟩ := RustM3.Names.find h.keys k
    rw [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,look,bind_ok] at run
    cases answer with
    | some id =>
      simp only [bind_ok] at run
      cases Result.ok_injective run
      exact .inr rfl
    | none =>
      obtain ⟨_,step,_⟩ := returned run
      obtain ⟨_,push,_⟩ := returned step
      exact .inl (h.size ▸ insert_capacity push)
  rcases space with room|same
  · obtain ⟨b',w,call,ok,_,rest⟩ := insert h a b x room
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans call))
    refine ⟨ok,fun i j y => ?_⟩
    cases fresh with
    | false =>
      have eq : u = t := by simpa using rest
      rw [eq]
      exact ⟨fun e => e,Or.inl⟩
    | true =>
      simp only [↓reduceIte] at rest
      exact ⟨fun e => (rest.2 i j y).mpr (.inl e),(rest.2 i j y).mp⟩
  rw [same]
  exact ⟨h,fun _ _ _ => ⟨fun e => e,Or.inl⟩⟩

namespace Census

variable {g : graph.Graph} {id : graph.Instance} {f x t : Facts}

structure Additions (g : graph.Graph) (id : graph.Instance) (f t : Facts) : Prop where
  table : Aligned t.offered
  kept : ∀ i n m, Entry f.offered i n m → Entry t.offered i n m
  read : ∀ i n m, Entry t.offered i n m →
    Entry f.offered i n m ∨ i = id ∧ LocatedMember g i n m

theorem Additions.keep (h : Additions g id f x) (eq : t.offered = x.offered) :
    Additions g id f t :=
  ⟨by rw [eq]; exact h.table,by rw [eq]; exact h.kept,by rw [eq]; exact h.read⟩

theorem Additions.still (valid : Aligned f.offered) (eq : t.offered = f.offered) :
    Additions g id f t :=
  Additions.keep (x := f) ⟨valid,fun _ _ _ e => e,fun _ _ _ => Or.inl⟩ eq

theorem Additions.step {n m fresh} (h : Additions g id f x)
    (value : LocatedMember g id n m)
    (run : scope.Index.insert x.offered id n m = .ok (fresh,t.offered)) :
    Additions g id f t := by
  obtain ⟨ok,next⟩ := entry_frame h.table run
  refine ⟨ok,fun i j y e => (next i j y).1 (h.kept i j y e),?_⟩
  intro i j y e
  rcases (next i j y).2 e with old | ⟨rfl,rfl,rfl⟩
  · exact h.read i j y old
  exact .inr ⟨rfl,value⟩

theorem Additions.published (h : Additions g id f t) (prior : Published g f) :
    Published g t := by
  refine ⟨h.table,?_⟩
  intro i n m entry
  rcases h.read i n m entry with old | ⟨_,⟨p,slot,_⟩,_⟩
  · exact prior.stored _ _ _ old
  exact ⟨p,slot⟩

end Census

end RustM4.Lookup
