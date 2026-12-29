import Proofs.M4.FamilyContents

/-! The table order is the list of groups that must be completed.
Interning a spelling and marking a property leave it unchanged. Only a
new family adds to the order, in exactly one pending scope. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

variable {t : Units} {a b : raw.Tree} {ts us : Directory}
  {xs : List Action} {x : Action} {s u : Stack} {ids : List Nat}

structure Transfer (ts us : Directory) : Prop where
  size : ts.length ≤ us.length
  slots : SortedSlots ts → SortedSlots us
  same : ∀ i, order us i = order ts i

theorem Transfer.refl (ts) : Transfer ts ts := ⟨le_rfl,id,fun _ => rfl⟩

theorem Transfer.trans {vs} (ab : Transfer ts us) (bc : Transfer us vs) :
    Transfer ts vs :=
  ⟨ab.size.trans bc.size,bc.slots ∘ ab.slots,fun i => (bc.same i).trans (ab.same i)⟩

theorem Transfer.move (up : Transfer ts us) (ok : Account t a ts xs) : Account t a us xs := by
  refine ⟨up.slots ok.slots,ok.tasks.lift up.size (fun i _ m => by rw [up.same i];exact m),?_⟩
  have eq : order us = order ts := funext up.same
  rw [active,eq]
  exact ok.written

theorem State.tables (ok : State t a ts s) (up : Transfer ts us) : State t a us s := by
  obtain ⟨_,m,h⟩ := ok
  exact ⟨_,m,up.move h⟩

theorem Before.tables (ok : Before t a ts s x) (up : Transfer ts us) : Before t a us s x := by
  obtain ⟨_,m,h⟩ := ok
  exact ⟨_,m,up.move h⟩

structure Insert (ts us : Directory) (i j : Nat) : Prop where
  size : ts.length ≤ us.length
  slots : SortedSlots ts → SortedSlots us
  add : order us i = order ts i ++ [j]
  same : ∀ k, i ≠ k → order us k = order ts k

private theorem equalOn {i j} (up : Insert ts us i j) (free : i ∉ ids) :
    ids.flatMap (order us) = ids.flatMap (order ts) := by
  induction ids with
  | nil => rfl
  | cons h l ih =>
    simp only [List.mem_cons,not_or] at free
    rw [List.flatMap_cons,List.flatMap_cons,up.same _ free.1,ih free.2]

variable {i j : Nat}

theorem Insert.preserve (up : Insert ts us i j) (k) : ∀ id ∈ order ts k, id ∈ order us k := by
  by_cases eq : i = k
  · subst k
    rw [up.add]
    exact fun _ h => List.mem_append_left _ h
  rw [up.same _ eq]
  exact fun _ h => h

theorem Insert.permute (up : Insert ts us i j) (distinct : ids.Nodup) (has : i ∈ ids) :
    (ids.flatMap (order us)).Perm (j :: ids.flatMap (order ts)) := by
  induction ids with
  | nil => cases has
  | cons k ks ih =>
    obtain ⟨first,tail⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,List.flatMap_cons]
    rcases List.mem_cons.mp has with rfl | later
    · have eq : ks.flatMap (order us) = ks.flatMap (order ts) := equalOn up first
      rw [up.add,eq,List.append_assoc,List.singleton_append]
      exact shift _ _ _
    have ne : i ≠ k := fun h => first (h ▸ later)
    rw [up.same _ ne]
    exact ((ih tail later).append_left _).trans (shift _ _ _)

theorem Insert.reserve (up : Insert ts us i j) (own : i ∈ levels xs)
    (ok : Account t a ts xs) (fresh : Contents t b (j :: active ts xs)) :
    Account t b us xs ∧ j ∈ active us xs := by
  have perm := up.permute ok.tasks.indices.1 own
  exact ⟨⟨up.slots ok.slots,ok.tasks.lift up.size up.preserve,fresh.reorder perm⟩,
    perm.mem_iff.mpr (.head _)⟩

end RustM4.ParserRoom.Registry
