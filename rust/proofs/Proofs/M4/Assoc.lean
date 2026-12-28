import Proofs.M4.Index

/-! A production index as a list of rows with distinct keys. Reads are
lookups in that list, and an insertion appends a row or changes nothing. -/

namespace RustM4.Assoc

open Aeneas.Std katlang_kernel RustM2 Ownership

abbrev Rows (α : Type) := List ((Usize × Usize) × α)

structure Holds {α : Type} (t : scope.Index α) (xs : Rows α) : Prop where
  ok : Aligned t
  size : t.entries.val.length = xs.length
  keys : (xs.map Prod.fst).Nodup
  reads : ∀ a b v, Entry t a b v ↔ ((a,b),v) ∈ xs

def find {α : Type} (xs : Rows α) (a b : Usize) : Option α :=
  (xs.find? fun r => decide (r.1 = (a,b))).map Prod.snd

variable {α : Type} {t : scope.Index α} {xs : Rows α} {a b : Usize} {v : α}

theorem member (keys : (xs.map Prod.fst).Nodup) : find xs a b = some v ↔ ((a,b),v) ∈ xs := by
  induction xs with
  | nil => simp [find]
  | cons x xs ih =>
    rcases x with ⟨k,w⟩
    simp only [List.map_cons,List.nodup_cons] at keys
    specialize ih keys.2
    by_cases eq : k = (a,b)
    · subst k
      have absent : ((a,b),v) ∉ xs := fun h => keys.1 (List.mem_map.mpr ⟨_,h,rfl⟩)
      simp [find,absent,eq_comm]
    · have other : find ((k,w)::xs) a b = find xs a b := by simp [find,eq]
      rw [other,ih]
      simp only [List.mem_cons,Prod.mk.injEq]
      exact ⟨.inr,fun h => h.elim (fun e => (eq e.1.symm).elim) id⟩

theorem unseen : find xs a b = none ↔ (a,b) ∉ xs.map Prod.fst := by
  simp only [find,Option.map_eq_none_iff,List.find?_eq_none,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro h ⟨x,mem,eq⟩
    exact h x mem eq
  · intro h x mem eq
    exact h ⟨x,mem,eq⟩

theorem find_append {ys : Rows α} : find (xs ++ ys) a b = (find xs a b).or (find ys a b) := by
  simp only [find,List.find?_append]
  cases xs.find? _ <;> simp

theorem find_one {k : Usize × Usize} {w : α} :
    find [(k,w)] a b = if k = (a,b) then some w else none := by
  by_cases h : k = (a,b) <;> simp [find,h]

theorem fresh (α : Type) : ∃ t, scope.Index.new α = .ok t ∧ Holds t [] := by
  obtain ⟨t,make,ok,len,blank⟩ := empty α
  refine ⟨t,make,ok,by simp [len],by simp,?_⟩
  intro a b v
  exact ⟨fun h => (nomatch (blank a b v).mpr h),by simp⟩

theorem Holds.get (h : Holds t xs) (a b : Usize) :
    scope.Index.get t a b = .ok (find xs a b) := by
  obtain ⟨r,run,exact⟩ := indexed h.ok a b
  rw [run]
  congr 1
  apply Option.ext
  intro v
  exact (exact v).trans ((h.reads a b v).trans (member h.keys).symm)

theorem Holds.put (h : Holds t xs) (a b : Usize) (v : α) (room : xs.length < Usize.max) :
    ∃ u, scope.Index.insert t a b v = .ok ((find xs a b).isNone,u) ∧
      Holds u (if (find xs a b).isNone then xs ++ [((a,b),v)] else xs) := by
  obtain ⟨new,u,run,ok,isNew,change⟩ := insert h.ok a b v (by rw [h.size];exact room)
  have sense : new = (find xs a b).isNone := by
    rw [Bool.eq_iff_iff,isNew,Option.isNone_iff_eq_none]
    constructor
    · intro none
      cases hit : find xs a b with
      | none => rfl
      | some w => exact (none ⟨w,(h.reads a b w).mpr ((member h.keys).mp hit)⟩).elim
    · rintro none ⟨w,hit⟩
      rw [(member h.keys).mpr ((h.reads a b w).mp hit)] at none
      cases none
  subst new
  refine ⟨u,run,?_⟩
  cases hit : (find xs a b).isNone with
  | false =>
    simp only [hit,Bool.false_eq_true,↓reduceIte] at change ⊢
    subst u
    exact h
  | true =>
    simp only [hit,↓reduceIte] at change ⊢
    have none : find xs a b = Option.none := Option.isNone_iff_eq_none.mp hit
    refine ⟨ok,by simp [change.1,h.size],?_,?_⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨h.keys,by simp,?_⟩
      intro x mem y last eq
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at last
      subst y
      subst x
      exact unseen.mp none mem
    · intro i j w
      rw [change.2,h.reads,List.mem_append,List.mem_singleton]
      simp only [Prod.mk.injEq,and_assoc]

/-- A numbering of the keys below a bound limits the number of rows. -/
theorem Holds.limit (h : Holds t xs) (f : Usize × Usize → Nat) {n : Nat}
    (one : ∀ x ∈ xs, ∀ y ∈ xs, f x.1 = f y.1 → x.1 = y.1) (lt : ∀ x ∈ xs, f x.1 < n) :
    xs.length ≤ n := by
  have distinct : ((xs.map Prod.fst).map f).Nodup := by
    refine List.Nodup.map_on ?_ h.keys
    intro p hp q hq eq
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp hq
    exact one x mx y my eq
  have inside : (xs.map Prod.fst).map f ⊆ List.range n := by
    intro k mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mpr (lt x mx)
  have := distinct.length_le_of_subset inside
  simpa using this

end RustM4.Assoc
