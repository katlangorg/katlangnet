import Proofs.M4.SourceScheduledChecksChildren
import Proofs.M4.SourceScheduledSettlement

/-! Tables with keys from a fixed grid. Every new entry takes one pair of
the grid, so the pairs that are still free bound the entries to come. A
weight on the pairs bounds what the entries bring with them. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks

variable {α : Type} {t u : scope.Index α} {w : Nat → Nat → Nat} {m n : Nat} {a b : Usize} {x : α}

/-- One insertion into an aligned table. -/
theorem insert_any (h : Aligned t) (a b : Usize) (x : α) (room : t.entries.val.length < Usize.max) :
    scope.Index.insert t a b x ⦃ fresh u => Aligned u ∧ (fresh = false → u = t) ∧
      (fresh = true → (¬ ∃ y, Entry t a b y) ∧ u.entries.val = t.entries.val ++ [x] ∧
        ∀ i j y, Entry u i j y ↔ Entry t i j y ∨ (i = a ∧ j = b ∧ y = x)) ⦄ := by
  obtain ⟨fresh,u,run,ok,new,out⟩ := Ownership.insert h a b x room
  refine returns run ⟨ok,fun no => ?_,fun yes => ?_⟩
  · subst no
    exact out
  · subst yes
    exact ⟨new.mp rfl,out⟩

/-- Whether a table holds a pair of numbers. -/
def Taken (t : scope.Index α) (i j : Nat) : Prop :=
  ∃ a b y, a.val = i ∧ b.val = j ∧ Entry t a b y

open Classical in
/-- The weight of the pairs of a grid that a table does not hold yet. -/
noncomputable def owed (t : scope.Index α) (w : Nat → Nat → Nat) (m n : Nat) : Nat :=
  ∑ x ∈ Finset.range m ×ˢ Finset.range n, if Taken t x.1 x.2 then 0 else w x.1 x.2

theorem owed_new (none : ∀ a b y, ¬ Entry t a b y) :
    owed t w m n = ∑ x ∈ Finset.range m ×ˢ Finset.range n, w x.1 x.2 := by
  refine Finset.sum_congr rfl fun x _ => ite_eq_right ?_
  rintro ⟨a,b,y,_,_,hit⟩
  exact none a b y hit

theorem owed_insert (low : a.val < m) (low' : b.val < n) (new : ¬ ∃ y, Entry t a b y)
    (all : ∀ i j y, Entry u i j y ↔ Entry t i j y ∨ (i = a ∧ j = b ∧ y = x)) :
    owed u w m n + w a.val b.val = owed t w m n := by
  classical
  have mem : (a.val,b.val) ∈ Finset.range m ×ˢ Finset.range n := by simp [low,low']
  have free : ¬ Taken t a.val b.val := by
    rintro ⟨i,j,y,one,two,hit⟩
    cases UScalar.eq_of_val_eq one
    cases UScalar.eq_of_val_eq two
    exact new ⟨y,hit⟩
  have full : Taken u a.val b.val := ⟨a,b,x,rfl,rfl,(all a b x).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
  unfold owed
  rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase (a := (a.val,b.val)) _ _ mem]
  simp only [free,full,↓reduceIte,Nat.zero_add]
  rw [Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun y hit => ?_
  have apart := (Finset.mem_erase.mp hit).1
  have same : Taken u y.1 y.2 ↔ Taken t y.1 y.2 := by
    constructor
    · rintro ⟨i,j,z,one,two,hit⟩
      rcases (all i j z).mp hit with old | ⟨rfl,rfl,_⟩
      · exact ⟨i,j,z,one,two,old⟩
      · exact (apart (Prod.ext one.symm two.symm)).elim
    · rintro ⟨i,j,z,one,two,hit⟩
      exact ⟨i,j,z,one,two,(all i j z).mpr (.inl hit)⟩
  by_cases taken : Taken t y.1 y.2 <;> simp [same,taken]

/-- A table whose keys come from a grid. -/
structure Kept (t : scope.Index α) (m n : Nat) : Prop where
  aligned : Aligned t
  full : t.entries.val.length + owed t (fun _ _ => 1) m n = m * n

theorem Kept.size (h : Kept t m n) : t.entries.val.length ≤ m * n := by
  have := h.full
  omega

theorem kept_new (α : Type) (m n : Nat) : scope.Index.new α ⦃ t => Kept t m n ∧
    t.entries.val = [] ∧ ∀ w, owed t w m n = ∑ x ∈ Finset.range m ×ˢ Finset.range n, w x.1 x.2 ⦄ := by
  obtain ⟨t,run,ok,none,empty⟩ := Ownership.empty α
  have free : ∀ a b y, ¬ Entry t a b y := by
    intro a b y hit
    have := (empty a b y).mpr hit
    cases this
  refine returns run ⟨⟨ok,?_⟩,none,fun w => owed_new free⟩
  rw [owed_new free,none]
  simp

/-- A new pair of the grid adds one entry and pays its weight. -/
theorem Kept.insert_runs (h : Kept t m n) (x : α) (low : a.val < m) (low' : b.val < n)
    (room : m * n < Usize.max) :
    scope.Index.insert t a b x ⦃ fresh u => Kept u m n ∧ (fresh = false → u = t) ∧
      (fresh = true → u.entries.val = t.entries.val ++ [x] ∧
        ∀ w, owed u w m n + w a.val b.val = owed t w m n) ⦄ := by
  obtain ⟨⟨fresh,u⟩,run,ok,old,new⟩ := finishes (insert_any h.aligned a b x (h.size.trans_lt room))
  have full := h.full
  refine returns run ⟨⟨ok,?_⟩,old,fun yes => ?_⟩
  · cases fresh with
    | false => rw [old rfl]; exact full
    | true =>
      obtain ⟨one,two,three⟩ := new rfl
      have less := owed_insert (w := fun _ _ => 1) low low' one three
      rw [two,List.length_append,List.length_singleton]
      omega
  · obtain ⟨one,two,three⟩ := new yes
    exact ⟨two,fun w => owed_insert low low' one three⟩

end RustM4.Configured.SourceScheduledReadings
