import Proofs.M4.FactEdits

/-! A direct path may record a target and a wait site. Both writes
and a later failure update use the same summary array. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {base f t : «structure».Facts} {bound : Nat}

private theorem row {g s i n c b r} (h : Kept base f bound)
    (run : opens.Facts.direct_row f g s i n c = .ok (r,t,b)) : Kept base t bound := by
  rw [opens.Facts.direct_row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨e,_,run⟩ := returned run
  cases eq : e.term <;> simp only [eq] at run <;> try (cases Result.ok_injective run; exact h)
  · obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨⟨pending,_⟩,_,run⟩ := returned run
      cases pending
      case true => cases Result.ok_injective run; exact h
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      exact h
    | some d =>
      cases d with
      | Parameter => cases Result.ok_injective run; exact h
      | Property =>
        dsimp only at run
        split at run
        · cases Result.ok_injective run; exact h
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,target,run⟩ := returned run
        obtain ⟨⟨_,_⟩,wait,run⟩ := returned run
        cases Result.ok_injective run
        exact (h.put target _ (by rfl)).put wait _ (by rfl)
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,target,run⟩ := returned run
    obtain ⟨⟨_,_⟩,wait,run⟩ := returned run
    cases Result.ok_injective run
    exact (h.put target _ (by rfl)).put wait _ (by rfl)

theorem Kept.direct {g s i c b} (h : Kept base f bound)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,b)) : Kept base t bound := by
  rw [opens.Facts.direct_namespace] at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  cases eq : a.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; exact h
  case some =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨x,_,_⟩,get,run⟩ := returned run
    have current : Kept base x bound := by
      split at get
      · cases Result.ok_injective get; exact h
      split at get
      · cases Result.ok_injective get; exact h
      split at get
      · obtain ⟨_,_,get⟩ := returned get
        split at get
        · obtain ⟨⟨_,_,_⟩,look,get⟩ := returned get
          cases Result.ok_injective get
          exact row h look
        cases Result.ok_injective get; exact h
      cases Result.ok_injective get; exact h
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact current
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨y,step,run⟩ := returned run
    have recorded : Kept base y bound := by
      split at step
      · obtain ⟨_,_,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        obtain ⟨⟨_,_⟩,write,step⟩ := returned step
        cases Result.ok_injective step
        exact current.put write _ (by rfl)
      cases Result.ok_injective step; exact current
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact recorded.put write _ (by rfl)

theorem Keys.direct {g s i c b} (h : Keys f bound)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,b)) : Keys t bound :=
  (h.start.direct run).toKeys

end RustM4.Lookup.Census
