import Proofs.M4.FactEdits

/-! Follow the final input ordering. Spread markers set a flag,
references acquire their lowered role, and input vectors change
order within a summary. None can remove an indexed slot. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {base f t : «structure».Facts} {bound : Nat}

private theorem markers (g : graph.Graph) :
    ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound)
      (order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some a =>
      obtain ⟨p,_,run⟩ := returned run
      cases b : core.option.Option.is_some p.marker with
      | true =>
        simp only [b,ite_true] at run
        refine ih j {x with spreads := true} ?_ _ run
        exact ⟨⟨h.size,h.candidates,h.absent,h.branches,h.recovered,h.offered,h.provided,h.answers⟩,
        h.prior.declaring,h.prior.offered,h.prior.recovered,h.prior.candidates,h.prior.branches,
        h.prior.posted,h.prior.listed⟩
      | false =>
        simp only [b,Bool.false_eq_true,ite_false] at run
        exact ih j _ h _ run

private theorem declarations (g : graph.Graph) :
    ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound)
      (order.Facts.order_inputs_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some a =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,check,run⟩ := returned run
      exact ih j _ (markers g _ _ h _ check) _ run

private theorem references (g : graph.Graph) (s : scope.Scopes) :
    ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound)
      (order.Facts.order_loop it x g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some a =>
      obtain ⟨lower,_,run⟩ := returned run
      cases lower with
      | none => exact ih j _ h _ run
      | some _ =>
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        exact ih j _ (h.reference write _) _ run

theorem Kept.order {g s i} (h : Kept base f bound) (run : order.Facts.order f g s i = .ok t) :
    Kept base t bound := by
  rw [order.Facts.order] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,work,run⟩ := returned run
  have indexed := references g s _ f h x work
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact (indexed.put write _ (by rfl)).reorder run
  cases Result.ok_injective run
  exact indexed.put write _ (by rfl)

private theorem ordered (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound)
      (order.Facts.order_inputs_loop1 it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some a =>
      obtain ⟨_,check,run⟩ := returned run
      exact ih j _ (h.order check) _ run

theorem Kept.order_inputs {g s u} (h : Kept base f bound)
    (run : order.Facts.order_inputs f g s = .ok (t,u)) : Kept base t bound := by
  rw [order.Facts.order_inputs] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,work,run⟩ := returned run
  have checked := declarations g _ _ h _ work
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨y,step,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ordered g _ _ _ _ _ _ _ _ _ _ _ _ _ _ x checked t step

theorem Keys.order {g s i} (h : Keys f bound) (run : order.Facts.order f g s i = .ok t) :
    Keys t bound :=
  (h.start.order run).toKeys

theorem Keys.order_inputs {g s u} (h : Keys f bound)
    (run : order.Facts.order_inputs f g s = .ok (t,u)) : Keys t bound :=
  (h.start.order_inputs run).toKeys

end RustM4.Lookup.Census
