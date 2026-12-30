import Proofs.M4.SourceBranchFrame

/-! The last ordering pass writes parameters, reference slots and the
spread flag. It leaves the branch summary fields in place. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {domain : graph.Graph} {f t : Facts}

theorem BranchRows.reorder {g s i} (h : BranchRows domain f)
    (run : inputs.Facts.reorder_inputs f g s i = .ok t) : BranchRows domain t := by
  rw [inputs.Facts.reorder_inputs] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,flag,run⟩ := returned run
  have eq : f = x := by
    split at flag
    · obtain ⟨_,_,flag⟩ := returned flag
      exact (Prod.mk.inj (Result.ok_injective flag)).1
    exact (Prod.mk.inj (Result.ok_injective flag)).1
  subst x
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,editAt,run⟩ := returned run
  cases Result.ok_injective run
  exact h.put editAt _ (fun ha => ha)

private theorem markers (g : graph.Graph) :
    ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y)
      (order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y) (loop it x))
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
        exact h.same rfl
      | false =>
        simp only [b,Bool.false_eq_true,ite_false] at run
        exact ih j _ h _ run

private theorem declarations (g : graph.Graph) :
    ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y)
      (order.Facts.order_inputs_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y) (loop it x))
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
    ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y)
      (order.Facts.order_loop it x g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y) (loop it x))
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

theorem BranchRows.order {g s i} (h : BranchRows domain f) (run : order.Facts.order f g s i = .ok t) :
    BranchRows domain t := by
  rw [order.Facts.order] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,work,run⟩ := returned run
  have indexed := references g s _ f h x work
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · apply BranchRows.reorder _ run
    exact indexed.put write _ (fun ha => ha)
  cases Result.ok_injective run
  exact indexed.put write _ (fun ha => ha)

private theorem ordered (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y)
      (order.Facts.order_inputs_loop1 it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, BranchRows domain x → Returns (fun y => BranchRows domain y) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some a =>
      obtain ⟨_,check,run⟩ := returned run
      exact ih j _ (h.order check) _ run

theorem BranchRows.order_inputs {g s u} (h : BranchRows domain f)
    (run : order.Facts.order_inputs f g s = .ok (t,u)) : BranchRows domain t := by
  rw [order.Facts.order_inputs] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,work,run⟩ := returned run
  have checked := declarations g _ _ h _ work
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨y,step,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ordered g _ _ _ _ _ _ _ _ _ _ _ _ _ _ x checked t step

end RustM4.SourceAdmission
