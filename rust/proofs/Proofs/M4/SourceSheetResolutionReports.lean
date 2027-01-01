import Proofs.M4.SourceSheetResolutionSpine

/-! The selection diagnostic walks imports, then reports only the
refusals in the current range. The first operation can change the import
index, but neither operation changes the verdict on an accepted range. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {d v : reports.Reports} {g : graph.Graph} {s : scope.Scopes} {sel : signature.Selection}

structure Same (d v : reports.Reports) : Prop where
  errors : v.errors = d.errors
  refused : v.refused = d.refused

theorem Same.refl (d) : Same d d := ⟨rfl,rfl⟩

theorem Same.trans {w} (one : Same d v) (two : Same v w) : Same d w :=
  ⟨two.errors.trans one.errors,two.refused.trans one.refused⟩

private theorem note {i} (run : reports.Reports.import d .Selection g i = .ok v) : Same d v := by
  rw [reports.Reports.import] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact .refl _
  split at run
  · cases Result.ok_injective run; exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

private theorem imports {xs : List graph.Instance} {it} (rest : Rest it xs)
    (run : reports.Reports.selection_loop it d g s.levels s.order s.earlier s.start s.regions
      s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads =
        .ok v) : Same d v := by
  induction xs generalizing it d with
  | nil =>
    rw [reports.Reports.selection_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact .refl _
  | cons i xs ih =>
    obtain ⟨next,get,tail⟩ := more rest
    rw [reports.Reports.selection_loop,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨after,site⟩,step,run⟩ := returned run
    have eq : next = after := by
      split at step
      · exact congrArg Prod.fst (Result.ok_injective step)
      obtain ⟨_,_,step⟩ := returned step
      exact congrArg Prod.fst (Result.ok_injective step)
    subst after
    obtain ⟨_,emit,run⟩ := returned run
    exact (note emit).trans (ih tail run)

theorem selection (ok : Lifting.blocked sel 0#usize = false)
    (run : reports.Reports.selection d g s sel = .ok v) : Same d v := by
  simp only [reports.Reports.selection,core.slice.Slice.iter,bind_ok] at run
  obtain ⟨w,emit,run⟩ := returned run
  have quiet := imports (s := s) (xs := s.order.val) (by simp [Rest]) emit
  suffices v = w by rwa [this]
  have range : ∃ i, signature.Selection.range sel 0#usize = .ok (i,i) := by
    simp only [signature.Selection.range,fetch,bind_ok,deref_val,Lifting.blocked] at ok ⊢
    split at ok
    · rename_i _ _ _ _ h
      rw [h]
      simp at ok
      subst_vars
      exact ⟨_,rfl⟩
    next other =>
      cases h : sel.ranges.val[(0#usize : Usize).val]? with
      | none => exact ⟨_,rfl⟩
      | some o =>
        cases o with
        | none => exact ⟨_,rfl⟩
        | some a => obtain ⟨_,_,_⟩ := a; exact (other _ _ _ h).elim
  obtain ⟨i,at_⟩ := range
  simp only [reports.Reports.refusals,at_,bind_ok,uncurry_apply_pair] at run
  rw [reports.Reports.refusals_loop,ite_eq_right (lt_irrefl _)] at run
  exact (Result.ok_injective run).symm

end RustM4.Sheet.SourceSheetResolution
