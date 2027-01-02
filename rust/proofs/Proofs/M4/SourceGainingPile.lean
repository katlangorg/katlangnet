import Generated.KatlangKernel
import Proofs.M4.SourceScheduledReportsPile

/-! The steps of the detection walk that only put work aside. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {s : scope.Scopes} {i : graph.Instance}

private theorem enter_loop (list : Slice scope.Inner) : ∀ (n : Nat) (i : Usize)
    (k : katlang_kernel.reports.detection.State) (xs : List reports.detection.Step), i.val = n →
      n ≤ list.val.length → RustM4.Stack k.work xs → xs.length + n ≤ Usize.max →
      katlang_kernel.reports.detection.State.enter_loop k list i ⦃ z => z = {k with work := z.work} ∧
        RustM4.Stack z.work ((list.val.take n).map .Enter ++ xs) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i k xs zero low stack room
    rw [katlang_kernel.reports.detection.State.enter_loop.eq_def]
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this,ite_false]
    exact returns rfl ⟨rfl,by simpa using stack⟩
  | succ n ih =>
    intro i k xs size low stack room
    rw [katlang_kernel.reports.detection.State.enter_loop.eq_def]
    have : i > 0#usize := by scalar_tac
    have next := lowered i
    rw [size,Nat.add_sub_cancel] at next
    obtain ⟨x,read⟩ : ∃ x, list.val[n]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    simp only [this,ite_true,lift,bind_ok,fetch,next,read]
    refine via _ (stacked stack (.Enter x) (by omega)) (fun y pile => ?_)
    obtain ⟨z,run,same,pile⟩ := finishes (ih _ {k with work := y} _ next (by omega) pile
      (by simp; omega))
    refine returns run ⟨same,?_⟩
    have split : list.val.take (n+1) = list.val.take n ++ [x] := by
      rw [List.take_add_one,read]; rfl
    rw [split]
    simpa using pile

theorem entering_runs (list : alloc.vec.Vec scope.Inner) {k : katlang_kernel.reports.detection.State}
    {xs : List reports.detection.Step} (stack : RustM4.Stack k.work xs)
    (room : xs.length + list.val.length ≤ Usize.max) :
    katlang_kernel.reports.detection.State.enter k (alloc.vec.Vec.deref list) ⦃ z => z = {k with work := z.work} ∧
      RustM4.Stack z.work (list.val.map .Enter ++ xs) ⦄ := by
  unfold katlang_kernel.reports.detection.State.enter
  have := enter_loop (alloc.vec.Vec.deref list) list.val.length
    (Slice.len (alloc.vec.Vec.deref list)) k xs (by simp) (by simp) stack room
  simpa using this

private theorem nodes_loop (rows : alloc.vec.Vec scope.Row) (own : Bool) : ∀ (n : Nat) (i : Usize)
    (k : katlang_kernel.reports.detection.State) (xs : List reports.detection.Step), i.val = n →
      n ≤ rows.val.length → RustM4.Stack k.work xs →
        xs.length + ((rows.val.take n).filter fun r => assigned r = own).length ≤ Usize.max →
      katlang_kernel.reports.detection.State.nodes_loop k own rows i ⦃ z => z = {k with work := z.work} ∧
        RustM4.Stack z.work ((((rows.val.take n).filter fun r => assigned r = own).map
          fun r => .Visit r.value) ++ xs) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i k xs zero low stack room
    rw [katlang_kernel.reports.detection.State.nodes_loop.eq_def]
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this,ite_false]
    exact returns rfl ⟨rfl,by simpa using stack⟩
  | succ n ih =>
    intro i k xs size low stack room
    rw [katlang_kernel.reports.detection.State.nodes_loop.eq_def]
    have : i > 0#usize := by scalar_tac
    have next := lowered i
    rw [size,Nat.add_sub_cancel] at next
    obtain ⟨x,read⟩ : ∃ x, rows.val[n]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have split : rows.val.take (n+1) = rows.val.take n ++ [x] := by
      rw [List.take_add_one,read]; rfl
    simp only [this,ite_true,lift,bind_ok,fetch,deref_val,next,read]
    refine via (fun b => b = assigned x) ?_ (fun b same => ?_)
    · unfold assigned
      cases x.position <;> exact returns rfl rfl
    subst same
    rw [split,List.filter_append,List.length_append] at room
    rw [split,List.filter_append]
    split
    · next hit =>
      simp only [hit,decide_true,List.filter_cons_of_pos,List.filter_nil,List.length_singleton] at room
      refine via _ (stacked stack (.Visit x.value) (by omega)) (fun y pile => ?_)
      obtain ⟨z,run,same,pile⟩ := finishes (ih _ {k with work := y} _ next (by omega) pile
        (by simp; omega))
      refine returns run ⟨same,?_⟩
      simpa [hit] using pile
    · next miss =>
      obtain ⟨z,run,same,pile⟩ := finishes (ih _ k _ next (by omega) stack (by omega))
      refine returns run ⟨same,?_⟩
      simpa [miss] using pile

/-- The rows of one kind, in their order. -/
theorem nodes_runs {l : scope.Level} (read : s.levels.val[i.val]? = some l) (own : Bool)
    {k : katlang_kernel.reports.detection.State} {xs : List reports.detection.Step}
    (stack : RustM4.Stack k.work xs) (room : xs.length +
      (l.written.val.filter fun r => assigned r = own).length ≤ Usize.max) :
    katlang_kernel.reports.detection.State.nodes k s i own ⦃ z => z = {k with work := z.work} ∧
      RustM4.Stack z.work (((l.written.val.filter fun r => assigned r = own).map
        fun r => .Visit r.value) ++ xs) ⦄ := by
  unfold katlang_kernel.reports.detection.State.nodes
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  have := nodes_loop l.written own l.written.val.length (alloc.vec.Vec.len l.written) k xs (by simp)
    le_rfl stack (by simpa using room)
  simpa using this

end RustM4.Configured.SourceGaining
