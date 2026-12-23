import Relations.Observation
import Proofs.Composition

/-!
The integration theorem is about the borrowed-slice entry, not an
independent invocation of a plan. The only array argument is the supply.
-/

namespace RustM2

open Aeneas.Std
open katlang_kernel
open RustBinder

@[simp] theorem deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _

theorem readAt {α : Type} (s : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i =
      .ok s.val[i.val]? := by
  rfl

theorem readRange {α : Type} (s : Slice α) {lo hi : Usize}
    (ordered : lo.val ≤ hi.val) (bound : hi.val ≤ s.val.length) :
    ∃ t, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨lo,hi⟩ =
        .ok (some t) ∧ t.val = (s.val.drop lo.val).take (hi.val - lo.val) := by
  change ∃ t, core.slice.index.SliceIndexRangeUsizeSlice.get ⟨lo,hi⟩ s = .ok (some t) ∧ _
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  split
  · exact ⟨_,rfl,Slice.from_val _ _⟩
  · rename_i h
    exact False.elim (h ⟨ordered,bound⟩)

theorem invalid_layout : InvalidLayout := by
  intro head ps cells site level tags invalid
  have gate := plan_checked (alloc.vec.Vec.deref head.tags) ps (by simpa only [deref_val] using tags) cells.len .Ordinary
  rw [ite_eq_right invalid] at gate
  simp only [evaluation.enter, gate, bind_ok]

private theorem at_index {α : Type} (ps : List KatLang.NeedPattern) (xs : List α)
    (i : Usize) (bound : i.val < ps.length) {src : binder.Source}
    (located : Located ps xs.length i.val src) :
    (KatLang.needLevelSources ps xs)[i.val]? = some (readSource xs src) := by
  rw [source_agrees xs located]
  simp [KatLang.needLevelSources,bound]

theorem supply_binding : SupplyBinding := by
  intro head ps cells site level tags valid body
  refine ⟨by simp, ?_⟩
  obtain ⟨decision, gate, h⟩ :=
    plan_valid (alloc.vec.Vec.deref head.tags) ps (by simpa only [deref_val] using tags) valid cells.len .Ordinary
  rw [Slice.len_val] at h
  unfold Decides at h
  split
  next accepted =>
    rw [ite_eq_left accepted] at h
    obtain ⟨plan, rfl, spec⟩ := h
    cases hb : head.body with
    | Constant v =>
      cases v <;> simp [evaluation.enter,gate,hb,evaluation.literal]
    | Parameter i =>
      have hi := body i hb
      obtain ⟨src, lookup, located⟩ := source_at spec cells.property i hi
      have agree := at_index ps cells.val i hi located
      cases src with
      | Cell j =>
        have hj := located.1
        rw [readSource, List.getElem?_eq_getElem hj] at agree
        refine ⟨.One cells.val[j.val], ?_, ?_⟩
        · simp only [evaluation.enter,gate,hb,lookup,readAt, List.getElem?_eq_getElem hj,bind_ok]
        · exact ⟨_,agree,rfl⟩
      | Collector lo hi' =>
        obtain ⟨slice, get, eq⟩ := readRange cells located.2.2.2.1 located.2.2.2.2
        refine ⟨.Many slice, ?_, ?_⟩
        · simp only [evaluation.enter,gate,hb,lookup,get,bind_ok]
        · exact ⟨_,agree,eq⟩
  next rejected =>
    rw [ite_eq_right rejected] at h
    obtain ⟨lo,count,rfl,hlo,hcount⟩ := h
    exact ⟨⟨lo,count,site,level⟩,by simp only [evaluation.enter,gate,bind_ok],hlo,hcount,rfl,rfl⟩

end RustM2
