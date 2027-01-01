import Proofs.M4.SourceSheetAnswersDetect
import Proofs.M4.SourceScheduledSettlementFacts

/-! Initial extension builds each physical summary before the two index
passes. The worksheet order needs only the root and its optional written
clause. Neither property below depends on a nonempty parameter list. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open Configured.SourceScheduledSettlement
open katlang_kernel.«structure»

variable {x y : Facts}

private def Built (g : graph.Graph) (s : scope.Scopes) (v : Vec Summary) : Prop :=
  ∀ (j : graph.Instance) y, v.val[j.val]? = some y → Summary.new g s j = .ok y

private theorem grow (g : graph.Graph) (s : scope.Scopes) :
    ∀ v, Built g s v → Returns (fun p => Built g s p.1) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v, Built g s v → Returns (fun p => Built g s p.1) (loop v))
  · frame_admissible
  · intro loop ih v h p run
    dsimp only at run
    split at run
    · obtain ⟨a,made,run⟩ := returned run
      obtain ⟨w,add,run⟩ := returned run
      refine ih w ?_ p run
      intro j y hit
      rw [appended add] at hit
      by_cases old : j.val < v.val.length
      · exact h j y (by rwa [List.getElem?_append_left old] at hit)
      have bound := (List.getElem?_eq_some_iff.mp hit).choose
      simp only [List.length_append,List.length_singleton] at bound
      have last : j.val = v.val.length := by omega
      rw [last,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero] at hit
      cases Option.some.inj hit
      have index : j = alloc.vec.Vec.len v := UScalar.eq_of_val_eq (by simpa using last)
      rwa [index]
    cases Result.ok_injective run
    exact h

private theorem enrolled (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13) :
    ∀ it x, Returns (fun y : Facts => y.summaries = x.summaries)
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
        0#usize) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 0#usize
    (motive := fun loop => ∀ it x, Returns (fun y : Facts => y.summaries = x.summaries) (loop it x))
  · frame_admissible
  intro loop ih it x y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some id =>
    have first : ¬id < 0#usize := by simp [UScalar.lt_equiv]
    obtain ⟨_,init,run⟩ := returned run
    rw [ite_eq_right first] at init
    cases Result.ok_injective init
    obtain ⟨_,step,run⟩ := returned run
    obtain ⟨_,offers,run⟩ := returned run
    exact (ih _ _ _ run).trans ((published_laid offers).summaries.trans (census_laid step).summaries)

private theorem no_rows {p : prelude.Prelude} (start : Facts.empty p = .ok x) :
    x.summaries.val = [] := List.length_eq_zero_iff.mp (Lookup.Census.Keys.fresh start).size

private theorem built {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
    (start : Facts.empty p = .ok x) (call : Facts.extend x g s = .ok y) :
    Built g s y.summaries := by
  have empty := no_rows start
  have zero : alloc.vec.Vec.len x.summaries = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  rw [Facts.extend] at call
  obtain ⟨⟨v,_,_,_,_,_,_,_,_,_⟩,rows,call⟩ := returned call
  have all := grow g s x.summaries (by simp [Built,empty]) _ rows
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [zero,ite_true] at call
  obtain ⟨_,both,call⟩ := returned call
  obtain ⟨_,top,math⟩ := returned both
  obtain ⟨_,_,call⟩ := returned call
  have same := (enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call).trans
    ((published_laid math).summaries.trans (published_laid top).summaries)
  rw [same]
  exact all

set_option maxHeartbeats 800000 in
private theorem fresh {g : graph.Graph} {s : scope.Scopes} {i : graph.Instance} {a b}
    (get : g.bodies.val[i.val]? = some a) (nil : Bundle g a.opens [])
    (run : Summary.new g s i = .ok b) :
    b.closed = true ∧ (a.kind = .Written → b.complete = true) := by
  unfold Summary.new at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,body,run⟩ := returned run
  cases Result.ok_injective (body.symm.trans ((Admit.body_iff ..).mpr get))
  obtain ⟨v,read,empty⟩ := nil
  have closed : core.slice.Slice.is_empty (alloc.vec.Vec.deref v) = .ok true := by
    simp [core.slice.Slice.is_empty,empty]
  simp only [graph.Graph.bundle_items,fetch,deref_val,read,bind_ok,closed] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,kind,run⟩ := returned run
  obtain ⟨_,inf,run⟩ := returned run
  split at run
  case isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    split at run <;> cases Result.ok_injective run <;>
      refine ⟨rfl,fun written => ?_⟩ <;> rw [written] at kind <;>
      cases Result.ok_injective kind <;> cases Result.ok_injective inf <;> rfl
  · cases Result.ok_injective run
    refine ⟨rfl,fun written => ?_⟩
    rw [written] at kind
    cases Result.ok_injective kind
    cases Result.ok_injective inf
    rfl

theorem seeded {o : Opening} (step : Facts.extend o.s.facts o.s.program o.s.scopes = .ok y) :
    Seed o y := by
  rw [o.start.fields.table] at step
  have indexed := built o.start.fields.facts step
  have size := (Lookup.Census.extended o.start.fields.facts step).size
  have index : ∀ (i : graph.Instance) a, o.l.program.bodies.val[i.val]? = some a →
      ∃ b, y.summaries.val[i.val]? = some b := by
    intro i a get
    have lt : i.val < y.summaries.val.length := by
      rw [size]
      exact (List.getElem?_eq_some_iff.mp get).1
    exact ⟨_,List.getElem?_eq_getElem lt⟩
  constructor
  · obtain ⟨a,at_⟩ := index _ _ (way o).body
    exact ⟨a,Configured.SourceAnswering.summary_iff.mpr at_,
      (fresh (way o).body (way o).opens (indexed _ _ at_)).1⟩
  intro j hit ne
  rw [o.order.1.order] at hit
  cases h : o.c with
  | none => simp [h,ne] at hit
  | some d =>
    simp [h,ne] at hit
    subst j
    obtain ⟨_,data⟩ := clause h
    obtain ⟨a,at_⟩ := index _ _ data.body
    exact ⟨a,at_,(fresh data.body data.proc.opens (indexed _ _ at_)).2 data.proc.kind⟩

end RustM4.Sheet.SourceSheetAnswers
