import Proofs.M4.SourceSheetAnswersDetect

/-! Follow the primary layer after the guard supplied by the two scratch
layers. The root has no opens, so its projected references reach detection
unchanged. On subsequent steps only completion needs to be preserved. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open Configured.SourceAnswering (summary_iff calm_row calm_transport)
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Lookup.Census SourceAdmission.BranchFacts

variable {o : Opening} {s u : scope.Scopes} {f t : Facts} {c z : Changes} {i j : Usize}

private theorem Done.references (h : Done j f) (step : References f t) : Done j t := by
  unfold Done
  rw [reference_summaries step]
  exact h

private theorem Done.projected {g s c d} (h : Done j f)
    (run : queries.Facts.project f g s i c = .ok (t,d)) : Done j t := by
  unfold Done
  rw [SourceAdmission.BranchFacts.project run]
  exact h

/-- Provider scanning records reference paths and may append keys to the
offer index. The subsequent summary edit uses the actual returned owner. -/
private theorem providerScan (j : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
    (owner : graph.Instance) : ∀ it x c ps seen closed, Done j x →
      Returns (fun p => Done j p.1) (opens.Facts.providers_loop it x g s owner c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, Done j x →
      Returns (fun p => Done j p.1) (loop it x c ps seen closed))
  · frame_admissible
  intro loop ih it x c ps seen closed h out run
  dsimp only at run
  obtain ⟨⟨node,next⟩,_,run⟩ := returned run
  cases node
  · cases Result.ok_injective run
    exact h
  obtain ⟨⟨answer,y,_⟩,target,run⟩ := returned run
  have recorded := h.references (path_record target)
  cases answer <;> try exact ih next y _ _ _ _ recorded out run
  obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
  cases fresh
  · exact ih next y _ _ _ _ recorded out run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,keys⟩,_,run⟩ := returned run
  exact ih next {y with offers := {y.offers with provided := keys}} _ _ _ _ recorded out run

private theorem Done.providers {g s c d} (h : Done j f)
    (run : opens.Facts.providers f g s i c = .ok (t,d)) : Done j t := by
  unfold opens.Facts.providers at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,id,c',ps,closed⟩,scan,run⟩ := returned run
  have scanned : Done j x := providerScan j g s i _ f c _ _ _ h (x,id,c',ps,closed) scan
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact scanned.revise write _ (fun _ => rfl)

private theorem Done.direct {g s c d} (h : Done j f)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,d)) : Done j t := by
  unfold opens.Facts.direct_namespace at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  cases row : a.row <;> simp only [row] at run
  case none => cases Result.ok_injective run; exact h
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨x,_,_⟩,select,run⟩ := returned run
  have path : Done j x := by
    split at select
    · cases Result.ok_injective select; exact h
    split at select
    · cases Result.ok_injective select; exact h
    split at select
    · obtain ⟨_,_,select⟩ := returned select
      split at select
      · obtain ⟨⟨_,_,_⟩,traced,select⟩ := returned select
        cases Result.ok_injective select
        exact h.calm (calm_row traced)
      cases Result.ok_injective select; exact h
    cases Result.ok_injective select; exact h
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact path
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨y,miss,run⟩ := returned run
  have marked : Done j y := by
    split at miss
    · obtain ⟨_,_,miss⟩ := returned miss
      obtain ⟨_,_,miss⟩ := returned miss
      obtain ⟨⟨_,_⟩,write,miss⟩ := returned miss
      cases Result.ok_injective miss
      exact path.revise write _ (fun _ => rfl)
    cases Result.ok_injective miss
    exact path
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact marked.revise write _ (fun _ => rfl)

private theorem first {a back x y d e}
    (seed : Seed o f) (edit : Facts.edit f 0#usize = .ok (a,back))
    (gate : Gate)
    (proj : queries.Facts.project (back {a with guard := gate}) o.s.program s 0#usize d = .ok (x,e))
    (list : opens.Facts.providers x o.s.program s 0#usize e = .ok (y,c)) :
    Seed o y ∧ queries.Facts.project (back {a with guard := gate}) o.s.program s 0#usize d =
      .ok (y,c) := by
  obtain ⟨prior,eq⟩ := edited edit {a with guard := gate}
  obtain ⟨b,read,closed⟩ := seed.1
  cases Option.some.inj (prior.symm.trans (summary_iff.mp read))
  have get : Facts.summary x 0#usize = .ok {a with guard := gate} := by
    apply summary_iff.mpr
    rw [SourceAdmission.BranchFacts.project proj,eq]
    simp only [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp prior).1]
  simp only [opens.Facts.providers,get,bind_ok,closed,↓reduceIte] at list
  cases Result.ok_injective list
  refine ⟨⟨⟨_,get,closed⟩,?_⟩,proj⟩
  intro j hit ne
  exact ((seed.2 j hit ne).revise edit {a with guard := gate} (fun _ => rfl)).projected proj

set_option maxHeartbeats 1500000 in
theorem stepped (o : Opening) (s : scope.Scopes) (l : Layers) (c : Changes)
    (i : graph.Instance) (same : Same o s) (h : Full o f ∨ i = 0#usize ∧ Seed o f) :
    Returns (fun p => Same o p.2.1 ∧ Full o p.2.2.1) (Layers.step l o.s.program s f i c) := by
  unfold Layers.step
  iterate 17 (refine Ownership.Deferred.observe ?_; port_arg)
  refine Ownership.Deferred.observe ?_
  intro gate out run
  obtain ⟨⟨old,_⟩,guard,run⟩ := returned run
  obtain ⟨⟨_,_⟩,proj,run⟩ := returned run
  obtain ⟨⟨_,_⟩,providers,run⟩ := returned run
  obtain ⟨⟨f4,s1,_⟩,inputs,run⟩ := returned run
  obtain ⟨⟨_,_⟩,transport,run⟩ := returned run
  obtain ⟨⟨_,_⟩,direct,run⟩ := returned run
  cases Result.ok_injective run
  suffices before : Same o s1 ∧ Full o f4 from by
    refine ⟨before.1,fun j hit => ?_⟩
    exact ((before.2 j hit).calm (calm_transport transport)).direct direct
  rcases h with all|⟨rfl,seed⟩
  · apply detect (x := f) (d := c) same _ inputs
    refine .inl fun j hit => ?_
    have ready := (all j hit).revise guard {old with guard := gate} (fun _ => rfl)
    exact (ready.projected proj).providers providers
  exact detect same (.inr ⟨rfl,first seed guard gate proj providers⟩) inputs

end RustM4.Sheet.SourceSheetAnswers
