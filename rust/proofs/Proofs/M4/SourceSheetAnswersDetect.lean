import Proofs.M4.SourceSheetAnswersVotes

/-! The first scheduled visit completes the one potentially incomplete row.
Later successful visits cannot reopen a completed row. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open Configured.SourceAnswering (next_rest level_iff summary_iff grown Calm)
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {o : Opening} {s u : scope.Scopes} {f t : Facts} {c z : Changes} {i j : Usize}

def Done (j : graph.Instance) (f : Facts) :=
  ∃ a, f.summaries.val[j.val]? = some a ∧ a.complete = true

def Full (o : Opening) (f : Facts) :=
  ∀ j ∈ o.s.scopes.order.val, Done j f

def Seed (o : Opening) (f : Facts) :=
  (∃ a, Facts.summary f 0#usize = .ok a ∧ a.closed = true) ∧
  ∀ j ∈ o.s.scopes.order.val, j ≠ 0#usize → Done j f

theorem Done.revise {a back} (h : Done j f) (edit : Facts.edit f i = .ok (a,back))
    (v : Summary) (same : i = j → v.complete = a.complete) : Done j (back v) := by
  obtain ⟨read,eq⟩ := Lookup.Census.edited edit v
  obtain ⟨b,old,yes⟩ := h
  rw [eq]
  by_cases e : i = j
  · subst j
    cases Option.some.inj (read.symm.trans old)
    refine ⟨v,?_,(same rfl).trans yes⟩
    simp only [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
  have ne : i.val ≠ j.val := fun he => e (UScalar.eq_of_val_eq he)
  exact ⟨b,by simpa only [RustM3.write_val,List.getElem?_set_ne ne] using old,yes⟩

theorem Done.calm (h : Done j f) (step : Calm f t) : Done j t := by
  obtain ⟨a,at_,yes⟩ := h
  obtain ⟨b,get,eq⟩ := step.symm.sum at_
  simp only [Configured.SourceAnswering.core,Prod.mk.injEq] at eq
  exact ⟨b,get,eq.2.2.2.2.1.symm.trans yes⟩

private theorem excluding (s : scope.Scopes) (i : graph.Instance) :
    ∀ it c t, (∃ e, t = {s with excluded := e}) →
      Returns (fun p => ∃ e, p.1 = {s with excluded := e}) (inputs.Facts.detect_loop it t i c) := by
  apply inputs.Facts.detect_loop.fixpoint_induct i (motive := fun loop => ∀ it c t,
    (∃ e, t = {s with excluded := e}) →
      Returns (fun p => ∃ e, p.1 = {s with excluded := e}) (loop it t c))
  · frame_admissible
  intro loop ih it c t h y run
  dsimp only at run
  obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact h
  | some v =>
    simp only [uncurry_apply_pair] at run
    split at run
    · exact ih _ _ _ h _ run
    split at run
    · obtain ⟨⟨b,t1⟩,put,run⟩ := returned run
      have next : ∃ e, t1 = {s with excluded := e} := by
        obtain ⟨e,rfl⟩ := h
        unfold scope.Scopes.exclude at put
        obtain ⟨⟨_,_⟩,_,put⟩ := returned put
        cases Result.ok_injective put
        exact ⟨_,rfl⟩
      simp only [uncurry_apply_pair] at run
      split at run <;> exact ih _ _ _ next _ run
    · exact ih _ _ _ h _ run

private theorem publishing (o : Opening) (g : graph.Graph) (far : i ≠ 0#usize) :
    ∀ it s, Same o s → Returns (Same o) (inputs.Facts.publish_inputs_loop it g s i) := by
  apply inputs.Facts.publish_inputs_loop.fixpoint_induct g i
    (motive := fun loop => ∀ it s, Same o s → Returns (Same o) (loop it s))
  · frame_admissible
  intro loop ih it s h y run
  dsimp only at run
  obtain ⟨⟨a,j⟩,_,run⟩ := returned run
  cases a
  · cases Result.ok_injective run; exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨t,put,run⟩ := returned run
  obtain ⟨grow,good⟩ := grown h.aligned put
  refine ih j t ⟨?_,good,?_⟩ y run
  · unfold scope.Scopes.promote at put
    obtain ⟨_,_,put⟩ := returned put
    cases Result.ok_injective put
    rw [h.shape]
  intro k
  rw [grow.inferred,ite_eq_right (fun e => far e.1.symm),h.root]

private theorem emptyPublish {a g} (at_ : f.summaries.val[i.val]? = some a)
    (nil : a.inputs.val = []) (call : inputs.Facts.publish_inputs f g s i = .ok u) :
    s = u := by
  unfold inputs.Facts.publish_inputs at call
  rw [summary_iff.mpr at_,bind_ok] at call
  obtain ⟨_,iter,call⟩ := returned call
  cases Result.ok_injective iter
  rw [inputs.Facts.publish_inputs_loop] at call
  obtain ⟨⟨a',_⟩,next,call⟩ := returned call
  have rest : Rest ⟨alloc.vec.Vec.deref a.inputs,0⟩ [] :=
    by simpa [nil] using rest_start (alloc.vec.Vec.deref a.inputs)
  rcases next_rest rest next with ⟨rfl,_⟩|⟨_,_,_,bad,_⟩
  · exact Result.ok_injective call
  cases bad

/-- On the first visit, the closed root reaches detection with its
projected references. On later visits, an incomplete row can only lie
outside the worksheet order. -/
theorem detect {x d} (same : Same o s)
    (before : Full o f ∨ i = 0#usize ∧ Seed o f ∧
      queries.Facts.project x o.s.program s i d = .ok (f,c))
    (run : inputs.Facts.detect f o.s.program s i c = .ok (t,u,z)) : Same o u ∧ Full o t := by
  unfold inputs.Facts.detect at run
  obtain ⟨a,sum,run⟩ := returned run
  have read := summary_iff.mp sum
  split at run
  · rename_i yes
    cases Result.ok_injective run
    refine ⟨same,?_⟩
    rcases before with h|⟨rfl,seed,_⟩
    · exact h
    intro j hit
    by_cases zero : j = 0#usize
    · subst j; exact ⟨a,read,yes⟩
    exact seed.2 j hit zero
  next open_ =>
  obtain ⟨v,vote,run⟩ := returned run
  obtain ⟨it,_,run⟩ := returned run
  obtain ⟨⟨s1,c1⟩,exclude,run⟩ := returned run
  obtain ⟨und,miss,run⟩ := returned run
  obtain ⟨ins,pick,run⟩ := returned run
  obtain ⟨b1,empty,run⟩ := returned run
  obtain ⟨⟨a',back⟩,edit,run⟩ := returned run
  obtain ⟨⟨c2,a''⟩,_,run⟩ := returned run
  obtain ⟨b2,_,run⟩ := returned run
  obtain ⟨s2,publish,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨e,rfl⟩ := excluding s i _ _ _ ⟨s.excluded,rfl⟩ _ exclude
  have keep : Same o {s with excluded := e} :=
    ⟨by rw [same.shape],same.aligned,same.root⟩
  rcases before with h|⟨rfl,seed,projected⟩
  · have far : i ∉ o.s.scopes.order.val := by
      intro hit
      obtain ⟨_,old,yes⟩ := h i hit
      cases Option.some.inj (read.symm.trans old)
      exact open_ yes
    have ne : i ≠ 0#usize := by rintro rfl; exact far (by simp [o.order.1.order])
    unfold inputs.Facts.publish_inputs at publish
    obtain ⟨_,_,publish⟩ := returned publish
    obtain ⟨_,_,publish⟩ := returned publish
    refine ⟨publishing o _ ne _ _ keep _ publish,?_⟩
    intro j hit
    exact (h j hit).revise edit _ (fun eq => (far (eq.symm ▸ hit)).elim)
  obtain ⟨rfl,rfl⟩ := decided same projected vote miss pick
  have yes : b1 = true := (Result.ok_injective empty).symm
  let val := {a'' with
    inputs := alloc.vec.Vec.new _, undecided := alloc.vec.Vec.new _,
    complete := b1, has_input := (¬b2)}
  obtain ⟨prior,shape⟩ := Lookup.Census.edited edit val
  have new_ : (back val).summaries.val[(0#usize : Usize).val]? = some val := by
    rw [shape]
    simp only [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp prior).1]
  cases emptyPublish new_ rfl publish
  refine ⟨keep,?_⟩
  intro j hit
  by_cases zero : j = 0#usize
  · subst j; exact ⟨_,new_,yes⟩
  exact (seed.2 j hit zero).revise edit _ (fun eq => (zero eq.symm).elim)

end RustM4.Sheet.SourceSheetAnswers
