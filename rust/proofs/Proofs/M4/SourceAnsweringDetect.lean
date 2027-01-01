import Proofs.M4.SourceAnsweringTargets
import Proofs.M4.SourceAnsweringVotes
import Proofs.M4.SourceAnsweringCalm

/-! The detection of inputs adds parameters to the scopes. It never hides a
declaration that the head of an open path could see before. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure»

variable {g : graph.Graph} {s t u : scope.Scopes} {W : World} {f x : Facts}
  {i : graph.Instance} {w : graph.Name} {d : graph.Member}

/-- Only the excluded and the inferred names change. -/
def Shifted (s t : scope.Scopes) : Prop :=
  ∃ e v, t = {s with excluded := e, inferred := v} ∧ Aligned v

theorem Shifted.refl (good : Aligned s.inferred) : Shifted s s := ⟨_,_,rfl,good⟩

theorem Shifted.trans (h : Shifted s t) (k : Shifted t u) : Shifted s u := by
  obtain ⟨_,_,rfl,_⟩ := h
  obtain ⟨e,v,rfl,good⟩ := k
  exact ⟨e,v,rfl,good⟩

theorem Shifted.inferred (h : Shifted s t) : Aligned t.inferred := by
  obtain ⟨_,_,rfl,good⟩ := h
  exact good

theorem Shifted.properties (h : Shifted s t) : t.properties = s.properties := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

theorem Shifted.order (h : Shifted s t) : t.order = s.order := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

private theorem Shifted.levels (h : Shifted s t) : t.levels = s.levels := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

private theorem Shifted.sites (h : Shifted s t) : t.sites = s.sites := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

theorem Shifted.place (h : Shifted s t) (i : graph.Instance) :
    scope.Scopes.place t i = scope.Scopes.place s i := by
  obtain ⟨_,_,rfl,_⟩ := h
  rfl

theorem Shifted.rooted (h : Shifted s t) (root : Rooted g s) : Rooted g t := by
  refine ⟨?_,?_⟩
  · rw [h.order,h.sites]
    exact root.site
  · rw [h.order,h.levels]
    exact root.listed

private theorem Found.excluded {e : scope.Index Unit} {c o r} (h : Found s w c o r) :
    Found {s with excluded := e} w c o r := by
  induction h with
  | top => exact .top
  | up miss level _ ih => exact .up miss level ih
  | parameter hit => exact .parameter hit
  | property hit => exact .property hit

private theorem found_excluded {e : scope.Index Unit} {c o r} :
    Found {s with excluded := e} w c o r ↔ Found s w c o r :=
  ⟨fun h => Found.excluded (s := {s with excluded := e}) (e := s.excluded) h,Found.excluded⟩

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

private theorem publishing (g : graph.Graph) (i : graph.Instance) (d : graph.Member)
    (see : graph.Instance → graph.Name → graph.Member → Prop) (s : scope.Scopes) :
    ∀ it t xs, Rest it xs → Shifted s t → (∀ y ∈ xs, Grows d t i y.name) →
      (∀ j x m, m ≠ d → (Sees t j x m ↔ see j x m)) →
      Returns (fun u => Shifted s u ∧ ∀ j x m, m ≠ d → (Sees u j x m ↔ see j x m))
        (inputs.Facts.publish_inputs_loop it g t i) := by
  apply inputs.Facts.publish_inputs_loop.fixpoint_induct g i (motive := fun loop => ∀ it t xs,
    Rest it xs → Shifted s t → (∀ y ∈ xs, Grows d t i y.name) →
      (∀ j x m, m ≠ d → (Sees t j x m ↔ see j x m)) →
      Returns (fun u => Shifted s u ∧ ∀ j x m, m ≠ d → (Sees u j x m ↔ see j x m)) (loop it t))
  · frame_admissible
  intro loop ih it t xs rest shift may same y run
  dsimp only at run
  obtain ⟨⟨o,it1⟩,next,run⟩ := returned run
  rcases next_rest rest next with ⟨rfl,rfl⟩ | ⟨v,ys,rfl,rfl,later⟩
  · cases Result.ok_injective run
    exact ⟨shift,same⟩
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨grow,good⟩ := grown shift.inferred put
  have here := may v (by simp)
  refine ih _ _ _ later ?_ (fun z mem => grow.again (may z (by simp [mem]))) ?_ _ run
  · refine shift.trans ?_
    unfold scope.Scopes.promote at put
    obtain ⟨_,_,put⟩ := returned put
    cases Result.ok_injective put
    exact ⟨_,_,rfl,good⟩
  · intro j x m other
    exact (grow.sees here other).trans (same j x m other)

/-- Detection fills in the inputs of a body that is not complete. -/
def Inputs (f : Facts) (i : graph.Instance) (x : Facts) : Prop :=
  x = f ∨ ∃ a b, f.summaries.val[i.val]? = some a ∧ a.complete = false ∧
    x = {f with summaries := RustM3.write f.summaries i b} ∧
    core b = core {a with complete := b.complete, has_input := b.has_input}

theorem detected {c e : solve.Changes} (good : Aligned s.inferred) (fresh : Fresh g s W f i)
    (same : world g s f = W) (run : inputs.Facts.detect f g s i c = .ok (x,t,e)) :
    Shifted s t ∧ world g t f = W ∧ Inputs f i x := by
  unfold inputs.Facts.detect at run
  obtain ⟨a,sum,run⟩ := returned run
  have read := summary_iff.mp sum
  split at run
  · cases Result.ok_injective run
    exact ⟨.refl good,same,.inl rfl⟩
  next open_ =>
  obtain ⟨v,vote,run⟩ := returned run
  obtain ⟨it,_,run⟩ := returned run
  obtain ⟨⟨s1,c1⟩,exclude,run⟩ := returned run
  obtain ⟨und,_,run⟩ := returned run
  obtain ⟨ins,pick,run⟩ := returned run
  obtain ⟨b1,_,run⟩ := returned run
  obtain ⟨⟨a',back⟩,edit,run⟩ := returned run
  obtain ⟨⟨c2,a''⟩,mark,run⟩ := returned run
  obtain ⟨b2,_,run⟩ := returned run
  obtain ⟨s2,publish,run⟩ := returned run
  cases Result.ok_injective run
  have same_ : a'' = a' := by
    split at mark
    · cases Result.ok_injective mark
      rfl
    · obtain ⟨_,_,mark⟩ := returned mark
      cases Result.ok_injective mark
      rfl
  subst same_
  obtain ⟨at_,shape⟩ := Lookup.Census.edited edit
    {a'' with inputs := ins, undecided := und, complete := b1, has_input := (¬b2)}
  cases Option.some.inj (at_.symm.trans read)
  obtain ⟨e,rfl⟩ := excluding s i _ _ _ ⟨s.excluded,rfl⟩ _ exclude
  rw [shape] at publish ⊢
  unfold inputs.Facts.publish_inputs at publish
  obtain ⟨b,again,publish⟩ := returned publish
  obtain ⟨it2,start,publish⟩ := returned publish
  have now : b.inputs = ins := by
    have get := summary_iff.mp again
    have inside : i.val < f.summaries.val.length := (List.getElem?_eq_some_iff.mp read).1
    rw [RustM3.write_val,List.getElem?_set_self inside] at get
    rw [← Option.some.inj get]
  cases Result.ok_injective start
  have asked := chosen_asked vote pick
  have all := publishing g i f.prelude.directive (fun j x m => Sees s j x m) s _ _ _ (rest_start _)
    ⟨e,s.inferred,rfl,good⟩ (by
      intro y mem
      rw [now,deref_val] at mem
      obtain ⟨l,e',site,r,level,inside,node,term,place,lexical,ref,kind⟩ := asked y mem
      obtain ⟨q,found,rest⟩ :=
        (fresh l level _ inside e' _ site r node term place ref).2 lexical kind
      exact ⟨q,found_excluded.mpr found,rest⟩) (by
      intro j x m _
      simp only [Sees,found_excluded]) _ publish
  refine ⟨all.1,?_,.inr ⟨a,_,read,by simpa using open_,rfl,rfl⟩⟩
  rw [← same,world,world,all.1.properties]
  congr 1
  funext j x m
  by_cases other : m = f.prelude.directive
  · simp [other]
  · simp only [ne_eq,other,not_false_eq_true,true_and,eq_iff_iff]
    exact all.2 j x m other

end RustM4.Configured.SourceAnswering
