import Proofs.M4.SourceSheetAnswersCycles
import Proofs.M4.SourceSheetAnswersHead
import Proofs.M4.SourceSheetAnswersSeed
import Proofs.M4.SourceSheetAnswersStep
import Proofs.M4.SourceScheduledResolutionAgree

/-! The first clear queue pass completes the root. All further passes,
including rescheduling after agreement and retaining markers, preserve that
result. No termination or resource bound is needed. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Configured.SourceScheduledResolution.Native (observed spent_clean)

variable {o : Opening}

private def Waiting (o : Opening) (q : Queue) (f : Facts) := Full o f ∨ Head q ∧ Seed o f

theorem spent {m t : budget.Meter} {b n}
    (call : budget.Meter.spend m n = .ok (b,t)) : b = true ↔ t.failure = none := by
  unfold budget.Meter.spend at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  simp [core.option.Option.is_none]

private theorem process (o : Opening) :
    ∀ s q l f m, Same o s → Waiting o q f →
      Returns (fun p => p.2.2.2.2.failure = none → Same o p.2.1 ∧ Full o p.2.2.2.1)
        (Queue.process_loop s q o.s.program l f m) := by
  apply Queue.process_loop.fixpoint_induct o.s.program
    (motive := fun loop => ∀ s q l f m, Same o s → Waiting o q f →
      Returns (fun p => p.2.2.2.2.failure = none → Same o p.2.1 ∧ Full o p.2.2.2.1)
        (loop s q l f m))
  · frame_admissible
  intro loop ih s q l f m kept pending p run clear
  dsimp only at run
  obtain ⟨⟨a,w⟩,next,run⟩ := returned run
  cases a with
  | none =>
    cases Result.ok_injective run
    rcases pending with full|⟨h,_⟩
    · exact ⟨kept,full⟩
    cases h.next next
  | some i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,t⟩,pay,run⟩ := returned run
    cases b
    · cases Result.ok_injective run
      cases (spent pay).mpr clear
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_⟩,step,run⟩ := returned run
    have start : Full o f ∨ i = 0#usize ∧ Seed o f := by
      rcases pending with full|⟨h,seed⟩
      · exact .inl full
      exact .inr ⟨Option.some.inj (h.next next),seed⟩
    obtain ⟨same,full⟩ := stepped o s l _ i kept start _ step
    obtain ⟨⟨ok,_⟩,_,run⟩ := returned run
    cases ok
    · cases Result.ok_injective run; exact ⟨same,full⟩
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      exact ih _ _ _ _ _ same (.inl full) _ run clear
    exact ih _ _ _ _ _ same (.inl full) _ run clear

private theorem cycle {g s f q mode t w} (full : Full o f)
    (step : cycles g s f q mode = .ok (t,w)) : Full o t :=
  Full.cycled _ _ _ _ _ full _ step

private theorem last {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Full o f) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Full o p.1) (do
        let c := core.option.Option.is_none m.failure
        let (f8,l8,q8) ← if c = true then do
            let (l9,f9,q9) ← Layers.keep_markers l g s f q
            .ok (f9,l9,q9)
          else .ok (f,l,q)
        .ok (f8,l8,m,q8)) := by
  intro p run
  obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
  cases Result.ok_injective run
  split at step
  · obtain ⟨⟨_,_,_⟩,mark,step⟩ := returned step
    cases Result.ok_injective step
    exact Full.retained _ _ _ _ _ h _ mark
  cases Result.ok_injective step
  exact h

private theorem marks {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Full o f) (go : Bool) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Full o p.1) (if go = true then do
        let c := core.option.Option.is_none m.failure
        let (f8,l8,q8) ← if c = true then do
            let (l9,f9,q9) ← Layers.keep_markers l g s f q
            .ok (f9,l9,q9)
          else .ok (f,l,q)
        .ok (f8,l8,m,q8)
      else .ok (f,l,m,q)) := by
  intro p run
  split at run
  · exact last h m p run
  cases Result.ok_injective run
  exact h

set_option maxHeartbeats 3000000 in
private theorem rounds (o : Opening) (count : Usize) :
    ∀ s x l m q, Same o s → Waiting o q x →
      Returns (fun p => p.2.2.2.failure = none → Same o p.1 ∧ Full o p.2.1)
        (run_loop0 o.s.program s x l m count q) := by
  apply run_loop0.fixpoint_induct o.s.program count
    (motive := fun loop => ∀ s x l m q, Same o s → Waiting o q x →
      Returns (fun p => p.2.2.2.failure = none → Same o p.1 ∧ Full o p.2.1) (loop s x l m q))
  · frame_admissible
  intro loop ih s x l m q same pending p run clear
  dsimp only at run
  have leave : ∀ {s : scope.Scopes} {l : Layers} {x : Facts} {m : budget.Meter}
      {q : Queue}, Same o s → Full o x → (do
      let a ← alloc.vec.Vec.is_empty q.entries
      if a = true then .ok (s,x,l,m) else loop s x l m q) = .ok p →
      Same o p.1 ∧ Full o p.2.1 := by
    intro s l x m q kept full run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact ⟨kept,full⟩
    exact ih _ _ _ _ _ kept (.inl full) _ run clear
  obtain ⟨⟨_,_,_,_,_⟩,first,run⟩ := returned run
  obtain ⟨⟨b,_⟩,pay,run⟩ := returned run
  cases b
  · cases Result.ok_injective run
    cases (spent pay).mpr clear
  obtain ⟨kept,full⟩ := process o s q l x m same pending _ first
    ((spent_clean pay).clean ((spent pay).mp rfl))
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c6,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  have here := cycle (cycle full c5) c6
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x1,x2,x3,_⟩,more,run⟩ := returned run
  have calm : Full o x1 := by
    split at more
    · obtain ⟨⟨_,_⟩,_,more⟩ := returned more
      obtain ⟨⟨_,_⟩,_,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d3,more⟩ := returned more
      obtain ⟨⟨_,_⟩,_,more⟩ := returned more
      obtain ⟨⟨_,_⟩,_,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d6,more⟩ := returned more
      cases Result.ok_injective more
      exact cycle (cycle here d3) d6
    cases Result.ok_injective more
    exact here
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · split at run
    · obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨_,after,_⟩,o3,run⟩ := returned run
      have calm : Full o after := by
        unfold Full Done
        rw [(observed o3).2]
        exact calm
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave kept (marks calm _ _ _ mark) run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave kept (marks calm _ _ _ mark) run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave kept (marks calm _ _ _ mark) run
      obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
      exact leave kept (last calm _ _ mark) run
    obtain ⟨⟨_,_,_⟩,mark,run⟩ := returned run
    cases Result.ok_injective mark
    exact leave kept calm run
  obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
  cases Result.ok_injective mark
  exact leave kept calm run

/-- The two consequences needed from a clear return. The scope invariant
also supplies the indices for final projection. -/
theorem swept (q : Swept o) : Same o q.s ∧ Ready q := by
  obtain ⟨_,_,_,_,_,queue,x,raw,lower,_,_,_,_,_,new_,extend,_,_,last_⟩ := q.path
  obtain ⟨same,full⟩ := rounds o _ _ x ⟨raw,lower⟩ _ queue (initial o)
    (.inr ⟨head new_,seeded extend⟩) _ last_ q.clear
  refine ⟨same,fun i hit => ?_⟩
  rw [q.order.1,← o.order.1.order] at hit
  obtain ⟨a,get,yes⟩ := full i hit
  exact ⟨a,Configured.SourceAnswering.summary_iff.mpr get,yes⟩

end RustM4.Sheet.SourceSheetAnswers
