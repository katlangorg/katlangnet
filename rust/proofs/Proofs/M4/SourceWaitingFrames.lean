import Proofs.M4.SourceIssuedWork

/-! All waiting importers still precede their first splice. The
stack relation makes this true even if a cached unit is used again or
a child is completed without being published. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

theorem Frames.initial (beginning : Departure price o l g n tasks) : Frames l tasks := by
  cases beginning with
  | @start t cap empty lowered root a reports prior names xs fit _ read clean stage _
      hit found _ init built scan linked w _ =>
    have start : Frames {prior with work := w} [] :=
      ⟨by simp,by simp,by simp⟩
    have active : LiveUnit {prior with work := w} top.owner := by
      refine ⟨?_,.inl rfl⟩
      rintro ⟨e,mem,_⟩
      change e ∈ prior.state.splices.val at mem
      rw [built.splices] at mem
      cases mem
    simpa only [List.append_nil] using start.visits top xs.val active

theorem Frames.work (prior : Frames l todo) (w : walk.Pending Step) :
    Frames {l with work := w} todo := ⟨prior.live,prior.other,prior.order⟩

private theorem next_open (room : l.state.sources.val.length < Usize.max)
    (events : Events l.state) : Unspliced l (Imported.next l) := by
  rintro ⟨e,mem,eq⟩
  obtain ⟨s,entry⟩ := events e mem
  rw [eq] at entry
  have inside := (List.getElem?_eq_some_iff.mp entry.2).choose
  rw [next_val room] at inside
  omega

theorem Frames.issued (prior : Frames l (.Visit r.context r.literal :: todo))
    (later : RetainedBy l k (.Visit r.context r.literal))
    (room : l.state.sources.val.length < Usize.max) (events : Events l.state)
    (issued : Issued l g r item k h out todo tasks) : Frames k tasks := by
  cases issued with
  | unchanged => exact prior.tail later
  | @child _ _ _ _ _ _ _ _ _ held xs _ _ _ _ _ _ _ _ _ _ _ recorded =>
    have active : LiveUnit k (Imported.next l) :=
      ⟨later.events _ (next_open room events) (by intro eq; cases eq),.inr ⟨_,recorded⟩⟩
    have newer : l.state.sources.val.length < (Imported.next l).val := by
      rw [next_val room]
      exact Nat.lt_succ_self _
    have back := prior.complete out.errors later newer active
    exact back.visits (child (Imported.next l) r held) xs.val active

theorem Frames.after (prior : Frames l (x :: todo))
    (before : Walking price o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Frames k tasks := by
  have later := step.retained before
  cases step with
  | refused | deferred | cached | closed => exact prior.tail later
  | @fresh c y t word record _ _ _ _ _ _ _ fetch =>
    have files := before.loaded.state.files
    have room := (before.loaded.booked.limits files).2
    exact Frames.issued (r := requestAt l c y t) prior later room files.events
      (issued_stack room fetch)

theorem Journey.frames (path : Journey price o l g n units tasks) : Frames l tasks := by
  induction path with
  | beginAt first => exact Frames.initial first
  | advance _ before _ _ _ _ _ change _ _ ih =>
    exact (ih.work _).after (before.work _) change

end RustM4.SourceAdmission.SourceBranches
