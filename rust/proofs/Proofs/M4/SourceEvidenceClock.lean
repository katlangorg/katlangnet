import Proofs.M4.NoticeDetection

/-! The two tables of clause evidence share one meter. They may run after
an ordinary resource refusal to recover fixed diagnostics. They may not
replace that refusal, or supply a positive answer from incomplete evidence. -/

namespace RustM4.Configured.EvidenceClock

open Aeneas.Std katlang_kernel «structure».gain

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m t : budget.Meter} {x y : Gains} {u v : Uses} {a b : Evidence}
  {site : graph.Instance} {word : graph.Name} {through : Option graph.Instance}
  {p q : reports.Reports} {map : overlay.Map}

/-- The two searches start together with fresh counters. Operation limits are
retained and an earlier cancellation is assessed by the caller. -/
theorem source_evidence_start (created : Gains.new m = .ok x) :
    x.free = x.behind ∧ x.uses.meter =
      {m with
        work := 0#usize, reads := 0#usize, entries := 0#usize,
        storage := 0#usize, failure := none, cancel_at := none} := by
  rw [Gains.new] at created
  obtain ⟨e,_,created⟩ := returned created
  rw [budget.Meter.apart,bind_ok,Uses.new] at created
  obtain ⟨v,setup,created⟩ := returned created
  cases Result.ok_injective created
  iterate 2 obtain ⟨_,_,setup⟩ := returned setup
  cases Result.ok_injective setup
  exact ⟨rfl,rfl⟩

/-- Even when every root was marked before a later allocation ran out,
the returned Boolean must be false on an incomplete search. -/
theorem source_evidence_positive {behind : Bool} {needs : Slice Check} {answer : Bool}
    (call : Evidence.settle a g s f u behind needs = .ok (answer,b,v))
    (yes : answer = true) : v.meter.failure = none := by
  subst answer
  rw [Evidence.settle] at call
  obtain ⟨⟨paid,clock⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  cases paid
  · cases Result.ok_injective call
  rw [ite_eq_left rfl] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_,_,_,_,uses⟩,_,call⟩ := returned call
  iterate 2 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨fixed,_,call⟩ := returned call
  cases fixed
  · cases Result.ok_injective call
  rw [ite_eq_left rfl] at call
  obtain ⟨clear,rest⟩ := Prod.mk.inj (Result.ok_injective call)
  rw [← (Prod.mk.inj rest).2]
  simpa [core.option.Option.is_none] using clear

private theorem answered {e : Evidence} {behind : Bool} {needs : Slice Check}
    {out : Evidence → Uses → Gains}
    (update : ∀ table used, (out table used).uses = used)
    (call : (do
      let (fixed,table,used) ← Evidence.settle e g s f u behind needs
      .ok (fixed,out table used)) = (.ok (true,y) : Result (Bool × Gains))) :
    y.uses.meter.failure = none := by
  obtain ⟨⟨fixed,table,used⟩,settle,call⟩ := returned call
  obtain ⟨yes,same⟩ := Prod.mk.inj (Result.ok_injective call)
  rw [← same,update]
  exact source_evidence_positive settle yes

/-- Settled lookups, including those across an opened owner, require a
running search before the call and a complete search when they return. -/
theorem source_evidence_settled
    (call : Gains.settled x g s f site word through = .ok (true,y)) :
    x.uses.meter.failure = none ∧ y.uses.meter.failure = none := by
  rw [Gains.settled.eq_def,Gains.stopped,bind_ok] at call
  cases prior : x.uses.meter.failure with
  | some stop =>
    rw [prior] at call
    cases Result.ok_injective call
  | none =>
    refine ⟨rfl,?_⟩
    rw [prior] at call
    simp only [core.option.Option.is_some] at call
    obtain ⟨fixed,_,call⟩ := returned call
    cases fixed with
    | true => cases Result.ok_injective call; exact prior
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at call
      obtain ⟨opened,_,call⟩ := returned call
      cases opened
      · cases Result.ok_injective call
      rw [ite_eq_left rfl] at call
      cases through with
      | none =>
        obtain ⟨_,_,call⟩ := returned call
        exact answered (out := fun e used => {x with free := e, uses := used})
          (fun _ _ => rfl) call
      | some level =>
        iterate 2 obtain ⟨_,_,call⟩ := returned call
        exact answered (out := fun e used => {x with behind := e, uses := used})
          (fun _ _ => rfl) call

/-- No further task is popped when the evidence meter has stopped. -/
theorem source_evidence_stop {state : reports.detection.State}
    (off : state.gains.uses.meter.failure ≠ none) :
    reports.detection.Reports.detection_loop p g s f map state = .ok (p,state.gains) := by
  rw [reports.detection.Reports.detection_loop,Gains.stopped,bind_ok]
  cases failed : state.gains.uses.meter.failure with
  | none => exact (off failed).elim
  | some stop => rfl

/-- The selected failure is the operation's earlier one when present.
All of the original counters and the cancellation point are preserved. -/
theorem source_evidence_detection {root : Option graph.Instance} {decided : Bool}
    (call : reports.detection.Reports.detection p g s f map (root,decided) m = .ok (q,t)) :
    ∃ state last, reports.detection.Reports.detection_loop p g s f map state = .ok (q,last) ∧
      Gains.new m = .ok state.gains ∧
      t = {m with failure := m.failure.orElse (fun _ => last.uses.meter.failure)} := by
  rw [reports.detection.Reports.detection] at call
  iterate 2 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨init,start,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨out,last⟩,run,call⟩ := returned call
  simp only [uncurry_apply_pair,Gains.stopped,bind_ok] at call
  cases done : last.uses.meter.failure <;> cases prior : m.failure <;>
    simp [done,budget.Meter.stop,prior,core.option.Option.is_none] at call <;>
    obtain ⟨rfl,rfl⟩ := call <;> refine ⟨_,last,run,start,?_⟩ <;> simp [done] <;> rw [← prior]

theorem source_evidence_first {root : Option graph.Instance} {decided : Bool}
    (call : reports.detection.Reports.detection p g s f map (root,decided) m = .ok (q,t))
    (first : m.failure ≠ none) : t = m := by
  obtain ⟨_,_,_,_,out⟩ := source_evidence_detection call
  rw [out]
  cases hit : m.failure with
  | none => exact (first hit).elim
  | some stop =>
    simp only [Option.orElse]
    rw [← hit]

/-- Cancellation skips the diagnostic evidence pass. A cancelled unit
does not create an interruption to recover, even away from the root. -/
theorem source_evidence_cancel (pick : signature.Selection) (i turn first : Usize) :
    reportable (some .Cancelled) = .ok false ∧
      signature.select.Selection.record_turn pick i turn first (some .Cancelled) =
        .ok (false,pick) := by
  simp [reportable,signature.select.Selection.record_turn]

/-- An ordinary operation stop still permits diagnostic recovery. The
interrupted non-root unit is recorded, and its range is never committed. -/
theorem source_evidence_recover (pick : signature.Selection) (i turn first : Usize)
    (later : i ≠ 0#usize) (stop : budget.Stop) (ordinary : stop ≠ .Cancelled) :
    reportable (some stop) = .ok true ∧
      signature.select.Selection.record_turn pick i turn first (some stop) =
        .ok (false,{pick with interrupted := some i}) := by
  cases stop
  case Cancelled => exact (ordinary rfl).elim
  all_goals simp [reportable,signature.select.Selection.record_turn,later]

/-- Include the recovered notices after the original prefix, whether or
not they fit in the sink. Recovering a notice cannot hide the earlier stop. -/
theorem source_evidence_history {root : Option graph.Instance} {decided : Bool}
    {initial : reports.Reports} {xs : List Reporting.Event}
    (prior : Reporting.Writes initial p xs)
    (call : reports.detection.Reports.detection p g s f map (root,decided) m = .ok (q,t)) :
    ∃ ys, Reporting.Writes p q ys ∧ Reporting.Writes initial q (xs ++ ys) ∧
      (m.failure ≠ none → t = m) ∧
      (t.failure = none → t = m ∧ ∃ state last,
        reports.detection.Reports.detection_loop p g s f map state = .ok (q,last) ∧
        Gains.new m = .ok state.gains ∧ last.uses.meter.failure = none) := by
  obtain ⟨ys,history⟩ : Reporting.Adds p q :=
    Reporting.Pass.detection p g s f map root decided m (q,t) call
  refine ⟨ys,history,prior.thenDo history,source_evidence_first call,fun clear => ?_⟩
  obtain ⟨state,last,run,start,eq⟩ := source_evidence_detection call
  have free : m.failure = none := by
    by_contra bad
    exact bad ((congrArg budget.Meter.failure (source_evidence_first call bad)).symm.trans clear)
  have no : last.uses.meter.failure = none := by
    rw [eq,free] at clear
    exact clear
  refine ⟨?_,state,last,run,start,no⟩
  rw [eq,free]
  change {m with failure := last.uses.meter.failure} = m
  rw [no,← free]

end RustM4.Configured.EvidenceClock
