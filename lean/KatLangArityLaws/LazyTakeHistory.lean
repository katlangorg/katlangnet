import KatLangArityLaws.CallbackEvaluationHistory

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorInstallation
open KatLang.CallPlan (HeapKept Disciplined)

/-!
# From pending `take` to an individual verdict demand (E-24)

These are allocation and preservation statements on the live heap. Even a forged input
has an exact allocation. E-24's verdict invariant supplies well-formedness on reachable
inputs separately. In particular `HeapKept` preserves the suspension and any *existing*
completion but cannot explain a proposed new completion or rule out re-entry.
-/

namespace KatLang.CallbackEvaluation.History

open KatLang.CallbackEvaluation

/-! ## The stage's append and its addresses -/

/-- `base` is the heap size before the stage allocates the limit and the source.
    The item is returned unchanged. Only its source verdict goes into the application. -/
def takeCell (base own offset : Nat) : NeedCell :=
  { suspension := .applied (.builtin .takenBuiltin)
      [(base, none), (own, none), (base + 1, none), (offset, none)] EvalCtx.empty [] "take" }

def takeCells (base offset : Nat) (entry : (Nat × Nat) × Nat) : List NeedCell :=
  [readyCell (.atom (.ofNat entry.2), 1), takeCell base entry.1.2 offset]

def takeOut (base : Nat) (cs : List (Nat × Nat)) :=
  spineOut (takeCells base) candidateOut (base + 2) cs.zipIdx

def takeHeap (heap : Array NeedCell) (count : Int) (cs : List (Nat × Nat)) :=
  (heap.push (readyCell (.atom count, 1))).push (readyCell (.pendingList cs, 1)) ++
    (spineCells (takeCells heap.size) (heap.size + 2) cs.zipIdx).toArray

theorem takeCandidates_nonpositive {count : Int} (hn : count ≤ 0) (cs : List (Nat × Nat)) (s : EvalState) :
    (LazyList.takeCandidates count cs).runState s = (.ok (.listValue []), s) := by
  simp only [LazyList.takeCandidates, hn, ↓reduceIte]
  rfl

theorem takeCandidates_run {count : Int} (hp : 0 < count) (cs : List (Nat × Nat)) (s : EvalState) :
    (LazyList.takeCandidates count cs).runState s =
      (.ok (.pendingList (takeOut s.needs.size cs)), { s with needs := takeHeap s.needs count cs }) := by
  simp only [LazyList.takeCandidates, show ¬ count ≤ 0 by omega, ↓reduceIte, List.mapM]
  rw [EvalM.bind_runState, readyNeed_run]
  dsimp only
  rw [EvalM.bind_runState, readyNeed_run]
  simp only [Array.size_push]
  rw [EvalM.bind_runState, mapM_loop_appends (cells := takeCells s.needs.size) (out := candidateOut) ?step]
  · simp [takeOut, takeHeap]
  · intro entry t
    dsimp only
    rw [EvalM.bind_runState, readyNeed_run]
    dsimp only
    rw [EvalM.bind_runState, allocateNeed_run]
    simp [takeCells, candidateOut, takeCell, push_push]

theorem takeCandidates_empty {count : Int} (hp : 0 < count) (s : EvalState) :
    (LazyList.takeCandidates count []).runState s =
      (.ok (.pendingList []), { s with needs :=
        (s.needs.push (readyCell (.atom count, 1))).push (readyCell (.pendingList [], 1)) }) := by
  rw [takeCandidates_run hp]
  simp [takeOut, takeHeap, spineOut, spineCells]

theorem take_shared (heap : Array NeedCell) (count : Int) (cs : List (Nat × Nat)) :
    (takeHeap heap count cs)[heap.size]? = some (readyCell (.atom count, 1)) ∧
    (takeHeap heap count cs)[heap.size + 1]? = some (readyCell (.pendingList cs, 1)) := by
  unfold takeHeap
  constructor <;> rw [Array.getElem?_append_left (by simp only [Array.size_push]; omega)] <;>
    simp only [Array.getElem?_push, Array.size_push, Nat.ne_add_one, ↓reduceIte]

/-- Every entry contributes exactly two fresh cells, including repeated occurrences of a pair. -/
theorem take_offset (base n : Nat) (xs : List ((Nat × Nat) × Nat)) (i : Nat) (hi : i < xs.length) :
    spineAt (takeCells base) n xs i = n + 2 * i := by
  induction xs generalizing n i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [spineAt]
    | succ i =>
      rw [spineAt, ih _ i (by simpa using hi)]
      simp only [takeCells, List.length_cons, List.length_nil]
      omega

/-- Lookups in the exact positive exit. The two addresses for occurrence `i` are
    `heap.size + 2 + 2*i` and its successor. -/
theorem takeCandidates_verdict (heap : Array NeedCell) (count : Int) {cs : List (Nat × Nat)}
    {i : Nat} {c : Nat × Nat} (hi : cs[i]? = some c) :
    let offset : Nat := heap.size + 2 + 2 * i
    (takeOut heap.size cs)[i]? = some (c.1, offset + 1) ∧
    (takeHeap heap count cs)[offset]? = some (readyCell (.atom (.ofNat i), 1)) ∧
    (takeHeap heap count cs)[offset + 1]? = some (takeCell heap.size c.2 offset) := by
  have hz : cs.zipIdx[i]? = some (c, i) := by simp [List.getElem?_zipIdx, hi]
  have lt : i < cs.zipIdx.length := (List.getElem?_eq_some_iff.mp hz).choose
  dsimp only
  rw [← take_offset heap.size (heap.size + 2) cs.zipIdx i lt]
  refine ⟨spineOut_at (takeCells heap.size) candidateOut _ _ i _ hz, ?_⟩
  have atCell := spineCells_at (takeCells heap.size) cs.zipIdx
    ((heap.push (readyCell (.atom count, 1))).push (readyCell (.pendingList cs, 1)))
    (heap.size + 2) (by simp) i _ hz
  exact ⟨atCell 0 _ rfl, atCell 1 _ rfl⟩

/-! ## Preservation, dispatch and reuse -/

def takeStep (base own offset : Nat) : EvalM CountedResult :=
  applyBuiltinCounted .takenBuiltin
    [{ need := base }, { need := own }, { need := base + 1 }, { need := offset }] EvalCtx.empty []

theorem demand_take_cases {a base own offset : Nat} {s : EvalState} {cell : NeedCell}
    (hc : s.needs[a]? = some cell) (ha : cell.suspension = (takeCell base own offset).suspension) :
    (demandNeedRecursive a).runState s = byState a (takeStep base own offset) s cell.state := by
  apply demand_by_state hc
  intro hs
  rw [demand_applied hc hs ha, supplied_builtin_same]
  rfl

/-- The state of each Ready cell can change independently of its suspension. -/
def holdsReady (t : EvalState) (a : Nat) (v : CountedResult) : Prop :=
  ∃ cell, t.needs[a]? = some cell ∧ cell.suspension = .ready v

theorem kept_ready {heap : Array NeedCell} {t : EvalState} (hk : HeapKept heap t.needs)
    {a : Nat} {v : CountedResult} (hc : heap[a]? = some (readyCell v)) : holdsReady t a v := by
  obtain ⟨cell, h, ha, _⟩ := kept_cell hk hc
  exact ⟨cell, h, ha⟩

abbrev takeOffset (base i : Nat) : Nat := base + 2 + 2 * i

/-- The result names the retained item and the *new* verdict. The two shared and
    two per-occurrence cells keep their suspensions. `byState` dispatches the step
    only on a first demand, reports a cycle on re-entry and replays a memo without a write. -/
structure TakeHistory (base : Nat) (count : Int) (cs : List (Nat × Nat)) (i : Nat) (c : Nat × Nat)
    (t : EvalState) : Prop where
  returned : (takeOut base cs)[i]? = some (c.1, takeOffset base i + 1)
  limit : holdsReady t base (.atom count, 1)
  source : holdsReady t (base + 1) (.pendingList cs, 1)
  index : holdsReady t (takeOffset base i) (.atom (.ofNat i), 1)
  demand : let offset := takeOffset base i
    ∃ cell, t.needs[offset + 1]? = some cell ∧
      cell.suspension = (takeCell base c.2 offset).suspension ∧
      (demandNeedRecursive (offset + 1)).runState t =
        byState (offset + 1) (takeStep base c.2 offset) t cell.state

theorem take_candidate_history {count : Int} {cs : List (Nat × Nat)} {i : Nat} {c : Nat × Nat}
    (hi : cs[i]? = some c) (heap : Array NeedCell) {t : EvalState}
    (hk : HeapKept (takeHeap heap count cs) t.needs) : TakeHistory heap.size count cs i c t := by
  obtain ⟨hl, hs⟩ := take_shared heap count cs
  obtain ⟨ho, hi', ha⟩ := takeCandidates_verdict heap count hi
  obtain ⟨cell, hc, happ, _⟩ := kept_cell hk ha
  exact ⟨ho, kept_ready hk hl, kept_ready hk hs, kept_ready hk hi', cell, hc, happ,
    demand_take_cases hc happ⟩

/-- Every completed first demand publishes what it returned. On success the step law
    gives the Boolean and count. On either outcome every later keeping heap reuses it.
    An incomplete first demand instead returns its entry state (`incomplete_entry`). -/
theorem take_first_completion {base i : Nat} {count : Int} {cs : List (Nat × Nat)} {c : Nat × Nat}
    {s t : EvalState} (hist : TakeHistory base count cs i c s) :
    let a : Nat := takeOffset base i + 1
    (∀ cell, s.needs[a]? = some cell → cell.state = .suspended) →
    ∀ o : Except Error CountedResult, (demandNeedRecursive a).runState s = (.ofExcept o, t) →
      (∀ v, o = .ok v → LazyStepVerdicts.Verdict v) ∧
      ∀ u : EvalState, HeapKept t.needs u.needs →
        (∃ cell, u.needs[a]? = some cell ∧ cell.state = .completed o ∧
          cell.suspension = (takeCell base c.2 (takeOffset base i)).suspension) ∧
        (demandNeedRecursive a).runState u = (.ofExcept o, u) := by
  intro a hs o hr
  obtain ⟨⟨cell, hc, hst, ha⟩, hd⟩ := first_of_history hist.demand hs
  refine ⟨?_, fun u hk => ?_⟩
  · intro v hv
    subst o
    rw [hd, demanded, takeStep] at hr
    rcases step : (applyBuiltinCounted .takenBuiltin
        [{ need := base }, { need := c.2 }, { need := base + 1 }, { need := takeOffset base i }]
        EvalCtx.empty []).runState (marked a s) with ⟨_ | out | _, w⟩ <;> rw [step] at hr <;> cases hr
    obtain ⟨b, hb⟩ := LazyStepVerdicts.taken_verdict_production _ _ _ _ _ _ step
    rw [hb]
    exact ⟨b, rfl⟩
  · obtain ⟨⟨later, hl, hcomp, happ⟩, reread⟩ := stored_outcome hc hst ha hr hk
    exact ⟨⟨later, hl, hcomp, happ.trans ha⟩, reread⟩

/-! ## The production exit from pending binding and count validation -/

/-- The pending arm ends in the actual stage, including the no-allocation branch. -/
theorem take_pending_exit (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ s₂ : EvalState} {cs : List (Nat × Nat)}
    {controls : List PreparedSequenceBuiltinSuffixArg} {count : Int}
    (hbind : (bindSequenceBuiltinArguments .takeBuiltin metadata args ctx).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hn : (expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0).runState s₁ =
      (.ok count, s₂)) {result : Result} {exit : EvalState}
    (hstage : (LazyList.takeCandidates count cs).runState s₂ = (.ok result, exit)) :
    (applyBuiltinCountedSequence .takeBuiltin metadata args ctx env).runState s₀ =
      (.ok (result, 1), exit) := by
  apply production_exit (c := .applyBuiltinCountedSequence .takeBuiltin metadata args ctx env)
  show (bindSequenceBuiltinArguments .takeBuiltin metadata args ctx >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  dsimp only
  rw [EvalM.bind_runState, hn]
  dsimp only
  rw [EvalM.bind_runState, hstage]
  rfl

/-- For every positive count, even on empty input. Each occurrence's history holds
    after any disciplined computation, including every production operation (E-2). -/
theorem take_pending_production_history (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {s₀ s₁ s₂ : EvalState} {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    {count : Int} (hp : 0 < count)
    (hbind : (bindSequenceBuiltinArguments .takeBuiltin metadata args ctx).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hn : (expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0).runState s₁ =
      (.ok count, s₂)) :
    let exit := { s₂ with needs := takeHeap s₂.needs count cs }
    (applyBuiltinCountedSequence .takeBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingList (takeOut s₂.needs.size cs), 1), exit) ∧
    ∀ {i c}, cs[i]? = some c → ∀ {α : Type} (later : EvalM α), Disciplined later →
      TakeHistory s₂.needs.size count cs i c (later.runState exit).2 := by
  intro exit
  refine ⟨take_pending_exit metadata args ctx env hbind hn (takeCandidates_run hp cs s₂), ?_⟩
  intro i c hi α later hlater
  exact take_candidate_history hi s₂.needs (hlater exit)

end KatLang.CallbackEvaluation.History
