import KatLangArityLaws.LazyTakeHistory
import KatLangArityLaws.LazyDiscovery

open KatLang KatLang.EvaluatorCore
open KatLang.CallbackEvaluation KatLang.CallbackEvaluation.History
open KatLang.LazyDiscovery

/-!
# Where the two scans meet (E-24)

A consumer can reach a fresh take verdict even when the source quota is full. The
internal scan uses the source prefix. The outer consumer sees a rejection.
-/

namespace KatLang.LazyFilterTake

/-- What remains of the first demand once the earlier scan has succeeded.
    `s` is the entry before marking, `t` the state after the scan. -/
def decision (a own quota taken : Nat) (s t : EvalState) : EvalOutcome CountedResult × EvalState :=
  if taken ≥ quota then (.ok (.bool false, 1), publish a (.ok (.bool false, 1)) t)
  else
    match (inspect demandNeedRecursive own).runState t with
    | (.ok b, v) => (.ok (.bool b, 1), publish a (.ok (.bool b, 1)) v)
    | (.error e, v) => (.error e.nestMissingOutput, publish a (.error e.nestMissingOutput) v)
    | (.incomplete, _) => (.incomplete, s)

/-- After reading the three controls and scanning the earlier candidates, a full prefix
    decides the step outright. Otherwise the source verdict is demanded and checked.
    Effects up to the decision are included. A separate prefix may itself use the same
    address, so the full branch omits only the *own* read. -/
theorem take_after_prefix {base own offset a i : Nat} {s l u w t : EvalState}
    {count : Int} {cs : Candidates} {ps : List Result}
    (first : (demandNeedRecursive a).runState s = demanded a (takeStep base own offset) s)
    (limit : (demandNeedRecursive base).runState (marked a s) = (.ok (.atom count, 1), l))
    (source : (demandNeedRecursive (base + 1)).runState l = (.ok (.pendingList cs, 1), u))
    (index : (demandNeedRecursive offset).runState u = (.ok (.atom (.ofNat i), 1), w))
    (prior : (LazyList.positions demandNeedRecursive (some count.toNat) (cs.take i)).runState w = (.ok ps, t)) :
    (demandNeedRecursive a).runState s = decision a own count.toNat ps.length s t := by
  unfold decision
  have slot : ∀ arg : ResolvedArgumentAlgorithm, EvalRec.evalArgumentValue evalUnbounded arg =
      (demandNeedRecursive arg.need >>= fun out => pure out.fst) := fun arg => by
    show (evalArgumentValueCounted arg >>= fun out => pure out.fst) = _
    rw [value_slot]
  rw [first, takeStep, applyBuiltinCounted, demanded_same (same_body (.applyBuiltinCounted .takenBuiltin _ _ _)),
    LazyStepVerdicts.taken_arm, demanded_nested, demanded]
  simp only [slot, EvalM.bind_assoc, EvalM.pure_bind]
  rw [EvalM.bind_runState, limit]
  dsimp only
  rw [show expectInt (.atom count) = pure count from rfl, EvalM.pure_bind]
  rw [EvalM.bind_runState, source]
  dsimp only
  rw [EvalM.bind_runState, index]
  dsimp only
  rw [show expectInt (.atom (.ofNat i)) = pure (.ofNat i) from rfl, EvalM.pure_bind]
  dsimp only [LazyList.earlierPositions]
  rw [EvalM.bind_runState, show EvalRec.demandNeedRecursive evalUnbounded = demandNeedRecursive from rfl,
    show (Int.ofNat i).toNat = i from rfl, prior]
  dsimp only
  by_cases full : ps.length ≥ count.toNat
  · rw [ite_eq_left full, ite_eq_left full]; rfl
  · rw [ite_eq_right full, ite_eq_right full]
    unfold inspect
    rw [EvalM.bind_runState, EvalM.bind_runState]
    rcases (demandNeedRecursive own).runState t with ⟨_ | v | _, y⟩ <;> try rfl
    dsimp only
    rw [EvalM.bind_runState]
    rcases (LazyList.verdict v.1).runState y with ⟨_ | _ | _, _⟩ <;> rfl

/-- The state after reading a fresh Ready control. The value is not a deferred alias. -/
def readReady (a : Nat) (v : CountedResult) (s : EvalState) :=
  publish a (.ok v) (marked a s)

theorem readReady_run (s : EvalState) (a : Nat) (v : CountedResult)
    (hc : s.needs[a]? = some (readyCell v)) (hv : FiniteLoop.PlainSlot v.1) :
    (demandNeedRecursive a).runState s = (.ok v, readReady a v s) :=
  FiniteLoop.demand_ready a s _ v hc rfl rfl hv

theorem readReady_other {a b : Nat} (h : a ≠ b) (v : CountedResult) (s : EvalState) :
    (readReady a v s).needs[b]? = s.needs[b]? := by
  rw [readReady, publish_other h, marked_other h]

def exit (s : EvalState) (count : Int) (cs : Candidates) : EvalState :=
  { s with needs := takeHeap s.needs count cs }

/-- The three reads, in production order, with the fresh take verdict in flight. -/
def beforeScan (s : EvalState) (count : Int) (cs : Candidates) (i : Nat) : EvalState :=
  let base := s.needs.size
  let offset := takeOffset base i
  let l := readReady base (.atom count, 1) (marked (offset + 1) (exit s count cs))
  let u := readReady (base + 1) (.pendingList cs, 1) l
  readReady offset (.atom (.ofNat i), 1) u

/-- Marking the fresh verdict and reading the three controls changes no earlier cell. -/
theorem beforeScan_old (s : EvalState) (count : Int) (cs : Candidates) (i : Nat)
    {b : Nat} (hb : b < s.needs.size) :
    (beforeScan s count cs i).needs[b]? = s.needs[b]? := by
  unfold beforeScan
  dsimp only [takeOffset]
  rw [readReady_other (by omega), readReady_other (by omega), readReady_other (by omega),
    marked_other (by omega)]
  unfold exit takeHeap
  dsimp only
  rw [Array.getElem?_append_left (by simp only [Array.size_push]; omega)]
  simp only [Array.getElem?_push, Array.size_push, show b ≠ s.needs.size + 1 by omega,
    Nat.ne_of_lt hb, ↓reduceIte]

/-- At the positive exit, discharge all control reads from allocation alone. The prefix
    premise is the real scan with the take verdict marked, even at a nonzero index. -/
theorem fresh_take (s : EvalState) {count : Int} (hp : 0 < count)
    {cs : Candidates} {i : Nat} {c : Nat × Nat} (hi : cs[i]? = some c) :
    let a : Nat := takeOffset s.needs.size i + 1
    (LazyList.takeCandidates count cs).runState s =
        (.ok (.pendingList (takeOut s.needs.size cs)), exit s count cs) ∧
      ∀ ps t, (LazyList.positions demandNeedRecursive (some count.toNat) (cs.take i)).runState
        (beforeScan s count cs i) = (.ok ps, t) →
        (demandNeedRecursive a).runState (exit s count cs) =
          decision a c.2 count.toNat ps.length (exit s count cs) t := by
  intro a
  refine ⟨takeCandidates_run hp cs s, ?_⟩
  intro ps t prior
  let base := s.needs.size
  let offset := takeOffset base i
  let entry := exit s count cs
  let l := readReady base (.atom count, 1) (marked a entry)
  let u := readReady (base + 1) (.pendingList cs, 1) l
  obtain ⟨hl, hu⟩ := take_shared s.needs count cs
  obtain ⟨_, hw, ha⟩ := takeCandidates_verdict s.needs count hi
  have hist := take_candidate_history (count := count) hi s.needs (t := entry) (CallPlan.HeapKept.refl _)
  have first := (first_of_history hist.demand (by
    intro cell hc
    have eq : cell = takeCell base c.2 offset := Option.some.inj (hc.symm.trans ha)
    rw [eq]
    rfl)).2
  refine take_after_prefix (l := l) (u := u) first ?_ ?_ ?_ prior
  · refine readReady_run _ _ _ ?_ (by intro x h; cases h)
    rw [marked_other (by unfold a takeOffset; omega)]
    exact hl
  · refine readReady_run _ _ _ ?_ (by intro x h; cases h)
    unfold l
    rw [readReady_other (by unfold base; omega), marked_other (by unfold a takeOffset; omega)]
    exact hu
  · refine readReady_run _ _ _ ?_ (by intro x h; cases h)
    unfold u l
    rw [readReady_other (by unfold base takeOffset; omega), readReady_other (by unfold base takeOffset; omega),
      marked_other (by unfold a; omega)]
    exact hw

/-! ## A pending filter followed by take and value discovery -/

/-- Predicate 0 has never run. Position 1 would fail. Its source verdict 2 rejects it. -/
def start (err : Error) : EvalState :=
  { EvalState.empty with needs := #[
    { suspension := .expression (.resolve "predicate") EvalCtx.empty [] },
    { suspension := .expression (.resolve "item") EvalCtx.empty [], state := .completed (.error err) },
    { suspension := .ready (.bool false, 1), state := .completed (.ok (.bool false, 1)) }] }

def filtered (err : Error) : EvalState :=
  ((LazyList.filterCandidates (0, none) EvalCtx.empty [] [(1, 2)]).runState (start err)).2

/-- Both verdicts start suspended. Value discovery forces the take verdict, which reads
    the filter verdict. The source rejection skips the predicate in the filter step.
    Discovery then skips position 1 at this occurrence, retaining both publications. -/
theorem filter_take_rejection (err : Error) :
    let s := filtered err
    let u := exit s 1 [(1, 5)]
    let w := beforeScan s 1 [(1, 5)] 0
    let f := publish 5 (.ok (.bool false, 1)) (marked 5 w)
    let t := publish 9 (.ok (.bool false, 1)) f
    (LazyList.filterCandidates (0, none) EvalCtx.empty [] [(1, 2)]).runState (start err) =
        (.ok (.pendingList [(1, 5)]), s) ∧
      (LazyList.takeCandidates 1 [(1, 5)]).runState s = (.ok (.pendingList [(1, 9)]), u) ∧
      Trace demandNeedRecursive value none [(1, 9)] u
        [⟨none, (1, 9), u, (.ok false, t), none⟩] (.ok [], t) ∧
      (LazyList.values demandNeedRecursive [(1, 9)]).runState u = (.ok [], t) ∧
      t.needs[0]? = (start err).needs[0]? ∧ t.needs[1]? = (start err).needs[1]? ∧
      (demandNeedRecursive 5).runState t = (.ok (.bool false, 1), t) ∧
      (demandNeedRecursive 9).runState t = (.ok (.bool false, 1), t) := by
  intro s u w f t
  have old : ∀ b, b < 6 → w.needs[b]? = s.needs[b]? :=
    fun _ hb => beforeScan_old s _ _ _ hb
  have h5 : w.needs[5]? = some (verdictCell (0, none) EvalCtx.empty [] 1 2 3 4) :=
    (old 5 (by decide)).trans rfl
  have h2 : w.needs[2]? =
      some { suspension := .ready (.bool false, 1), state := .completed (.ok (.bool false, 1)) } :=
    (old 2 (by decide)).trans rfl
  have hf : (demandNeedRecursive 5).runState w = (.ok (.bool false, 1), f) :=
    (rejected_verdict_skips (a := 5) (s := w) (predicate := (0, none)) (marker := 2)
      h5 rfl rfl (by decide) h2 rfl).1
  obtain ⟨stage, first⟩ := fresh_take s (count := 1) (by decide) (cs := [(1, 5)]) (i := 0) rfl
  have ht : (demandNeedRecursive 9).runState u = (.ok (.bool false, 1), t) := by
    have h := first [] w rfl
    change (demandNeedRecursive 9).runState u = decision 9 5 1 0 u w at h
    rw [h, decision, ite_eq_right (by decide), inspect_bool hf]
  have tr : Trace demandNeedRecursive value none [(1, 9)] u
      [⟨none, (1, 9), u, (.ok false, t), none⟩] (.ok [], t) :=
    .rejected nofun (inspect_bool ht) .exhausted
  refine ⟨rfl, stage, tr, tr.run, ?_, ?_, ?_, ?_⟩
  · unfold t f
    rw [publish_other (by decide), publish_other (by decide), marked_other (by decide), old 0 (by decide)]
    rfl
  · unfold t f
    rw [publish_other (by decide), publish_other (by decide), marked_other (by decide), old 1 (by decide)]
    rfl
  · obtain ⟨cell, hc, hs, _⟩ := first_demand_publishes (outcome := .ok (.bool false, 1)) h5 rfl rfl hf
    exact memo (s := t) (cell := cell) ((publish_other (by decide : 9 ≠ 5) _ f).trans hc) hs
  · have h9 : u.needs[9]? = some (takeCell 6 5 8) := rfl
    exact (stored_outcome h9 rfl rfl (outcome := .ok (.bool false, 1)) ht (u := t) (CallPlan.HeapKept.refl _)).2

/-- Demand the *second* take verdict directly. Its source verdict 3 holds a failure.
    The prefix scan reaches only verdict 2, which accepts. At quota one we publish
    false. A larger quota exposes the failure. Both outcomes stick. -/
theorem quota_boundary (err : Error) {count : Int} (hp : 0 < count) :
    let cs := [(0, 2), (0, 3)]
    let s := control err
    let u := exit s count cs
    let w := beforeScan s count cs 1
    let o : Except Error CountedResult :=
      if count = 1 then .ok (.bool false, 1) else .error err.nestMissingOutput
    let t := publish 9 o w
    (LazyList.takeCandidates count cs).runState s = (.ok (.pendingList [(0, 7), (0, 9)]), u) ∧
      Trace demandNeedRecursive position (some count.toNat) (cs.take 1) w
        [⟨some count.toNat, (0, 2), w, (.ok true, w), some (.ok (.deferred 0), w)⟩] (.ok [.deferred 0], w) ∧
      (demandNeedRecursive 3).runState w = (.error err, w) ∧
      (demandNeedRecursive 9).runState u = (.ofExcept o, t) ∧
      (demandNeedRecursive 9).runState t = (.ofExcept o, t) := by
  intro cs s u w o t
  have old : ∀ b, b < 4 → w.needs[b]? = s.needs[b]? := fun _ hb => beforeScan_old s _ _ _ hb
  have h2 : w.needs[2]? =
      some { suspension := .ready (.bool true, 1), state := .completed (.ok (.bool true, 1)) } :=
    (old 2 (by decide)).trans rfl
  have h3 : w.needs[3]? = some { suspension := .ready (.atom 1, 1), state := .completed (.error err) } :=
    (old 3 (by decide)).trans rfl
  have hd : (demandNeedRecursive 3).runState w = (.error err, w) := memo h3 rfl
  have tr : Trace demandNeedRecursive position (some count.toNat) [(0, 2)] w
      [⟨some count.toNat, (0, 2), w, (.ok true, w), some (.ok (.deferred 0), w)⟩] (.ok [.deferred 0], w) :=
    .accepted (r := (.ok [], w)) (by simp; omega) (inspect_bool (k := 1) (memo h2 rfl)) rfl .exhausted
  obtain ⟨stage, first⟩ := fresh_take s hp (cs := cs) (i := 1) rfl
  have ht : (demandNeedRecursive 9).runState u = (.ofExcept o, t) := by
    have h := first [.deferred 0] w tr.run
    change (demandNeedRecursive 9).runState u = decision 9 3 count.toNat 1 u w at h
    rw [h, decision]
    unfold t o
    by_cases h1 : count = 1
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right h1]
      unfold inspect
      rw [EvalM.bind_runState, hd]
      rfl
  have hist := take_candidate_history (cs := cs) (i := 1) (count := count) rfl s.needs
    (t := u) (CallPlan.HeapKept.refl _)
  have idle : ∀ cell, u.needs[9]? = some cell → cell.state = .suspended := by
    intro cell hc
    have eq : cell = takeCell 4 3 8 := Option.some.inj hc.symm
    rw [eq]
    rfl
  exact ⟨stage, tr, hd, ht, ((take_first_completion hist idle o ht).2 t (CallPlan.HeapKept.refl _)).2⟩

end KatLang.LazyFilterTake
