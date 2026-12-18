import KatLangArityLaws.WhileRoundProduction

open KatLang KatLang.EvaluatorCore

/-!
# Discovery visits occurrences in order (E-24)

A trace records one event per verdict reached, including a failure or an incomplete attempt.
The visitor field records the direct call made by discovery, even when it fails. Calls *inside*
a demand are opaque. Two events can name the very same position and even the same verdict.

`trace_iff` relates the entire trace to the live recursion, including its exit state.
`rejected_occurrence` cuts it at any rejected index. No heap invariant is needed.
-/

namespace KatLang.LazyDiscovery

abbrev Candidates := List (Nat × Nat)
abbrev Answer := EvalOutcome (List Result) × EvalState

variable (demand : Nat → EvalM CountedResult) (visit : Nat → EvalM Result)

/-- Include the Boolean check. A malformed verdict stops discovery at this occurrence. -/
def inspect (a : Nat) : EvalM Bool := do
  LazyList.verdict (← demand a).fst

/-- An accepted head contributes an item only on success of the remaining discovery. -/
def prepend (x : Result) (r : Answer) : Answer := (r.1.map (x :: ·), r.2)

/-- One unfolding, retaining the state of the operation that stopped the scan. -/
theorem discover_cons {q : Option Nat} (hq : q ≠ some 0) (p a : Nat) (cs : Candidates) (s : EvalState) :
    (LazyList.discover demand visit q ((p, a) :: cs)).runState s =
      match (inspect demand a).runState s with
      | (.error e, t) => (.error e, t)
      | (.incomplete, t) => (.incomplete, t)
      | (.ok false, t) => (LazyList.discover demand visit q cs).runState t
      | (.ok true, t) =>
        match (visit p).runState t with
        | (.error e, u) => (.error e, u)
        | (.incomplete, u) => (.incomplete, u)
        | (.ok x, u) =>
          prepend x ((LazyList.discover demand visit (q.map (· - 1)) cs).runState u) := by
  simp only [LazyList.discover, beq_iff_eq, hq, ↓reduceIte]
  unfold inspect
  rw [EvalM.bind_runState, EvalM.bind_runState]
  rcases (demand a).runState s with ⟨_ | v | _, t⟩ <;> try rfl
  dsimp only
  rw [EvalM.bind_runState]
  rcases (LazyList.verdict v.1).runState t with ⟨_ | b | _, u⟩ <;> try rfl
  cases b
  · rfl
  simp only [ite_true]
  rw [EvalM.bind_runState]
  rcases (visit p).runState u with ⟨_ | x | _, w⟩ <;> try rfl
  dsimp only
  rw [EvalM.bind_runState]
  rcases (LazyList.discover demand visit (q.map (· - 1)) cs).runState w with ⟨_ | _ | _, _⟩ <;> rfl

structure Event where
  quota : Option Nat
  candidate : Nat × Nat
  entry : EvalState
  verdict : EvalOutcome Bool × EvalState
  visited : Option (EvalOutcome Result × EvalState)

/-- The only recursive edges are rejection and a successful visit. In particular a visit
    that fails still appears in the trace and has no successor. -/
inductive Trace : Option Nat → Candidates → EvalState → List Event → Answer → Prop where
  | exhausted : Trace q [] s [] (.ok [], s)
  | full : Trace (some 0) cs s [] (.ok [], s)
  | rejected (hq : q ≠ some 0) (hd : (inspect demand a).runState s = (.ok false, t))
      (tail : Trace q cs t es r) :
      Trace q ((p, a) :: cs) s (⟨q, (p, a), s, (.ok false, t), none⟩ :: es) r
  | accepted (hq : q ≠ some 0) (hd : (inspect demand a).runState s = (.ok true, t))
      (hv : (visit p).runState t = (.ok x, u)) (tail : Trace (q.map (· - 1)) cs u es r) :
      Trace q ((p, a) :: cs) s (⟨q, (p, a), s, (.ok true, t), some (.ok x, u)⟩ :: es) (prepend x r)
  | verdictError (hq : q ≠ some 0) (hd : (inspect demand a).runState s = (.error e, t)) :
      Trace q ((p, a) :: cs) s [⟨q, (p, a), s, (.error e, t), none⟩] (.error e, t)
  | verdictIncomplete (hq : q ≠ some 0) (hd : (inspect demand a).runState s = (.incomplete, t)) :
      Trace q ((p, a) :: cs) s [⟨q, (p, a), s, (.incomplete, t), none⟩] (.incomplete, t)
  | visitError (hq : q ≠ some 0) (hd : (inspect demand a).runState s = (.ok true, t))
      (hv : (visit p).runState t = (.error e, u)) :
      Trace q ((p, a) :: cs) s [⟨q, (p, a), s, (.ok true, t), some (.error e, u)⟩] (.error e, u)
  | visitIncomplete (hq : q ≠ some 0) (hd : (inspect demand a).runState s = (.ok true, t))
      (hv : (visit p).runState t = (.incomplete, u)) :
      Trace q ((p, a) :: cs) s [⟨q, (p, a), s, (.ok true, t), some (.incomplete, u)⟩] (.incomplete, u)

variable {demand visit} {q : Option Nat} {cs : Candidates} {s : EvalState} {es : List Event} {r : Answer}

theorem Trace.run (h : Trace demand visit q cs s es r) :
    (LazyList.discover demand visit q cs).runState s = r := by
  induction h with
  | exhausted => rfl
  | full =>
    rename_i cs _
    cases cs with
    | nil => rfl
    | cons c _ => cases c; rfl
  | rejected hq hd _ ih => rw [discover_cons _ _ hq, hd]; exact ih
  | accepted hq hd hv _ ih => simp only [discover_cons _ _ hq, hd, hv, ih]
  | verdictError hq hd | verdictIncomplete hq hd => rw [discover_cons _ _ hq, hd]
  | visitError hq hd hv | visitIncomplete hq hd hv => simp only [discover_cons _ _ hq, hd, hv]

theorem trace_iff :
    (LazyList.discover demand visit q cs).runState s = r ↔ ∃ es, Trace demand visit q cs s es r := by
  refine ⟨fun h => ?_, fun ⟨_, tr⟩ => tr.run⟩
  subst r
  induction cs generalizing s q with
  | nil => exact ⟨_, .exhausted⟩
  | cons c cs ih =>
    obtain ⟨p, a⟩ := c
    by_cases hq : q = some 0
    · subst q; exact ⟨_, .full⟩
    rw [discover_cons _ _ hq]
    rcases hd : (inspect demand a).runState s with ⟨e | b | _, t⟩
    · exact ⟨_, .verdictError hq hd⟩
    · cases b
      · obtain ⟨_, tr⟩ := ih (q := q) (s := t)
        exact ⟨_, .rejected hq hd tr⟩
      · dsimp only
        rcases hv : (visit p).runState t with ⟨e | x | _, u⟩
        · exact ⟨_, .visitError hq hd hv⟩
        · obtain ⟨_, tr⟩ := ih (q := q.map (· - 1)) (s := u)
          exact ⟨_, .accepted hq hd hv tr⟩
        · exact ⟨_, .visitIncomplete hq hd hv⟩
    · exact ⟨_, .verdictIncomplete hq hd⟩

/-- The input determines one event sequence, even if different visits would give
    indistinguishable results and exit states. -/
theorem Trace.unique (tr : Trace demand visit q cs s es r) {es' : List Event} {r' : Answer}
    (other : Trace demand visit q cs s es' r') : es = es' := by
  induction tr generalizing es' r' <;> cases other <;> first | rfl | contradiction | grind only

/-- Each event refers to the source occurrence at the same index. Its verdict really was
    demanded there. Only a true decision can give a visitor call, with the post-verdict state. -/
theorem occurrence (tr : Trace demand visit q cs s es r) {i : Nat} {e : Event}
    (hi : es[i]? = some e) :
    cs[i]? = some e.candidate ∧ e.quota ≠ some 0 ∧
      (inspect demand e.candidate.2).runState e.entry = e.verdict ∧
      e.visited = (if e.verdict.1.toOption = some true then
        some ((visit e.candidate.1).runState e.verdict.2) else none) := by
  induction tr generalizing i with
  | exhausted | full => simp at hi
  | rejected hq hd _ ih | accepted hq hd _ _ ih =>
    cases i with
    | zero =>
      cases hi
      refine ⟨rfl, hq, hd, ?_⟩
      first | rfl | simp_all only [EvalOutcome.toOption, ↓reduceIte]
    | succ i => exact ih (i := i) hi
  | verdictError hq hd | verdictIncomplete hq hd | visitError hq hd _ | visitIncomplete hq hd _ =>
    cases i with
    | zero =>
      cases hi
      refine ⟨rfl, hq, hd, ?_⟩
      first | rfl | simp_all only [EvalOutcome.toOption, ↓reduceIte]
    | succ => simp at hi

/-- At every reached false verdict the visitor is absent. The *actual suffix* of the
    trace runs on the remaining candidates from the verdict's exit with the same quota.
    This includes a tail that fails, is incomplete or has no candidates. -/
theorem rejected_occurrence (tr : Trace demand visit q cs s es r) {i : Nat} {e : Event}
    (hi : es[i]? = some e) {t : EvalState} (hf : e.verdict = (.ok false, t)) :
    e.visited = none ∧
      Trace demand visit e.quota (cs.drop (i + 1)) t (es.drop (i + 1))
        ((LazyList.discover demand visit e.quota (cs.drop (i + 1))).runState t) := by
  induction tr generalizing i with
  | exhausted | full => simp at hi
  | rejected _ _ tail ih =>
    cases i with
    | zero =>
      cases hi
      cases hf
      exact ⟨rfl, tail.run.symm ▸ tail⟩
    | succ i => exact ih (i := i) hi
  | accepted _ _ _ _ ih =>
    cases i with
    | zero => cases hi; cases hf
    | succ i => exact ih (i := i) hi
  | verdictError | verdictIncomplete | visitError | visitIncomplete =>
    cases i with
    | zero => cases hi; cases hf
    | succ => simp at hi

theorem inspect_bool {a k : Nat} {b : Bool} {t : EvalState}
    (hd : (demand a).runState s = (.ok (.bool b, k), t)) :
    (inspect demand a).runState s = (.ok b, t) := by
  unfold inspect
  rw [EvalM.bind_runState, hd]
  rfl

/-- Read the rejection directly from the demand at a reached index. -/
theorem skipped_on_false (tr : Trace demand visit q cs s es r) {i : Nat} {e : Event}
    (hi : es[i]? = some e) {k : Nat} {t : EvalState}
    (hd : (demand e.candidate.2).runState e.entry = (.ok (.bool false, k), t)) :
    e.visited = none ∧
      Trace demand visit e.quota (cs.drop (i + 1)) t (es.drop (i + 1))
        ((LazyList.discover demand visit e.quota (cs.drop (i + 1))).runState t) :=
  rejected_occurrence tr hi ((occurrence tr hi).2.2.1.symm.trans (inspect_bool hd))

/-- An outcome-level equation local to a reached head. In particular any effects of computing
    its verdict survive into discovery of the tail. -/
theorem skip (visit : Nat → EvalM Result) (hq : q ≠ some 0) (p : Nat) (cs : Candidates)
    {a k : Nat} {t : EvalState} (hd : (demand a).runState s = (.ok (.bool false, k), t)) :
    (LazyList.discover demand visit q ((p, a) :: cs)).runState s =
      (LazyList.discover demand visit q cs).runState t := by
  rw [discover_cons _ _ hq, inspect_bool hd]

/-! ## The production visitors -/

abbrev position (p : Nat) : EvalM Result := pure (.deferred p)
abbrev value (p : Nat) : EvalM Result := forcePosition demandNeedRecursive (.deferred p)

theorem positions_trace :
    (LazyList.positions demandNeedRecursive q cs).runState s = r ↔
      ∃ es, Trace demandNeedRecursive position q cs s es r := trace_iff

theorem values_trace :
    (LazyList.values demandNeedRecursive cs).runState s = r ↔
      ∃ es, Trace demandNeedRecursive value none cs s es r := trace_iff

/-- A completed verdict, whether true, false or a failure, is read without a write. -/
theorem memo {a : Nat} {cell : NeedCell} {o : Except Error CountedResult}
    (hc : s.needs[a]? = some cell) (ho : cell.state = .completed o) :
    (demandNeedRecursive a).runState s = (.ofExcept o, s) :=
  WhileRoundProduction.completed_cell_reused a s cell o hc ho

theorem memo_rejection (hq : q ≠ some 0) (p : Nat) (cs : Candidates)
    {a k : Nat} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hf : cell.state = .completed (.ok (.bool false, k))) :
    (LazyList.positions demandNeedRecursive q ((p, a) :: cs)).runState s =
        (LazyList.positions demandNeedRecursive q cs).runState s ∧
      (LazyList.values demandNeedRecursive ((p, a) :: cs)).runState s =
        (LazyList.values demandNeedRecursive cs).runState s := by
  have hd := memo hc hf
  exact ⟨skip position hq p cs (k := k) hd, skip value (q := none) nofun p cs (k := k) hd⟩

/-! ## Controls on a supplied heap. No reachability premise or assertion. -/

/-- Position 0 fails, verdicts 1 and 2 reject and accept, and verdict 3 fails. -/
def control (err : Error) : EvalState :=
  { EvalState.empty with needs := #[
    { suspension := .ready (.atom 0, 1), state := .completed (.error err) },
    { suspension := .ready (.bool false, 1), state := .completed (.ok (.bool false, 1)) },
    { suspension := .ready (.bool true, 1), state := .completed (.ok (.bool true, 1)) },
    { suspension := .ready (.atom 1, 1), state := .completed (.error err) }] }

/-- The rejected occurrence succeeds alone despite its failing position. Append an accepted
    occurrence of that position and the value visitor fails there, before the next verdict. -/
theorem shared_position (err : Error) :
    let t := control err
    (LazyList.values demandNeedRecursive [(0, 1)]).runState t = (.ok [], t) ∧
      Trace demandNeedRecursive value none [(0, 1), (0, 2), (0, 3)] t
        [⟨none, (0, 1), t, (.ok false, t), none⟩,
         ⟨none, (0, 2), t, (.ok true, t), some (.error err.nestMissingOutput, t)⟩]
        (.error err.nestMissingOutput, t) := by
  intro t
  have hf := inspect_bool (s := t) (a := 1) (k := 1) (b := false) (t := t)
    (memo (o := .ok (.bool false, 1)) rfl rfl)
  have ht := inspect_bool (s := t) (a := 2) (k := 1) (b := true) (t := t)
    (memo (o := .ok (.bool true, 1)) rfl rfl)
  refine ⟨values_trace.mpr ⟨_, .rejected nofun hf .exhausted⟩,
    .rejected nofun hf (.visitError nofun ht ?_)⟩
  have hp := memo (s := t) (a := 0) (o := .error err) rfl rfl
  show (withNestedMissingOutput (demandNeedRecursive 0 >>= fun x => pure x.fst)).runState t = _
  unfold withNestedMissingOutput evalAttempt
  rw [EvalM.bind_runState]
  dsimp only
  rw [EvalM.bind_runState, hp]
  rfl

/-- A position visitor returns a deferred item without forcing it. One acceptance uses up the
    limit. Without that limit, discovery reaches the memoized error at the next occurrence. -/
theorem limit_boundary (err : Error) :
    let t := control err
    let cs := [(0, 1), (0, 2), (0, 3)]
    (LazyList.positions demandNeedRecursive (some 1) cs).runState t = (.ok [.deferred 0], t) ∧
      (LazyList.positions demandNeedRecursive none cs).runState t = (.error err, t) := by
  intro t cs
  have hf := inspect_bool (s := t) (a := 1) (k := 1) (b := false) (t := t)
    (memo (o := .ok (.bool false, 1)) rfl rfl)
  have ht := inspect_bool (s := t) (a := 2) (k := 1) (b := true) (t := t)
    (memo (o := .ok (.bool true, 1)) rfl rfl)
  have he : (inspect demandNeedRecursive 3).runState t = (.error err, t) := by
    unfold inspect
    rw [EvalM.bind_runState, memo (o := .error err) rfl rfl]
    rfl
  have hq : (some 1 : Option Nat) ≠ some 0 := by decide
  exact ⟨positions_trace.mpr ⟨_, .rejected hq hf
      (.accepted (x := .deferred 0) (u := t) (r := (.ok [], t)) hq ht rfl .full)⟩,
    positions_trace.mpr ⟨_, .rejected nofun hf
      (.accepted (x := .deferred 0) (u := t) (r := (.error err, t)) nofun ht rfl (.verdictError nofun he))⟩⟩

end KatLang.LazyDiscovery
