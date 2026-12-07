import KatLangArityLaws.EvaluatorDialogue
import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.EvaluatorCore
open Lean.Order

/-!
# The breakpoint replay: the prefix property of an instrumented run (December 2026)

The finite differential observes a predicate of a recursive call and its entry state. At positive
fuel, `openBreakAt` tests it before running the body. A match returns the canonical incomplete
outcome. Fuel zero exhausts both computations before a body begins.

`openBreakAt_ordered_prefix` gives the list of entries, including their states and remaining
fuel, through the ordinary computation's first matching entry. When there is no match the replay
returns the ordinary outcome and state. `EvaluatorDialogue.evalStep_sequential` constructs the
body's ordered requests from its definition for every call. Ordinary errors follow the body's
handlers, and a stopped child bypasses their continuations. The induction includes memoized
early returns with no further request.

`openRunStops_firstStop` applies the prefix theorem to the public zero-input root accepted by
the differential. The run's admission is the lifted pure check `checkProgramAdmission`, translated
by `AdmissionViolation.toError`, which reads no state, so an admitted root's one recursive call is
entered from the run's entry state (`openNameRun_runState`). The approximation and
avoiding-derivation lemmas below give the corresponding results in the evaluator core's flat order
and its relational semantics.

The connection between a call entry or a state trace and the consuming lookup is site-specific.
The remaining event-position assumptions are recorded in `docs/design/differential-observations.md`
and formal ledger E-26.
-/

namespace KatLang.BreakpointReplay

/-! ## The replay -/

/-- THE BREAKPOINT REPLAY at fuel `n`: `evalFuel n`, except that a recursive call whose entry satisfies
    `stop call state` is THE incomplete outcome, which escapes every handler. Until a call stops, the replay runs
    `evalStep` over itself exactly as `evalFuel` runs it over itself. -/
def openBreakAt (stop : EvalCall → EvalState → Bool) : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | Nat.succ fuel => fun call =>
      (show EvalM call.Ret from do
        if stop call (← get) then EvalM.incomplete else evalStep (openBreakAt stop fuel) call).normalizeIncomplete

theorem normalizeIncomplete_runState {α : Type} (m : EvalM α) (s : EvalState) :
    m.normalizeIncomplete.runState s =
      (match m.runState s with
       | (.error .fuelExhausted, _) => ((.error .fuelExhausted, {}) : Except Error α × EvalState)
       | r => r) := rfl

theorem get_runState (s : EvalState) : (get : EvalM EvalState).runState s = (.ok s, s) := rfl

/-- One level of the replay: THE incomplete outcome at a stop, otherwise one ordinary evaluator step over the replay
    one fuel lower, normalized exactly as `evalFuel_succ` normalizes it. -/
theorem openBreakAt_succ_runState (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall) (s : EvalState) :
    (openBreakAt stop (n + 1) c).runState s =
      if stop c s then ((.error .fuelExhausted, {}) : Except Error c.Ret × EvalState)
      else ((evalStep (openBreakAt stop n) c).normalizeIncomplete).runState s := by
  show (EvalM.normalizeIncomplete ((get : EvalM EvalState) >>= fun st =>
      if stop c st = true then (EvalM.incomplete : EvalM c.Ret) else evalStep (openBreakAt stop n) c)).runState s = _
  rw [normalizeIncomplete_runState, EvalM.bind_runState, get_runState]
  cases h : stop c s with
  | true => dsimp only; rw [h]; rfl
  | false => dsimp only; rw [h]; rfl

theorem openBreakAt_runState_of_quiet (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall) (s : EvalState)
    (h : stop c s = false) :
    (openBreakAt stop (n + 1) c).runState s = ((evalStep (openBreakAt stop n) c).normalizeIncomplete).runState s := by
  rw [openBreakAt_succ_runState, h]
  rfl

/-- A call whose entry state satisfies the predicate IS the incomplete outcome. -/
theorem openBreakAt_entry (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall) (s : EvalState)
    (h : stop c s = true) : (openBreakAt stop (n + 1) c).IsIncompleteAt s := by
  unfold EvalM.IsIncompleteAt
  rw [openBreakAt_succ_runState, h]
  rfl

/-- A breakpoint that fires nowhere IS `evalFuel` at every fuel. -/
theorem openBreakAt_quiet (stop : EvalCall → EvalState → Bool) (h : ∀ c s, stop c s = false) :
    ∀ n, openBreakAt stop n = evalFuel n
  | 0 => rfl
  | Nat.succ n => by
    funext c
    apply EvalM.ext
    intro s
    rw [openBreakAt_succ_runState, h c s, openBreakAt_quiet stop h n]
    rfl

theorem openBreakAt_never : ∀ n, openBreakAt (fun _ _ => false) n = evalFuel n :=
  openBreakAt_quiet _ (fun _ _ => rfl)

/-! ## Agreement with the ordinary run at the same fuel -/

/-- **OUTCOME APPROXIMATION.** At every fuel, every call and every entry state, the
    replay's answer is the ordinary answer — outcome and final state — or THE incomplete outcome. -/
theorem openBreakAt_approx (stop : EvalCall → EvalState → Bool) : ∀ n, openBreakAt stop n ⊑ evalFuel n
  | 0 => fun _ _ => .inl rfl
  | Nat.succ n => fun c s => by
    have ih := openBreakAt_approx stop n
    unfold EvalM.IsIncompleteAt
    rw [openBreakAt_succ_runState]
    cases h : stop c s with
    | true => exact .inl rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact normalize_mono (evalStep_monotone _ _ ih c) s

/-- A completed replay answer IS the ordinary answer. -/
theorem openBreakAt_eq_of_completes (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall) (s : EvalState)
    (hc : Completes (openBreakAt stop n c) s) :
    (openBreakAt stop n c).runState s = (evalFuel n c).runState s := by
  rcases openBreakAt_approx stop n c s with hi | he
  · exact absurd hi hc
  · exact he

/-- A predicate that fires wherever another fires stops no later: its replay approximates the other's. -/
theorem openBreakAt_antitone (P Q : EvalCall → EvalState → Bool) (h : ∀ c s, P c s = true → Q c s = true) :
    ∀ n, openBreakAt Q n ⊑ openBreakAt P n
  | 0 => fun _ _ => .inl rfl
  | Nat.succ n => fun c s => by
    have ih := openBreakAt_antitone P Q h n
    unfold EvalM.IsIncompleteAt
    rw [openBreakAt_succ_runState, openBreakAt_succ_runState]
    cases hq : Q c s with
    | true => exact .inl rfl
    | false =>
      have hp : P c s = false := by
        cases hp : P c s with
        | false => rfl
        | true => exact absurd (h c s hp) (by rw [hq]; decide)
      simp only [hp, Bool.false_eq_true, ite_false]
      exact normalize_mono (evalStep_monotone _ _ ih c) s

/-! ## Exactly when the replay stops: derivations that avoid the stop points

`Derives n c s r` (`EvaluatorCore`, LAW 2) is one ordinary evaluator step over an answer all of whose completed
answers are derivable at height `n`. `AvoidingDerives stop` is the same relation with the predicate false at the entry
of EVERY node. -/

/-- An ordinary derivation (`Derives`) none of whose nodes is a call entered at a stop point. -/
inductive AvoidingDerives (stop : EvalCall → EvalState → Bool) :
    Nat → (c : EvalCall) → EvalState → Except Error c.Ret × EvalState → Prop where
  | step (n : Nat) (rec : EvalRec)
      (hrec : ∀ (c' : EvalCall) (s' : EvalState), Completes (rec c') s' →
        AvoidingDerives stop n c' s' ((rec c').runState s'))
      (c : EvalCall) (s : EvalState) (hstop : stop c s = false)
      (hc : Completes (evalStep rec c).normalizeIncomplete s) :
      AvoidingDerives stop (n + 1) c s (((evalStep rec c).normalizeIncomplete).runState s)

theorem avoidingDerives_complete {stop : EvalCall → EvalState → Bool} {n : Nat} {c : EvalCall} {s : EvalState}
    {r : Except Error c.Ret × EvalState} (h : AvoidingDerives stop n c s r) :
    (openBreakAt stop n c).runState s = r ∧ Completes (openBreakAt stop n c) s := by
  induction h with
  | step n rec hrec c s hstop hc ih =>
    have hle : rec ⊑ openBreakAt stop n := by
      intro c' s'
      by_cases hcomp : Completes (rec c') s'
      · exact .inr (ih c' s' hcomp).1.symm
      · exact .inl (Classical.not_not.mp hcomp)
    have hrun := openBreakAt_runState_of_quiet stop n c s hstop
    rcases normalize_mono (evalStep_monotone _ _ hle c) s with hi | he
    · exact absurd hi hc
    · refine ⟨by rw [hrun, ← he], ?_⟩
      intro hi
      apply hc
      unfold EvalM.IsIncompleteAt at hi ⊢
      rw [he, ← hrun]
      exact hi

/-- **THE REPLAY'S RELATIONAL SEMANTICS** (the analogue of `derives_iff_fuel`): the replay at fuel `n` completes with
    `r` exactly when the ordinary evaluator derives `r` at height `n` avoiding every stop point. -/
theorem avoidingDerives_iff (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall) (s : EvalState)
    (r : Except Error c.Ret × EvalState) :
    AvoidingDerives stop n c s r ↔ ((openBreakAt stop n c).runState s = r ∧ Completes (openBreakAt stop n c) s) := by
  constructor
  · exact avoidingDerives_complete
  · rintro ⟨hr, hc⟩
    induction n generalizing c s r with
    | zero => exact absurd rfl hc
    | succ n ih =>
      subst hr
      have hstop : stop c s = false := by
        cases h : stop c s with
        | false => rfl
        | true => exact absurd (openBreakAt_entry stop n c s h) hc
      have hrun := openBreakAt_runState_of_quiet stop n c s hstop
      rw [hrun]
      refine AvoidingDerives.step n (openBreakAt stop n) (fun c' s' hc' => ih c' s' _ rfl hc') c s hstop ?_
      intro hi
      apply hc
      unfold EvalM.IsIncompleteAt at hi ⊢
      rw [hrun]
      exact hi

/-- An avoiding derivation is an ordinary derivation of the same result at the same height. -/
theorem avoidingDerives_derives {stop : EvalCall → EvalState → Bool} {n : Nat} {c : EvalCall} {s : EvalState}
    {r : Except Error c.Ret × EvalState} (h : AvoidingDerives stop n c s r) : Derives n c s r := by
  induction h with
  | step n rec _ c s _ hc ih => exact Derives.step n rec (fun c' s' hc' => ih c' s' hc') c s hc

/-- **AVOIDING-DERIVATION CHARACTERIZATION.** At the same fuel, the replay either completes with EXACTLY the ordinary answer — outcome and
    final state — derived by an ordinary derivation that never enters a call at a stop point, or is THE incomplete outcome,
    and then no ordinary derivation of any result avoids the stop points. -/
theorem openBreakAt_prefix (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall) (s : EvalState) :
    ((openBreakAt stop n c).runState s = (evalFuel n c).runState s ∧ Completes (openBreakAt stop n c) s ∧
        AvoidingDerives stop n c s ((evalFuel n c).runState s)) ∨
      ((openBreakAt stop n c).IsIncompleteAt s ∧ ∀ r, ¬ AvoidingDerives stop n c s r) := by
  by_cases hc : Completes (openBreakAt stop n c) s
  · have he := openBreakAt_eq_of_completes stop n c s hc
    exact .inl ⟨he, hc, (avoidingDerives_iff stop n c s _).2 ⟨he, hc⟩⟩
  · exact .inr ⟨Classical.not_not.mp hc, fun r hr => hc ((avoidingDerives_iff stop n c s r).1 hr).2⟩

/-- The replay stops exactly when no ordinary derivation of the ordinary answer avoids the stop points. -/
theorem openBreakAt_stops_iff (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall) (s : EvalState) :
    (openBreakAt stop n c).IsIncompleteAt s ↔ ¬ AvoidingDerives stop n c s ((evalFuel n c).runState s) := by
  rcases openBreakAt_prefix stop n c s with ⟨_, hc, hd⟩ | ⟨hi, hnone⟩
  · exact ⟨fun hi => absurd hi hc, fun hn => absurd hd hn⟩
  · exact ⟨fun _ => hnone _, fun _ => hi⟩

/-! ## The observed run -/

/-- The ONE recursive call of the plain public run of an algorithm root accepting zero inputs. -/
abbrev openRunCall (root : Algorithm) : EvalCall :=
  .evalRunValue (.algorithmExpr root) { callStack := [preludeAlg] } []

/-- THE PLAIN PUBLIC RUN of an algorithm root accepting zero inputs over the evaluator answer `rec`: the public entry's
    admission (the lifted pure check `checkProgramAdmission`, translated by `AdmissionViolation.toError`), its one
    recursive call and its run boundary
    (`runResultM_eq_openNameRun`). -/
def openNameRun (rec : EvalRec) (root : Algorithm) : EvalM Result :=
  validateExplicitParamOutputInvariantExpr (.algorithmExpr root) >>= fun _ =>
    ((rec (openRunCall root) : EvalM Result) >>= exportRunValue)

/-- `runResultM` IS the plain run of such a root over the production evaluator, for a received program that
    holds no activated host level (the public run refuses one before identification). -/
theorem runResultM_eq_openNameRun (program : Expr) (rows : RootRowInputs) (root : Algorithm)
    (incoming : program.holdsActivatedHostLevel = false)
    (identified : (identifyPropertyExpr program).run' 0 = .algorithmExpr root)
    (ready : Algorithm.acceptsZeroSuppliedArguments (wireToCaller { callStack := [preludeAlg] } root) = true) :
    runResultM program rows = openNameRun evalUnbounded root := by
  simp only [runResultM, withAdmittedProgram, validateIncomingProgram, checkIncomingProgram, incoming,
    Bool.false_eq_true, ite_false, identified, ready, ite_true]
  rfl

/-- The plain run's admission reads no state: from every entry state, an admitted root's one recursive call is entered
    from that ENTRY state, and a refused root returns the error of the check's violation with the entry state, for
    every evaluator answer. -/
theorem openNameRun_runState (rec : EvalRec) (root : Algorithm) (s : EvalState) :
    (openNameRun rec root).runState s =
      match checkProgramAdmission (.algorithmExpr root) with
      | .ok () => ((rec (openRunCall root) : EvalM Result) >>= exportRunValue).runState s
      | .error v => (.error v.toError, s) := by
  unfold openNameRun validateExplicitParamOutputInvariantExpr
  cases checkProgramAdmission (.algorithmExpr root) <;> rfl

theorem openNameRun_runState_ok (rec : EvalRec) (root : Algorithm) (s : EvalState)
    (h : checkProgramAdmission (.algorithmExpr root) = .ok ()) :
    (openNameRun rec root).runState s = ((rec (openRunCall root) : EvalM Result) >>= exportRunValue).runState s := by
  rw [openNameRun_runState, h]

theorem openNameRun_runState_error (rec : EvalRec) (root : Algorithm) (s : EvalState) (v : AdmissionViolation)
    (h : checkProgramAdmission (.algorithmExpr root) = .error v) :
    (openNameRun rec root).runState s = (.error v.toError, s) := by
  rw [openNameRun_runState, h]

/-- The replayed public run is the ordinary one at the same fuel, or the root is admitted and its one recursive call,
    entered from the run's entry state, is THE incomplete outcome, and so is the run. -/
theorem openNameRun_replay (stop : EvalCall → EvalState → Bool) (n : Nat) (root : Algorithm) (s : EvalState) :
    (openNameRun (openBreakAt stop n) root).runState s = (openNameRun (evalFuel n) root).runState s ∨
      checkProgramAdmission (.algorithmExpr root) = .ok () ∧
        (openBreakAt stop n (openRunCall root)).IsIncompleteAt s ∧
        (openNameRun (openBreakAt stop n) root).runState s = (.error .fuelExhausted, {}) := by
  cases hv : checkProgramAdmission (.algorithmExpr root) with
  | error e =>
    left
    rw [openNameRun_runState_error _ root s e hv, openNameRun_runState_error _ root s e hv]
  | ok u =>
    cases u
    rw [openNameRun_runState_ok _ root s hv, openNameRun_runState_ok _ root s hv]
    rcases openBreakAt_approx stop n (openRunCall root) s with hi | he
    · refine .inr ⟨rfl, hi, ?_⟩
      unfold EvalM.IsIncompleteAt at hi
      rw [EvalM.bind_runState, hi]
    · left
      rw [EvalM.bind_runState, EvalM.bind_runState, he]

/-- After the received program passes the incoming check, replay its identified zero-input algorithm
    root if the ordinary run completes at the first production fuel. -/
def openRunRoot? (expr : Expr) : Option Algorithm := do
  let .ok () := checkIncomingProgram expr | failure
  let .algorithmExpr root := (identifyPropertyExpr expr).run' 0 | failure
  guard (Algorithm.acceptsZeroSuppliedArguments (wireToCaller { callStack := [preludeAlg] } root))
  guard (!((openNameRun (evalFuel initialFuel) root).runState EvalState.empty).1.isIncomplete)
  return root

/-- ONE BIT: whether the replay of the public run of `root` with the breakpoint `stop` at `initialFuel` stops. -/
def openReplayStops (root : Algorithm) (stop : EvalCall → EvalState → Bool) : Bool :=
  ((openNameRun (openBreakAt stop initialFuel) root).runState EvalState.empty).1.isIncomplete

/-- Whether the plain public run of `expr` reaches a call the breakpoint stops (`none` outside the observed domain). -/
def openRunStops (expr : Expr) (stop : EvalCall → EvalState → Bool) : Option Bool := do
  return openReplayStops (← openRunRoot? expr) stop

/-- A replay that does not stop returned the ordinary outcome and final state. -/
theorem openReplayStops_false (stop : EvalCall → EvalState → Bool) (n : Nat) (root : Algorithm) (s : EvalState)
    (h : ((openNameRun (openBreakAt stop n) root).runState s).1.isIncomplete = false) :
    (openNameRun (openBreakAt stop n) root).runState s = (openNameRun (evalFuel n) root).runState s := by
  rcases openNameRun_replay stop n root s with he | ⟨_, _, hrun⟩
  · exact he
  · rw [hrun] at h
    cases h

/-- A replay that stops, of an ordinary run that completes, stopped at the run's one recursive call: the root is
    admitted and, entered from the run's entry state, that call's ordinary answer completes and no ordinary derivation of
    it avoids the stop points. -/
theorem openReplayStops_true (stop : EvalCall → EvalState → Bool) (n : Nat) (root : Algorithm) (s : EvalState)
    (hord : ((openNameRun (evalFuel n) root).runState s).1.isIncomplete = false)
    (h : ((openNameRun (openBreakAt stop n) root).runState s).1.isIncomplete = true) :
    checkProgramAdmission (.algorithmExpr root) = .ok () ∧
      Completes (evalFuel n (openRunCall root)) s ∧
      ¬ AvoidingDerives stop n (openRunCall root) s ((evalFuel n (openRunCall root)).runState s) := by
  rcases openNameRun_replay stop n root s with he | ⟨hv, hi, _⟩
  · rw [he, hord] at h
    cases h
  · refine ⟨hv, ?_, (openBreakAt_stops_iff stop n (openRunCall root) s).1 hi⟩
    intro hinc
    have hrun : (openNameRun (evalFuel n) root).runState s = (.error .fuelExhausted, {}) := by
      rw [openNameRun_runState_ok _ root s hv, EvalM.bind_runState]
      unfold EvalM.IsIncompleteAt at hinc
      rw [hinc]
    rw [hrun] at hord
    cases hord

/-- What `openRunRoot?` guarantees: the ordinary public run of the accepted root at `initialFuel` completes. -/
theorem openRunRoot?_completes (expr : Expr) (root : Algorithm) (h : openRunRoot? expr = some root) :
    ((openNameRun (evalFuel initialFuel) root).runState EvalState.empty).1.isIncomplete = false := by
  unfold openRunRoot? at h
  split at h <;> try contradiction
  split at h
  · rename_i root' _
    by_cases hacc : Algorithm.acceptsZeroSuppliedArguments (wireToCaller { callStack := [preludeAlg] } root') = true
    · by_cases hinc : ((openNameRun (evalFuel initialFuel) root').runState EvalState.empty).1.isIncomplete = true
      · simp [hacc, hinc, guard, failure] at h
      · simp only [hacc, hinc, guard, Bool.not_false, ite_true] at h
        cases h
        exact Bool.eq_false_iff.mpr hinc
    · simp [hacc, guard, failure] at h
  · simp [failure] at h

/-- The observation's two answers, for every root it accepts: `false` — the replayed run IS the ordinary run (outcome and
    final state) — or `true` — the root is admitted and the replay stopped at its one recursive call, which no ordinary
    derivation avoiding the stop points derives from the run's entry state. -/
theorem openRunStops_spec (expr : Expr) (stop : EvalCall → EvalState → Bool) (root : Algorithm)
    (hroot : openRunRoot? expr = some root) :
    (openRunStops expr stop = some false ∧
        (openNameRun (openBreakAt stop initialFuel) root).runState EvalState.empty =
          (openNameRun (evalFuel initialFuel) root).runState EvalState.empty) ∨
      (openRunStops expr stop = some true ∧
        checkProgramAdmission (.algorithmExpr root) = .ok () ∧
          Completes (evalFuel initialFuel (openRunCall root)) EvalState.empty ∧
          ¬ AvoidingDerives stop initialFuel (openRunCall root) EvalState.empty
            ((evalFuel initialFuel (openRunCall root)).runState EvalState.empty)) := by
  have hord := openRunRoot?_completes expr root hroot
  have hrs : openRunStops expr stop = some (openReplayStops root stop) := by
    simp [openRunStops, hroot]
  cases hb : openReplayStops root stop with
  | false =>
    exact .inl ⟨by rw [hrs, hb], openReplayStops_false stop initialFuel root EvalState.empty hb⟩
  | true =>
    exact .inr ⟨by rw [hrs, hb], openReplayStops_true stop initialFuel root EvalState.empty hord hb⟩

/-! ## Ordered call entries of the same-fuel evaluator and its replay -/

open EvaluatorDialogue

/-- The state-and-outcome projection of the ordered interpreter is exactly the breakpoint evaluator. -/
theorem history_answer (stop : Stop) (n : Nat) (c : EvalCall) (s : EvalState) :
    (history stop n c s).answer = (openBreakAt stop n c).runState s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [openBreakAt_succ_runState]
    simp only [history]
    cases hs : stop c s with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, History.enter, Dialogue.walk_answer _ _ _ ih,
        body_run, normalizeIncomplete_runState]
      rcases (evalStep (openBreakAt stop n) c).runState s with ⟨o,t⟩
      cases o with
      | ok => rfl
      | error e => cases e <;> rfl

theorem ordinary_history_answer (n : Nat) (c : EvalCall) (s : EvalState) :
    (history (fun _ _ => false) n c s).answer = (evalFuel n c).runState s := by
  rw [history_answer, openBreakAt_never]

/-- At every fuel the replay observes exactly the ordinary entries through the first match,
    including its call, state and fuel. With no match it returns the ordinary outcome and state.
    At a match it returns the canonical incomplete outcome, even through an error handler. -/
theorem openBreakAt_ordered_prefix (stop : Stop) (n : Nat) (c : EvalCall) (s : EvalState) :
    let ordinary := history (fun _ _ => false) n c s
    let replay := history stop n c s
    (replay.entries, (openBreakAt stop n c).runState s) =
      match firstStop stop ordinary.entries with
      | none => (ordinary.entries, (evalFuel n c).runState s)
      | some prefixEntries => (prefixEntries, (.error .fuelExhausted, {})) := by
  dsimp only
  rw [← history_answer, ← ordinary_history_answer, history_prefix]
  unfold History.truncate
  cases firstStop stop (history (fun _ _ => false) n c s).entries <;> rfl

/-- The ordinary public run admits the root before it can enter the recursive evaluator. Admission reads no state, so
    an admitted root's entries start at the run's entry state. -/
noncomputable def ordinaryEntries (n : Nat) (root : Algorithm) (s : EvalState) : List Entry :=
  match checkProgramAdmission (.algorithmExpr root) with
  | .ok () => (history (fun _ _ => false) n (openRunCall root) s).entries
  | .error _ => []

/-- The actual observation used by the differential reports a stop exactly when the ordinary
    same-fuel public run entered a matching call. The root check excludes ordinary fuel exhaustion. -/
theorem openRunStops_firstStop (expr : Expr) (root : Algorithm) (stop : Stop)
    (hr : openRunRoot? expr = some root) :
    openRunStops expr stop =
      some (firstStop stop (ordinaryEntries initialFuel root EvalState.empty)).isSome := by
  have hc := openRunRoot?_completes expr root hr
  unfold openRunStops
  rw [hr]
  change some ((openNameRun (openBreakAt stop initialFuel) root).runState EvalState.empty).1.isIncomplete = _
  unfold ordinaryEntries
  cases hv : checkProgramAdmission (.algorithmExpr root) with
  | error e =>
    rw [openNameRun_runState_error _ _ _ _ hv] at hc ⊢
    simp [hc, firstStop]
  | ok u =>
    cases u
    rw [openNameRun_runState_ok _ _ _ hv, EvalM.bind_runState] at hc ⊢
    have replay := congrArg Prod.snd (openBreakAt_ordered_prefix stop initialFuel (openRunCall root) EvalState.empty)
    cases h : firstStop stop (history (fun _ _ => false) initialFuel (openRunCall root) EvalState.empty).entries with
    | none => simp only [h] at replay; rw [replay]; simp [hc]
    | some pre => simp only [h] at replay; rw [replay]; rfl

/-- info: 'KatLang.BreakpointReplay.openRunStops_firstStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openRunStops_firstStop

-- The axioms of the main theorems: the standard three only.
/-- info: 'KatLang.BreakpointReplay.openBreakAt_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openBreakAt_prefix

/-- info: 'KatLang.BreakpointReplay.openRunStops_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openRunStops_spec

-- The plain public run over the pure admission check, and `runResultM` as that run (through its
-- admission prefix `withAdmittedProgram`).
/-- info: 'KatLang.BreakpointReplay.openNameRun_runState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openNameRun_runState

/-- info: 'KatLang.BreakpointReplay.runResultM_eq_openNameRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_eq_openNameRun

end KatLang.BreakpointReplay
