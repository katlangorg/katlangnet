import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.EvaluatorCore

/-!
# R7-FU-01: the public-entry bridge for `runResultM`

`runResultM` (`lean/KatLang.lean`) checks the program as received, then identifies and validates
it before the root step, through `withAdmittedProgram`, the prefix it shares with the corpus
definitions of `runCountedM`. The value path calls `evalRunValue` and passes its result to `exportRunValue`. Its projections
`runResultWithState`/`runResult`/`runFlat` drop the state on an error, so every state claim here
is made over `(runResultM e rootRows).runState s`, for EVERY root-row input facts `rootRows`
(Q-42; a host-built tree passes none).

A ROOT WITH A MISSING INPUT (Q-42, owner decision of 2026-11-28) is still at most ONE root call.
A root whose parameter list requires a supplied argument never returns a value
(`missingRootInputsWith`): either the run fails with no evaluator call at all — the whole-root
report, or the first output row already requires an input — or it makes ONE call, the root's
earlier rows (`evalAlgOutputCountedCore` over the root with those rows), followed by the fixed
failure naming the requiring row's inputs. So the failure moved from before every row to the
first requiring row without changing the shape these laws rest on (`rootRun_shape`).

`runResultWith rec e rootRows` is `runResultM`'s body with the evaluator answer `rec` at its root
calls; `runResultM_is_production` pins `runResultM e rootRows = runResultWith evalUnbounded e rootRows`
by `rfl`, so any drift of `runResultM` breaks this module. Over it, with standard axioms only:

* **The public bridge** `public_bridge`: from EVERY entry state, the public run completes with
  `r` exactly when the SAME public composition over the total core (`evalFuel n`) completes with
  `r` at some fuel; `public_incomplete_iff`: the public outcome is the incomplete outcome exactly
  when it is incomplete at every fuel.
* **Public fuel laws**: `public_fuel_stable` (a completed public result — outcome AND final
  state — is identical at every larger fuel), `public_deterministic` (two completed fuels agree),
  `public_of_fuel` (a completed fuel result IS the public result).
* **The four-way case statement** `public_fuel_cases` over the fuel family (completed value,
  completed ordinary failure, incomplete at `n` but completing later, incomplete at every fuel),
  phrased through ONE predicate `Incomplete`: the outcome is `EvalOutcome.incomplete`, which is
  neither a value nor an `Error` (Constitution RUN-03). A completed ordinary failure is therefore
  complete by its type (`failure_not_incomplete`), and its case needs no premise saying so. The
  bridge proofs also use the core's normal-form laws.

THE PREFIX. Identification (`identifyPropertyExpr`) and root wiring (`wireToCaller`) are total
since FG-I1, validation (`validateExplicitParamOutputInvariantExpr` → `validate*Tree`, `aliasCount`,
`staticChain` and the host-provenance scan) since E-6 Tier 2 (November 2026), and so is the incoming
check of the program as received (`validateIncomingProgram`, owner decision of 2026-12-07,
option 2). The theorems below were proved PARAMETRIC in the prefix and stay so: the proofs never
unfold it, they case-split on whatever outcome and state the incoming check and the validator yield
and whatever tree identification yields (`runResultWith_oneCall`), and they assume no reachable-state, address or admission premise. What
validation DOES is `ValidationFrame`: it is the lift of the pure public admission check
`checkProgramAdmission`, translated by `AdmissionViolation.toError`, so it returns that check's
translated outcome and its entry state (`validate_runState`), fails only with a `ValidatorError`
and never yields the incomplete outcome (`validate_frame`, `validate_never_incomplete`), and its
outcome does not depend on the entry state (`validate_state_independent`); for every evaluator
answer the composition is the root step from the entry state or the error of the check's
violation with that state (`runResultWith_split_pure`); identification keeps the root constructor
(`identify_root_shape`); and the public run keeps the address invariant from every `Inv` entry
state (`public_inv`, `public_inv_from_empty`). What identification and root wiring do to identities is
`CallableIdentityProvenance` § Entry and preparation.

NOT claimed here: the admitted set (which trees validation accepts — `AdmittedSet`, E-6 Tier 3,
with the public run over it: `public_refused`, `public_admitted`, `public_incomplete_iff_root`);
any entry-state invariant at the public root call beyond `Inv`; that a public incomplete outcome means
divergence (in the kernel it means that the root call is incomplete at every fuel from the ENTRY
state — validation never yields it and returns its entry state; no entry state can re-raise a
stored one, because a cell stores only a completed `Except Error`); transitive opacity-freedom in
core (since E-6 Tier 3 no KatLang constant on the path is opaque — the leaves and the `Repr`
printers are total — but `reprStr` still runs core's `partial` layout `Std.Format.pretty`). Not a
Lean/C# claim
and not a relation to the retired `partial` evaluator. The incomplete STATES are unrelated
(production keeps its entry state, the core forgets it), so incomplete runs are related by
outcome only.
-/

namespace KatLang.PublicRunBridge

/-- THE ONE PREDICATE through which the public laws read incompletion: the run established
    neither a value nor an error (Constitution RUN-03). `incomplete_iff` exposes the constructor
    to the proofs. -/
def Incomplete {α : Type} (o : EvalOutcome α) : Prop := o = .incomplete

theorem incomplete_iff {α : Type} (o : EvalOutcome α) : Incomplete o ↔ o = .incomplete :=
  Iff.rfl

/-- **Every ordinary failure is a completed outcome.** No `Error` denotes incompletion. -/
theorem failure_not_incomplete {α : Type} (err : Error) : ¬ Incomplete (.error err : EvalOutcome α) :=
  fun h => by cases h

/-- Every completed value or failure (`EvalOutcome.ofExcept`) is a completed outcome. -/
theorem completed_not_incomplete {α : Type} (outcome : Except Error α) :
    ¬ Incomplete (.ofExcept outcome : EvalOutcome α) := by
  cases outcome <;> exact fun h => by cases h

/-- `runResultM`'s body, its admission prefix `withAdmittedProgram` unfolded, with the evaluator
    answer `rec` at its root call: the run-value call `evalRunValue`, written in both value
    branches, or the earlier rows of a root with a missing input (`missingRootInputsWith`, Q-42). -/
def runResultWith (rec : EvalRec) (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result := do
  validateIncomingProgram e
  let e := (identifyPropertyExpr e).run' 0
  validateExplicitParamOutputInvariantExpr e
  let ctx : EvalCtx := { callStack := [preludeAlg] }
  match e with
  | .algorithmExpr a =>
      let wired := wireToCaller ctx a
      if Algorithm.acceptsZeroSuppliedArguments wired then
        exportRunValue (<- rec.evalRunValue e ctx [])
      else
        missingRootInputsWith (fun root => rec.evalAlgOutputCountedCore root ctx []) wired rootRows
  | _ => exportRunValue (<- rec.evalRunValue e ctx [])

/-- **Drift pin.** The public entry IS the composition over production, for every root-row facts. -/
theorem runResultM_is_production (e : Expr) (rootRows : RootRowInputs) :
    runResultM e rootRows = runResultWith evalUnbounded e rootRows := rfl

/-! ## One root call

A composition `f : EvalRec → EvalM α` is ONE-CALL at an entry state when its run there either does
not depend on the evaluator answer at all, or is exactly one call `c` from some state `t` followed
by a fixed continuation `k`. The witnesses (`c`, `k`, `t`) are whatever the prefix produced;
nothing about them is known or needed. -/

def OneCallAt {α : Type} (f : EvalRec → EvalM α) (s : EvalState) : Prop :=
  (∀ rec rec' : EvalRec, (f rec).runState s = (f rec').runState s) ∨
  ∃ (c : EvalCall) (k : c.Ret → EvalM α) (t : EvalState),
    ∀ rec : EvalRec, (f rec).runState s = (rec c >>= k).runState t

/-- The bind lemma: one production call followed by a fixed continuation completes with `r`
    exactly when the same composition over the core completes with `r` at some fuel. -/
theorem bind_bridge {α : Type} (c : EvalCall) (k : c.Ret → EvalM α) (t : EvalState)
    (r : EvalOutcome α × EvalState) :
    ((evalUnbounded c >>= k).runState t = r ∧ ¬ Incomplete r.1) ↔
    ∃ n, (evalFuel n c >>= k).runState t = r ∧ ¬ Incomplete r.1 := by
  constructor
  · rintro ⟨hr, hc⟩
    by_cases hp : ProductionCompletes (evalUnbounded c) t
    · obtain ⟨n, hn, -⟩ := (production_completes_iff c t _).1 ⟨rfl, hp⟩
      refine ⟨n, ?_, hc⟩
      rw [EvalM.bind_runState, hn, ← EvalM.bind_runState]; exact hr
    · rw [EvalM.bind_runState, production_incomplete_state c t hp] at hr
      exact absurd (by rw [← hr]; rfl) hc
  · rintro ⟨n, hr, hc⟩
    by_cases hn : Completes (evalFuel n c) t
    · have hp := (production_completes_iff c t _).2 ⟨n, rfl, hn⟩
      refine ⟨?_, hc⟩
      rw [EvalM.bind_runState, hp.1, ← EvalM.bind_runState]; exact hr
    · have hi : (evalFuel n c).runState t = (.incomplete, {}) := Classical.not_not.mp hn
      rw [EvalM.bind_runState, hi] at hr
      exact absurd (by rw [← hr]; rfl) hc

/-- A one-call composition bridges production and the core. -/
theorem oneCall_bridge {α : Type} (f : EvalRec → EvalM α) (s : EvalState) (h : OneCallAt f s)
    (r : EvalOutcome α × EvalState) :
    ((f evalUnbounded).runState s = r ∧ ¬ Incomplete r.1) ↔
    ∃ n, (f (evalFuel n)).runState s = r ∧ ¬ Incomplete r.1 := by
  rcases h with hind | ⟨c, k, t, hcall⟩
  · constructor
    · rintro ⟨hr, hc⟩; exact ⟨0, (hind _ _).trans hr, hc⟩
    · rintro ⟨n, hr, hc⟩; exact ⟨(hind _ _).trans hr, hc⟩
  · simp only [hcall]
    exact bind_bridge c k t r

/-- A completed one-call result at fuel `n` is the same at every larger fuel. -/
theorem oneCall_fuel_stable {α : Type} (f : EvalRec → EvalM α) (s : EvalState) (h : OneCallAt f s)
    {n m : Nat} (hnm : n ≤ m) (hc : ¬ Incomplete ((f (evalFuel n)).runState s).1) :
    (f (evalFuel m)).runState s = (f (evalFuel n)).runState s := by
  rcases h with hind | ⟨c, k, t, hcall⟩
  · exact hind _ _
  · rw [hcall, hcall] at *
    by_cases hn : Completes (evalFuel n c) t
    · rw [EvalM.bind_runState, EvalM.bind_runState, completed_stable hnm c t hn]
    · have hi : (evalFuel n c).runState t = (.incomplete, {}) := Classical.not_not.mp hn
      rw [EvalM.bind_runState, hi] at hc
      exact absurd rfl hc

/-- The root step of `runResultWith`: wiring, the zero-supply gate and the root call. -/
def rootRun (rec : EvalRec) (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  let ctx : EvalCtx := { callStack := [preludeAlg] }
  match e with
  | .algorithmExpr a =>
      let wired := wireToCaller ctx a
      if Algorithm.acceptsZeroSuppliedArguments wired then
        rec.evalRunValue e ctx [] >>= exportRunValue
      else
        missingRootInputsWith (fun root => rec.evalAlgOutputCountedCore root ctx []) wired rootRows
  | _ => rec.evalRunValue e ctx [] >>= exportRunValue

theorem runResultWith_split (rec : EvalRec) (e : Expr) (rootRows : RootRowInputs) :
    runResultWith rec e rootRows =
      validateIncomingProgram e >>= fun _ =>
        validateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
          rootRun rec ((identifyPropertyExpr e).run' 0) rootRows := by
  unfold runResultWith rootRun
  generalize (identifyPropertyExpr e).run' 0 = e'
  cases e' <;> rfl

/-- **A ROOT WITH A MISSING INPUT IS AT MOST ONE CALL (Q-42).** The failing root step either makes
    no evaluator call — no requiring row (the whole-root report), or the first output row already
    requires an input — or is ONE call, the root's earlier rows, followed by the fixed failure that
    names the requiring row's inputs. -/
theorem missingRootInputsWith_shape (wired : Algorithm) (rootRows : RootRowInputs) (ctx : EvalCtx) :
    (∀ rec rec' : EvalRec,
      (missingRootInputsWith (fun root => rec.evalAlgOutputCountedCore root ctx []) wired rootRows : EvalM Result) =
        missingRootInputsWith (fun root => rec'.evalAlgOutputCountedCore root ctx []) wired rootRows) ∨
    ∃ (c : EvalCall) (k : c.Ret → EvalM Result), ∀ rec : EvalRec,
      missingRootInputsWith (fun root => rec.evalAlgOutputCountedCore root ctx []) wired rootRows = rec c >>= k := by
  unfold missingRootInputsWith
  generalize rootRowGate? wired rootRows = gate
  rcases gate with _ | ⟨earlier, names⟩
  · exact .inl (fun _ _ => rfl)
  · cases earlier with
    | nil => exact .inl (fun _ _ => rfl)
    | cons row rest =>
      exact .inr ⟨.evalAlgOutputCountedCore (Algorithm.withOutput (row :: rest) wired) ctx [],
        fun _ => .error (Error.unresolvedImplicitParams names), fun _ => rfl⟩

/-- **A root with a missing input never returns a value (Q-42):** whatever its rows and facts, and
    whatever the evaluator answers for its earlier rows, the failing root step's outcome is an
    error. Earlier independent rows run for their failures only; no partial output is returned. -/
theorem missingRootInputsWith_never_ok (evalRows : Algorithm → EvalM CountedResult) (wired : Algorithm)
    (rootRows : RootRowInputs) (s : EvalState) (r : Result) :
    ((missingRootInputsWith evalRows wired rootRows : EvalM Result).runState s).1 ≠ .ok r := by
  unfold missingRootInputsWith
  generalize rootRowGate? wired rootRows = gate
  rcases gate with _ | ⟨earlier, names⟩
  · intro h; cases h
  · cases earlier with
    | nil => intro h; cases h
    | cons row rest =>
      simp only []
      rw [EvalM.bind_runState]
      rcases (evalRows (Algorithm.withOutput (row :: rest) wired)).runState s with ⟨o, t⟩
      cases o <;> (intro h; cases h)

/-- **No facts, no gate.** A run that states no root-row input facts — every host-built tree —
    has no requiring row, whatever its root. -/
theorem rootRowGate?_no_facts (wired : Algorithm) : rootRowGate? wired [] = none := by
  unfold rootRowGate?
  dsimp only
  by_cases h : (([] : RootRowInputs).length != (Algorithm.output wired).length) = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; rfl

/-- **The host-built contract is the former one (Q-42).** With no facts, a root that still
    requires a supplied argument is reported whole — every parameter, by no evaluator call at
    all — exactly the report made before any row since before the decision. So `runResultM e`
    is, for every tree, what it was. -/
theorem missingRootInputsWith_no_facts {α : Type} (evalRows : Algorithm → EvalM CountedResult)
    (wired : Algorithm) :
    (missingRootInputsWith evalRows wired [] : EvalM α) =
      .error (Error.unresolvedImplicitParams (Algorithm.params wired)) := by
  unfold missingRootInputsWith
  rw [rootRowGate?_no_facts]

/-- The root step is one call, or does not depend on the evaluator answer (the gate refused). -/
theorem rootRun_shape (e : Expr) (rootRows : RootRowInputs) :
    (∀ rec rec' : EvalRec, rootRun rec e rootRows = rootRun rec' e rootRows) ∨
    ∃ (c : EvalCall) (k : c.Ret → EvalM Result), ∀ rec : EvalRec, rootRun rec e rootRows = rec c >>= k := by
  by_cases ha : ∃ a, e = .algorithmExpr a
  · obtain ⟨a, rfl⟩ := ha
    by_cases hz : Algorithm.acceptsZeroSuppliedArguments (wireToCaller { callStack := [preludeAlg] } a) = true
    -- The root call is the ONE run-value call `evalRunValue` (issue #204: the root's output assembled,
    -- then materialized, inside that call), followed by the export check.
    · exact .inr ⟨.evalRunValue (.algorithmExpr a) { callStack := [preludeAlg] } [], exportRunValue,
        fun rec => by simp only [rootRun, hz, ite_true]; rfl⟩
    -- A root with a missing input (Q-42): no call, or the one call of its earlier rows.
    · rcases missingRootInputsWith_shape (wireToCaller { callStack := [preludeAlg] } a) rootRows
          { callStack := [preludeAlg] } with hind | ⟨c, k, hcall⟩
      · exact .inl (fun rec rec' => by simp only [rootRun, hz]; exact hind rec rec')
      · exact .inr ⟨c, k, fun rec => by simp only [rootRun, hz]; exact hcall rec⟩
  · refine .inr ⟨.evalRunValue e { callStack := [preludeAlg] } [], exportRunValue, fun rec => ?_⟩
    cases e <;> first
      | rfl
      | exact absurd ⟨_, rfl⟩ ha

/-- `runResultWith` is one-call at every entry state, for every expression: the prefix's outcome
    and state are case-split, never computed. -/
theorem runResultWith_oneCall (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    OneCallAt (fun rec => runResultWith rec e rootRows) s := by
  have hsplit : ∀ rec : EvalRec, (runResultWith rec e rootRows).runState s =
      match (validateIncomingProgram e).runState s with
      | (.error err, t₀) => (.error err, t₀)
      | (.incomplete, t₀) => (.incomplete, t₀)
      | (.ok _, t₀) =>
        match (validateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0)).runState t₀ with
        | (.ok _, t) => (rootRun rec ((identifyPropertyExpr e).run' 0) rootRows).runState t
        | (.error err, t) => (.error err, t)
        | (.incomplete, t) => (.incomplete, t) := fun rec => by
    rw [runResultWith_split, EvalM.bind_runState]
    rcases (validateIncomingProgram e).runState s with ⟨o₀, t₀⟩
    cases o₀ with
    | error => rfl
    | incomplete => rfl
    | ok =>
      dsimp only
      rw [EvalM.bind_runState]
      rcases (validateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0)).runState t₀ with ⟨o, t⟩
      cases o <;> rfl
  unfold OneCallAt
  simp only [hsplit]
  generalize (identifyPropertyExpr e).run' 0 = e'
  generalize (validateIncomingProgram e).runState s = v₀
  rcases v₀ with ⟨o₀, t₀⟩
  cases o₀ with
  | error err => exact .inl (fun _ _ => rfl)
  | incomplete => exact .inl (fun _ _ => rfl)
  | ok _ =>
  dsimp only
  generalize (validateExplicitParamOutputInvariantExpr e').runState t₀ = v
  rcases v with ⟨o, t⟩
  cases o with
  | error err => exact .inl (fun _ _ => rfl)
  | incomplete => exact .inl (fun _ _ => rfl)
  | ok u =>
    rcases rootRun_shape e' rootRows with hind | ⟨c, k, hcall⟩
    · exact .inl (fun rec rec' => by simp only [hind rec rec'])
    · exact .inr ⟨c, k, t, fun rec => by simp only [hcall rec]⟩

/-! ## The public bridge -/

/-- **THE PUBLIC BRIDGE.** From every entry state, the public run completes with `r` (outcome AND
    final state) exactly when the same public composition over the total core completes with `r`
    at some fuel. Parametric in the prefix. -/
theorem public_bridge (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (r : EvalOutcome Result × EvalState) :
    ((runResultM e rootRows).runState s = r ∧ ¬ Incomplete r.1) ↔
    ∃ n, (runResultWith (evalFuel n) e rootRows).runState s = r ∧ ¬ Incomplete r.1 :=
  oneCall_bridge (fun rec => runResultWith rec e rootRows) s (runResultWith_oneCall e rootRows s) r

/-- The public outcome is incomplete exactly when the core composition is incomplete at every
    fuel. In the kernel this is NOT divergence: see the module header. -/
theorem public_incomplete_iff (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    Incomplete ((runResultM e rootRows).runState s).1 ↔
    ∀ n, Incomplete ((runResultWith (evalFuel n) e rootRows).runState s).1 := by
  constructor
  · intro hp n
    apply Classical.byContradiction
    intro hn
    have h := (public_bridge e rootRows s _).2 ⟨n, rfl, hn⟩
    exact h.2 (by rw [← h.1]; exact hp)
  · intro hall
    apply Classical.byContradiction
    intro hp
    obtain ⟨n, hn, hc⟩ := (public_bridge e rootRows s _).1 ⟨rfl, hp⟩
    exact hc (by rw [← hn]; exact hall n)

/-- A completed result at fuel `n` IS the public result. -/
theorem public_of_fuel (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n : Nat)
    (hc : ¬ Incomplete ((runResultWith (evalFuel n) e rootRows).runState s).1) :
    (runResultM e rootRows).runState s = (runResultWith (evalFuel n) e rootRows).runState s :=
  ((public_bridge e rootRows s _).2 ⟨n, rfl, hc⟩).1

/-- **Public fuel stability.** A completed public composition at fuel `n` has the same outcome
    AND final state at every larger fuel. -/
theorem public_fuel_stable (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {n m : Nat} (hnm : n ≤ m)
    (hc : ¬ Incomplete ((runResultWith (evalFuel n) e rootRows).runState s).1) :
    (runResultWith (evalFuel m) e rootRows).runState s = (runResultWith (evalFuel n) e rootRows).runState s :=
  oneCall_fuel_stable (fun rec => runResultWith rec e rootRows) s (runResultWith_oneCall e rootRows s) hnm hc

/-- **Public determinism.** Two completed fuels give the same outcome and final state. -/
theorem public_deterministic (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n m : Nat)
    (hn : ¬ Incomplete ((runResultWith (evalFuel n) e rootRows).runState s).1)
    (hm : ¬ Incomplete ((runResultWith (evalFuel m) e rootRows).runState s).1) :
    (runResultWith (evalFuel n) e rootRows).runState s = (runResultWith (evalFuel m) e rootRows).runState s :=
  (public_of_fuel e rootRows s n hn).symm.trans (public_of_fuel e rootRows s m hm)

/-! ## The four-way case statement over the fuel family -/

/-- The public composition over the core at fuel `n`, from `s`. -/
abbrev atFuel (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n : Nat) : EvalOutcome Result × EvalState :=
  (runResultWith (evalFuel n) e rootRows).runState s

/-- The four cases of the fuel family at fuel `n`. Only `Incomplete` reads the incomplete
    representation. -/
inductive FuelCase (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n : Nat) : Prop where
  /-- completed with a value -/
  | value (v : Result) (t : EvalState) (h : atFuel e rootRows s n = (.ok v, t))
  /-- completed with an ordinary failure: ANY `Error`, with no premise excluding one -/
  | failure (err : Error) (t : EvalState) (h : atFuel e rootRows s n = (.error err, t))
  /-- incomplete at `n`, completed at some larger fuel -/
  | incompleteAt (h : Incomplete (atFuel e rootRows s n).1) (m : Nat) (hnm : n < m)
      (hm : ¬ Incomplete (atFuel e rootRows s m).1)
  /-- incomplete at every fuel -/
  | incompleteEverywhere (h : ∀ m, Incomplete (atFuel e rootRows s m).1)

/-- Every fuel falls in one of the four cases. -/
theorem public_fuel_cases (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n : Nat) : FuelCase e rootRows s n := by
  by_cases hn : Incomplete (atFuel e rootRows s n).1
  · by_cases hall : ∀ m, Incomplete (atFuel e rootRows s m).1
    · exact .incompleteEverywhere hall
    · obtain ⟨m, hm⟩ := Classical.not_forall.mp hall
      have hnm : n < m := by
        rcases Nat.lt_or_ge n m with h | h
        · exact h
        · exact absurd hn (by
            show ¬ Incomplete ((runResultWith (evalFuel n) e rootRows).runState s).1
            rw [public_fuel_stable e rootRows s h hm]; exact hm)
      exact .incompleteAt hn m hnm hm
  · generalize hr : atFuel e rootRows s n = r at hn
    rcases r with ⟨o, t⟩
    cases o with
    | ok v => exact .value v t hr
    | error err => exact .failure err t hr
    | incomplete => exact absurd rfl hn

/-- The cases are exclusive: a completed fuel is never incomplete everywhere. -/
theorem fuelCase_completed_not_everywhere (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n : Nat)
    (hn : ¬ Incomplete (atFuel e rootRows s n).1) : ¬ ∀ m, Incomplete (atFuel e rootRows s m).1 :=
  fun hall => hn (hall n)

/-- What each case says about the public run. -/
theorem public_of_value (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n : Nat) (v : Result) (t : EvalState)
    (h : atFuel e rootRows s n = (.ok v, t)) : (runResultM e rootRows).runState s = (.ok v, t) := by
  have h' : (runResultWith (evalFuel n) e rootRows).runState s = (.ok v, t) := h
  rw [public_of_fuel e rootRows s n (by rw [h']; intro hi; cases hi), h']

theorem public_of_failure (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (n : Nat) (err : Error) (t : EvalState)
    (h : atFuel e rootRows s n = (.error err, t)) :
    (runResultM e rootRows).runState s = (.error err, t) := by
  have h' : (runResultWith (evalFuel n) e rootRows).runState s = (.error err, t) := h
  rw [public_of_fuel e rootRows s n (by rw [h']; exact failure_not_incomplete err), h']

theorem public_of_incompleteAt (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (m : Nat)
    (hm : ¬ Incomplete (atFuel e rootRows s m).1) : (runResultM e rootRows).runState s = atFuel e rootRows s m :=
  public_of_fuel e rootRows s m hm

theorem public_of_incompleteEverywhere (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : ∀ m, Incomplete (atFuel e rootRows s m).1) : Incomplete ((runResultM e rootRows).runState s).1 :=
  (public_incomplete_iff e rootRows s).2 h

end KatLang.PublicRunBridge
