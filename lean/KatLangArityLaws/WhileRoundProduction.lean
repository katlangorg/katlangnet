import Lean
import KatLangArityLaws.EvaluatorCore
import KatLangArityLaws.EvaluatorCacheLaws
import KatLangArityLaws.EvaluatorDiscipline
import KatLangArityLaws.WhileRound
import KatLangArityLaws.NeedControl
import KatLangArityLaws.DetachedEvaluation

open KatLang KatLang.EvaluatorCore KatLang.WhileRoundLaws
open Lean.Order

/-!
# CF-4: the condition-first round at the production evaluator (S6c, October 2026)

`KatLangArityLaws/WhileRound.lean` proves the row CONTROL of a `while` round
(`WhileRound.conditionFirst`) for every row-forming capability `form`. This module connects that
control to the production evaluator: the activated-body boundary the evaluator installs, the
ordinary row formation it passes, and the production operations themselves.

* **The activated-body boundary** (`ActivatedBody.readRows`, the one TOTAL setup shared by
  `evalAlgOutputSlots` and `whileVerdictSlots`). The body checks are state-free and fail before
  anything else (`readRows_check_fails`: no entry, no row); a builtin body is the bare builtin
  refusal, from the entry state (`readRows_builtin`); otherwise the body is ENTERED ONCE and the
  rest of the run IS the
  reader over the ONE closure `form pushed env` from the entered state (`readRows_entered`), so
  the run depends on `form` only at that one context and environment
  (`readRows_uses_one_context`). `enterAlgorithmBody` never fails, allocates no cell, keeps the
  parameter cells (`needEnv`), binding context and property cache, and records at most one
  lexical activation (`enter_run`, `entered_*`).
* **Ordinary row formation** (`formOutputRow_is_counted_row`): the production `formOutputRow` IS
  one production `evalCounted` followed by the existing row rule `OutputRows.items` — an exact
  equation, no completion premise (the R7 delegation equation). Its outcome/state are those of
  `evalCounted`, errors unchanged (`formOutputRow_run`).
* **Finite use** (`Finite`, `FuelReached`, `production_eq_of_step`): every sequential
  computation over the evaluator answer is finite (`Sequential.fuelReached`, `Sequential.finite`,
  from its ordered dialogue: `EvaluatorCore` § Finite use), every call's body among them
  (`finite_of_step`), and so is every computation the combinators below compose from finite
  components. The CONVERSE of `production_unfolds` holds at every step equation: wherever the
  body over production completes, production completes with the same outcome AND state
  (`production_eq_of_step`, `EvaluatorCore.production_folds` read through the equation; the
  original statement with a `Finite` body is `production_eq_of_finite`).
  Hence `whileVerdictSlots_production` / `evalAlgOutputSlots_production`: production completes iff
  its activated-body run over the production row formation does, and then they are EQUAL.
* **Production CF laws** (`production_cf1_false_skips_earlier_rows`, `…cf2…`, `…cf5…`,
  `production_cf_all_rows_empty_no_flag`, `production_check_failure_reaches_no_row`,
  `production_builtin_body_refused`): the existing row-control theorems composed with the boundary,
  stated about the production `whileVerdictSlots`, with the rows formed by the production
  `formOutputRow` in the ONE entered context.
* **The round's dispatch** (`runNeedWhileRound_user`, `…_family`, `…_builtin`, `…_alias`, and
  `runNeedWhileRound_run_iff`, `…_normalized`): a production round is the ONE dispatcher
  `runNeedStepWith` — binder or family dispatch, then exactly ONE production `whileVerdictSlots` of
  the bound/selected body (no second dispatch, no second body for the transitions) — or the atomic
  builtin route, or one alias resolution. A completed round is its dispatch (`production_unfolds`),
  a completed dispatch is the round (`runNeedWhileRound_folds` and its four shape forms,
  `production_folds`), and with no premise the two are equal up to the normalization of
  incompleteness (`production_fixpoint`). The binder and family channels are finite
  (`finite_bindNeedPatterns`, `finite_bindUserHead`, `finite_selectNeedFamilyBranch`). Each is an
  equation about ONE round.
* **Shared cells** (`needBindingContext_run`, `completed_cell_reused_after`): the entered context's
  parameter cells are the binder's addresses; a cell completed during discovery stays completed
  with the same outcome through every later production run (`ProductionDiscipline`), and its
  production demand then returns that outcome without evaluating anything.
* **Shared caches, separately** (`cacheKey_exported_context_free`, `cacheKey_local_invocation_free`,
  `cacheKey_retained_owner_context`, `cacheKey_same_inputs`, `property_cache_hit_production`,
  `published_entry_survives`, `exported_publication_reused`): an exported key is scoped by its
  OWNING INVOCATION (the inner-property lifetime rule: the nearest actual call of its declaring
  chain, the run where there is none) and ignores the access context; a local-only key with a
  retained declaring-owner context ignores the access context; equal explicit inputs give equal
  keys; the production property access returns a published entry without evaluating; Q-37
  published entries survive every later production run; so an EXPORTED binding published during
  discovery is reused by every later read of the SAME round (the same owning invocation).

LOCAL-only reuse across rows is `local_publication_reused` here, with its owner-context premise, and
that premise is derived from the intervening production operations in
`KatLangArityLaws/OwnerContextStability.lean` (which imports this module).

NOT claimed here (open): that every ordinary expression evaluation routes its property reads
through `evalZeroArgPropertyAccessCounted` with the same key inputs (evaluator internals); key
injectivity; the round's raw (unnormalized) equation where neither side completes (an incomplete
production round keeps its entry state, the dispatch may keep another); whole-run
heap/cache refinement, reachable-state / active-cell discipline, termination and R7; anything
about C# (budgets, cancellation, host effects, random draws, async suspension, planning).

The `.whileBuiltin` and `.repeatBuiltin` drivers over these rounds, an atomic production subcall
each, are `KatLangArityLaws/FiniteLoopCorrespondence.lean` (FG-L1), which also states the `repeat`
round's dispatch in both directions and compares a step with the ordinary call over the fuel chain.
-/

namespace KatLang.WhileRoundProduction

/-! ## 1. The activated-body boundary -/

/-- The body checks pass (state-free). -/
def Passes (a : Algorithm) : Prop := ∀ s, (ActivatedBody.check a).runState s = (.ok (), s)

/-- The body checks fail with `e` (state-free). -/
def Fails (a : Algorithm) (e : Error) : Prop := ∀ s, (ActivatedBody.check a).runState s = (.error e, s)

theorem check_duplicate (a : Algorithm) (n : Ident) (h : a.findDuplicatePropName = some n) :
    Fails a (Error.duplicateProperty n) := by
  intro s; simp only [ActivatedBody.check, ActivatedBody.admissionError?, h]; rfl

theorem check_conditional (a : Algorithm) (err : Error) (hd : a.findDuplicatePropName = none)
    (hc : conditionalValueAccessError? "conditional" a = some err) : Fails a err := by
  intro s; simp only [ActivatedBody.check, ActivatedBody.admissionError?, hd, hc]; rfl

theorem check_missing_output (p : Option ScopeCtx) (pp : List ParameterPattern) (o : List Expr)
    (pr : List PropDef) (d : Option PropertyIdentity)
    (hd : (Algorithm.mk p pp o pr [] d).findDuplicatePropName = none)
    (hc : conditionalValueAccessError? "conditional" (Algorithm.mk p pp o pr [] d) = none) :
    Fails (Algorithm.mk p pp o pr [] d) (Error.missingOutput .own) := by
  intro s; simp only [ActivatedBody.check, ActivatedBody.admissionError?, hd, hc]; rfl

/-- A user body with written output and no duplicate property passes the checks. -/
theorem check_user_passes (p : Option ScopeCtx) (pp : List ParameterPattern) (o : List Expr)
    (pr : List PropDef) (e : Expr) (rows : List Expr) (d : Option PropertyIdentity)
    (hd : (Algorithm.mk p pp o pr (e :: rows) d).findDuplicatePropName = none)
    (hc : conditionalValueAccessError? "conditional" (Algorithm.mk p pp o pr (e :: rows) d) = none) :
    Passes (Algorithm.mk p pp o pr (e :: rows) d) := by
  intro s; simp only [ActivatedBody.check, ActivatedBody.admissionError?, hd, hc]; rfl

/-- The checks are state-free: they pass or fail with one error, whatever the state. -/
theorem check_dichotomy (a : Algorithm) : Passes a ∨ ∃ e, Fails a e := by
  cases hd : a.findDuplicatePropName with
  | some n => exact .inr ⟨_, check_duplicate a n hd⟩
  | none =>
    cases hc : conditionalValueAccessError? "conditional" a with
    | some err => exact .inr ⟨_, check_conditional a err hd hc⟩
    | none =>
      cases a with
      | mk p pp o pr out d =>
        cases out with
        | nil => exact .inr ⟨_, check_missing_output p pp o pr d hd hc⟩
        | cons e rows => exact .inl (check_user_passes p pp o pr e rows d hd hc)
      | _ => left; intro s; simp only [ActivatedBody.check, ActivatedBody.admissionError?, hd, hc]; rfl

/-- Whether a body entry that is NOT a call records a lexical activation (`enterAlgorithmBody`
    without the invocation mark): a body with parameters or a local-only property does; a
    parameterless body of exported members does not. -/
def recordsActivation (a : Algorithm) : Bool :=
  !(a.params.isEmpty && a.props.all (fun p => p.exposure.isExported))

/-- Whether ONE body entry made in `ctx` records a lexical activation: EVERY ACTUAL CALL does
    (INNER-PROPERTY LIFETIME: the entry context carries the invocation mark,
    `EvalCtx.enteringInvocation`), and any other entry exactly when `recordsActivation`. -/
def entryRecords (a : Algorithm) (ctx : EvalCtx) : Bool :=
  ctx.enteringInvocation || recordsActivation a

theorem entryRecords_of_records {a : Algorithm} (ctx : EvalCtx) (h : recordsActivation a = true) :
    entryRecords a ctx = true := by
  simp [entryRecords, h]

theorem entryRecords_of_invocation (a : Algorithm) {ctx : EvalCtx} (h : ctx.enteringInvocation = true) :
    entryRecords a ctx = true := by
  simp [entryRecords, h]

/-- Outside a call the entry records exactly when `recordsActivation`. -/
theorem entryRecords_unmarked (a : Algorithm) {ctx : EvalCtx} (h : ctx.enteringInvocation = false) :
    entryRecords a ctx = recordsActivation a := by
  simp [entryRecords, h]

/-- The activation record ONE body entry appends: the parameters' values and CELLS from the
    entry context (no cell is copied or allocated), its binding context, and whether an actual
    call made the entry (`ParameterActivation.ownsInvocation`). -/
def enteredActivation (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) : ParameterActivation :=
  { values := env.filter (fun b => a.params.contains b.fst)
    needs := ctx.needEnv.filter (fun b => a.params.contains b.fst)
    bindingContext := ctx.bindingContext
    ownsInvocation := ctx.enteringInvocation }

/-- The context ONE body entry returns. -/
def enteredCtx (a : Algorithm) (ctx : EvalCtx) (s : EvalState) : EvalCtx :=
  if entryRecords a ctx then
    { ctx.push a with headScope := some (a.asScopeCtx.withActivation s.lexicalActivations.size) }
  else ctx.push a

/-- The state ONE body entry leaves. -/
def enteredState (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) : EvalState :=
  if entryRecords a ctx then
    { s with lexicalActivations := s.lexicalActivations.push (enteredActivation a ctx env) }
  else s

/-- **Body entry** (`enterAlgorithmBody`): it never fails; it returns `enteredCtx` and leaves
    `enteredState`. -/
theorem enter_run (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (enterAlgorithmBody a ctx env).runState s = (.ok (enteredCtx a ctx s), enteredState a ctx env s) := by
  unfold enterAlgorithmBody enteredCtx enteredState entryRecords recordsActivation
  cases hinv : ctx.enteringInvocation with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Bool.true_or, ite_true]
    simp only [recordParameterActivation]
    rfl
  | false =>
    cases h : (a.params.isEmpty && a.props.all (fun p => p.exposure.isExported)) with
    | true =>
      simp only [Bool.not_false, Bool.true_and, Bool.and_assoc, h, ite_true, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ite_false]
      rfl
    | false =>
      simp only [Bool.not_false, Bool.true_and, Bool.and_assoc, h, Bool.false_eq_true, ite_false, Bool.false_or,
        ite_true]
      simp only [recordParameterActivation]
      rfl

/-- The entered context keeps the parameter cells and the binding context of the entry context:
    rows read the cells the binder bound, never fresh copies. -/
theorem entered_needEnv (a : Algorithm) (ctx : EvalCtx) (s : EvalState) :
    (enteredCtx a ctx s).needEnv = ctx.needEnv ∧
    (enteredCtx a ctx s).bindingContext = ctx.bindingContext ∧
    (enteredCtx a ctx s).callStack = a :: ctx.callStack := by
  unfold enteredCtx; split <;> exact ⟨rfl, rfl, rfl⟩

/-- Body entry allocates no cell and touches no cell, no property-cache entry and no owner mark;
    it appends at most ONE lexical activation, keeping every earlier one. -/
theorem entered_state (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (enteredState a ctx env s).needs = s.needs ∧
    (enteredState a ctx env s).zeroArgPropertyCache = s.zeroArgPropertyCache ∧
    (enteredState a ctx env s).activeZeroArgProperties = s.activeZeroArgProperties ∧
    (enteredState a ctx env s).nextBindingContext = s.nextBindingContext ∧
    (enteredState a ctx env s).lexicalActivations =
      (if entryRecords a ctx then s.lexicalActivations.push (enteredActivation a ctx env)
       else s.lexicalActivations) := by
  unfold enteredState; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A builtin body: the bare builtin refusal (`bareBuiltinError`) — no check, no entry, no row,
    and the entry state unchanged (`EvalM.error`). -/
theorem readRows_builtin {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α)
    (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    ActivatedBody.readRows form read (.builtin b) ctx env = .error (bareBuiltinError b) := rfl

/-- The bare builtin refusal is an ordinary failure, never the R7 incomplete outcome. -/
theorem bareBuiltinError_ne_fuelExhausted (b : Builtin) : bareBuiltinError b ≠ .fuelExhausted := by
  unfold bareBuiltinError builtinArityError
  split <;> intro h <;> cases h

/-- Not a builtin. -/
def NotBuiltin (a : Algorithm) : Prop := ∀ b, a ≠ .builtin b

theorem readRows_nonbuiltin {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α)
    (a : Algorithm) (ha : NotBuiltin a) (ctx : EvalCtx) (env : ValEnv) :
    ActivatedBody.readRows form read a ctx env =
      (do ActivatedBody.check a
          let pushedCtx ← enterAlgorithmBody a ctx env
          read (form pushedCtx env) (Algorithm.output a)) := by
  cases a with
  | builtin b => exact absurd rfl (ha b)
  | _ => rfl

/-- **A failed check reaches nothing**: the check's error, from the entry state — no body entry,
    no row. -/
theorem readRows_check_fails {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α)
    (a : Algorithm) (ha : NotBuiltin a) (e : Error) (hf : Fails a e) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    (ActivatedBody.readRows form read a ctx env).runState s = (.error e, s) := by
  rw [readRows_nonbuiltin form read a ha, EvalM.bind_runState, hf s]

/-- **ONE body entry, ONE context for every row** (CF-4): after passing checks the body is entered
    exactly once, and the rest of the run IS the reader over the ONE closure
    `form (enteredCtx a ctx s) env`, from the entered state. Every row the reader requests —
    discovery and transitions alike — is formed by that closure, from the state the previous
    row left: no second entry, no rebinding, no restored state. -/
theorem readRows_entered {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α)
    (a : Algorithm) (ha : NotBuiltin a) (hp : Passes a) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (ActivatedBody.readRows form read a ctx env).runState s =
      (read (form (enteredCtx a ctx s) env) a.output).runState (enteredState a ctx env s) := by
  rw [readRows_nonbuiltin form read a ha, EvalM.bind_runState, hp s]
  simp only
  rw [EvalM.bind_runState, enter_run]

/-- **The run uses `form` at ONE context only**: two row-forming capabilities that agree at the
    entered context and environment give the same run (outcome and state). A reader that
    re-entered the body or rebound its parameters between discovery and the transitions would
    form rows at another context, which this excludes. -/
theorem readRows_uses_one_context {α : Type} (form form' : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α)
    (a : Algorithm) (ha : NotBuiltin a) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (hagree : form (enteredCtx a ctx s) env = form' (enteredCtx a ctx s) env) :
    (ActivatedBody.readRows form read a ctx env).runState s =
      (ActivatedBody.readRows form' read a ctx env).runState s := by
  rcases check_dichotomy a with hp | ⟨e, hf⟩
  · rw [readRows_entered form read a ha hp, readRows_entered form' read a ha hp, hagree]
  · rw [readRows_check_fails form read a ha e hf, readRows_check_fails form' read a ha e hf]

/-! ## 2. Ordinary row formation at the production evaluator -/

/-- **One ordinary counted evaluation, then the row rule** — an exact production equation (no
    completion premise): `formOutputRow` is the production `evalCounted` of the row's expression in
    the given context and environment, contributing `OutputRows.items` without restricting its
    counted result: a zero-count non-spread row keeps one visible value (`()` included); all
    other cases use `countedTopLevelValues`, preserving the actual count and value boundaries.
    A host-built Ready cell with count greater than one need not supply just one item. -/
theorem formOutputRow_is_counted_row (ctx : EvalCtx) (env : ValEnv) (e : Expr) :
    formOutputRow ctx env e = (evalCounted e ctx env >>= fun out => pure (OutputRows.items e out)) :=
  delegation_equation (.formOutputRow ctx env e) (.evalCounted e ctx env) _ (fun _ => rfl) (fun _ _ => nofun)

/-- The production row formation's outcome and state: those `evalCounted` reaches, a success
    mapped by `OutputRows.items`, an error unchanged. -/
theorem formOutputRow_run (ctx : EvalCtx) (env : ValEnv) (e : Expr) (s : EvalState) :
    (formOutputRow ctx env e).runState s =
      (match (evalCounted e ctx env).runState s with
       | (.ok out, t) => (.ok (OutputRows.items e out), t)
       | (.error err, t) => (.error err, t)) := by
  rw [formOutputRow_is_counted_row, EvalM.bind_runState]
  rcases (evalCounted e ctx env).runState s with ⟨o, t⟩
  cases o <;> rfl

/-- The evaluator core's row formation is the production one at the production answer. -/
theorem core_formOutputRow_is_production (ctx : EvalCtx) (env : ValEnv) :
    EvalRec.formOutputRow evalUnbounded ctx env = formOutputRow ctx env := rfl

/-! ## 3. Finite use: the converse of `production_unfolds` for sequenced bodies

`production_unfolds` (R7) says a COMPLETED production outcome is its body run over production.
`Finite B` packages two properties sufficient for the converse: `B` is monotone in the answer,
and wherever it completes over production it has the same outcome and state over some fuel
iterate. Every sequential computation has both by its ordered dialogue (`Sequential.finite`).
At a step equation, `finite_of_step` uses the dialogue of the evaluator call itself.
`production_eq_of_step` and `production_completes_iff_of_step` transport the production fold
and its completion equivalence through the same equation. The original corollaries
`production_eq_of_finite` and `production_completes_iff_body` retain their `Finite` premise.
`finite_bind` and the row-form lemmas over an arbitrary `FiniteForm` also apply to components
for which only finiteness is known (`FiniteUseBoundaries.inspectBad_finite`,
`FiniteUseBoundaries.inspectBad_not_sequential`). -/

/-- `B` is reached at finite fuel wherever it completes over production. -/
def FuelReached {α : Type} (B : EvalRec → EvalM α) : Prop :=
  ∀ s, ProductionCompletes (B evalUnbounded) s →
    ∃ m, (B (evalFuel m)).runState s = (B evalUnbounded).runState s

/-- Monotone in the evaluator answer and reached at finite fuel. -/
def Finite {α : Type} (B : EvalRec → EvalM α) : Prop := monotone B ∧ FuelReached B

/-- **Finite use from the ordered dialogue.** Every sequential computation over the evaluator
    answer is reached at finite fuel wherever it completes over production, at the threshold of
    `EvaluatorDialogue.Sequential.fuel_eventually` (`EvaluatorCore` § Finite use). It is declared
    beside `FuelReached`, in the namespace of `Sequential`, so that it reads `hB.fuelReached`. -/
theorem _root_.KatLang.EvaluatorDialogue.Sequential.fuelReached {α : Type}
    {B : EvalRec → EvalM α} (hB : EvaluatorDialogue.Sequential B) : FuelReached B := by
  intro s hc
  obtain ⟨n, hn⟩ := hB.fuel_eventually s hc
  exact ⟨n, hn n (Nat.le_refl n)⟩

/-- Every sequential computation over the evaluator answer is finite: monotone
    (`EvaluatorDialogue.Sequential.monotone`) and reached at finite fuel
    (`EvaluatorDialogue.Sequential.fuelReached`). -/
theorem _root_.KatLang.EvaluatorDialogue.Sequential.finite {α : Type}
    {B : EvalRec → EvalM α} (hB : EvaluatorDialogue.Sequential B) : Finite B :=
  ⟨hB.monotone, hB.fuelReached⟩

/-- info: 'KatLang.EvaluatorDialogue.Sequential.fuelReached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvaluatorDialogue.Sequential.fuelReached

/-- info: 'KatLang.EvaluatorDialogue.Sequential.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvaluatorDialogue.Sequential.finite

/-- **A call's body is finite.** A computation equal to a call's body at every evaluator answer
    (`hstep`) is finite by the evaluator's own ordered dialogue for that call
    (`EvaluatorDialogue.evalStep_sequential`): no dialogue or traversal of `B` is needed. -/
theorem finite_of_step (c : EvalCall) (B : EvalRec → EvalM c.Ret)
    (hstep : ∀ rec, evalStep rec c = B rec) : Finite B := by
  obtain rfl : (fun rec => evalStep rec c) = B := funext hstep
  exact (EvaluatorDialogue.evalStep_sequential c).finite

/-- **THE FINITE-USE CONVERSE AT A STEP EQUATION.** An operation whose body is `B` has, from every
    state where `B` completes over production, EXACTLY `B`'s production outcome and state
    (`EvaluatorCore.production_folds` read through the step equation). -/
theorem production_eq_of_step (c : EvalCall) (B : EvalRec → EvalM c.Ret)
    (hstep : ∀ rec, evalStep rec c = B rec) (s : EvalState)
    (hc : ProductionCompletes (B evalUnbounded) s) :
    (evalUnbounded c).runState s = (B evalUnbounded).runState s := by
  obtain rfl : (fun rec => evalStep rec c) = B := funext hstep
  exact production_folds c s hc

/-- Production completes exactly when its body does over production, read through a step equation
    (`EvaluatorCore.production_completes_iff_step`). -/
theorem production_completes_iff_of_step (c : EvalCall) (B : EvalRec → EvalM c.Ret)
    (hstep : ∀ rec, evalStep rec c = B rec) (s : EvalState) :
    ProductionCompletes (evalUnbounded c) s ↔ ProductionCompletes (B evalUnbounded) s := by
  obtain rfl : (fun rec => evalStep rec c) = B := funext hstep
  exact production_completes_iff_step c s

theorem stable_of_mono {α : Type} (B : EvalRec → EvalM α) (hB : monotone B) {m m' : Nat}
    (h : m ≤ m') (s : EvalState) (hne : ((B (evalFuel m)).runState s).1 ≠ .error .fuelExhausted) :
    (B (evalFuel m')).runState s = (B (evalFuel m)).runState s := by
  rcases hB _ _ (evalFuel_mono h) s with hi | he
  · exfalso; apply hne; unfold EvalM.IsIncompleteAt at hi; rw [hi]
  · exact he.symm

theorem finite_const {α : Type} (m : EvalM α) : Finite (fun _ => m) :=
  (EvaluatorDialogue.seq_const m).finite

theorem finite_call (c : EvalCall) : Finite (fun rec => rec c) :=
  (EvaluatorDialogue.seq_ask c).finite

theorem finite_bind {α β : Type} {B : EvalRec → EvalM α} {K : EvalRec → α → EvalM β}
    (hB : Finite B) (hK : ∀ a, Finite (fun rec => K rec a)) :
    Finite (fun rec => B rec >>= K rec) := by
  refine ⟨monotone_bind _ B K hB.1 (monotone_of_monotone_apply K (fun a => (hK a).1)), ?_⟩
  intro s hc
  unfold ProductionCompletes at hc
  rw [EvalM.bind_runState] at hc
  show ∃ m, (B (evalFuel m) >>= K (evalFuel m)).runState s = (B evalUnbounded >>= K evalUnbounded).runState s
  simp only [EvalM.bind_runState]
  rcases hrun : (B evalUnbounded).runState s with ⟨o, t⟩
  rw [hrun] at hc
  cases o with
  | error e =>
    obtain ⟨m, hm⟩ := hB.2 s (by unfold ProductionCompletes; rw [hrun]; simp only at hc ⊢; intro h; apply hc; injection h with h; rw [h])
    exact ⟨m, by rw [hm, hrun]⟩
  | ok a =>
    obtain ⟨m₁, hm₁⟩ := hB.2 s (by unfold ProductionCompletes; rw [hrun]; nofun)
    obtain ⟨m₂, hm₂⟩ := (hK a).2 t hc
    refine ⟨max m₁ m₂, ?_⟩
    have h1 : (B (evalFuel (max m₁ m₂))).runState s = (.ok a, t) := by
      rw [stable_of_mono B hB.1 (Nat.le_max_left _ _) s (by rw [hm₁, hrun]; nofun), hm₁, hrun]
    have hne : ((K (evalFuel m₂) a).runState t).1 ≠ .error .fuelExhausted := by
      have : (K (evalFuel m₂) a).runState t = (K evalUnbounded a).runState t := hm₂
      rw [this]; exact hc
    have h2 := stable_of_mono (fun rec => K rec a) (hK a).1 (Nat.le_max_right m₁ m₂) t hne
    simp only [h1]
    exact h2.trans hm₂

/-- A DERIVED answer that is one call's projection (`rec.eval …`, `rec.evalArgumentValue …`: the
    plain value of a counted call) is finite, like the call. -/
theorem finite_value (c : EvalCall) {β : Type} (k : c.Ret → β) :
    Finite (fun rec => rec c >>= fun out => pure (k out)) :=
  (by dialogue : EvaluatorDialogue.Sequential _).finite

/-- A row-forming capability over the evaluator answer whose every row is finite. -/
def FiniteForm (form : EvalRec → Expr → EvalM (List Result)) : Prop := ∀ e, Finite (fun rec => form rec e)

theorem finite_formLeftToRight (form : EvalRec → Expr → EvalM (List Result)) (hf : FiniteForm form) :
    ∀ rows, Finite (fun rec => OutputRows.formLeftToRight (form rec) rows)
  | [] => by simp only [OutputRows.formLeftToRight]; exact finite_const _
  | e :: rest => by
      simp only [OutputRows.formLeftToRight]
      exact finite_bind (hf e) (fun xs => finite_bind (finite_formLeftToRight form hf rest)
        (fun ys => finite_const _))

theorem finite_discover (form : EvalRec → Expr → EvalM (List Result)) (hf : FiniteForm form) :
    ∀ rows, Finite (fun rec => WhileRound.discover (form rec) rows)
  | [] => by simp only [WhileRound.discover]; exact finite_const _
  | e :: rest => by
      simp only [WhileRound.discover]
      refine finite_bind (hf e) (fun xs => ?_)
      cases xs with
      | nil => exact finite_discover form hf rest
      | cons x xs => exact finite_const _

theorem finite_conditionFirst (form : EvalRec → Expr → EvalM (List Result)) (hf : FiniteForm form)
    (rows : List Expr) : Finite (fun rec => WhileRound.conditionFirst (form rec) rows) := by
  unfold WhileRound.conditionFirst
  refine finite_bind (finite_discover form hf rows.reverse) (fun r => ?_)
  rcases r with _ | ⟨earlier, flagItems⟩
  · exact finite_const _
  · dsimp only
    cases flagItems.getLast? with
    | none => exact finite_const _
    | some f =>
      refine finite_bind (finite_const _) (fun b => ?_)
      cases b
      · exact finite_const _
      · exact finite_bind (finite_formLeftToRight form hf earlier) (fun _ => finite_const _)

/-- The production row formation, as a row-forming capability over the evaluator answer. -/
theorem finiteForm_formOutputRow (ctx : EvalCtx) (env : ValEnv) :
    FiniteForm (fun rec => EvalRec.formOutputRow rec ctx env) :=
  fun e => finite_call (.formOutputRow ctx env e)

/-- The activated-body boundary over the evaluator's row formation is finite for every finite
    reader. -/
theorem finite_readRows {α : Type}
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α)
    (hread : ∀ form : EvalRec → Expr → EvalM (List Result), FiniteForm form →
      ∀ rows, Finite (fun rec => read (form rec) rows))
    (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Finite (fun rec => ActivatedBody.readRows (EvalRec.formOutputRow rec) read a ctx env) := by
  unfold ActivatedBody.readRows
  cases a with
  | builtin b => exact finite_const _
  | _ =>
    exact finite_bind (finite_const _) (fun _ => finite_bind (finite_const _)
      (fun pushed => hread _ (finiteForm_formOutputRow pushed env) _))

set_option linter.unusedVariables false in
/-- **THE FINITE-USE CONVERSE**, in its original statement with a `Finite` body: from every state
    where `B` completes over production, production has EXACTLY `B`'s outcome and state. The
    `Finite` premise is no longer needed (`production_eq_of_step`); the statement is kept for the
    records that cite it. -/
theorem production_eq_of_finite (c : EvalCall) (B : EvalRec → EvalM c.Ret)
    (hstep : ∀ rec, evalStep rec c = B rec) (hB : Finite B) (s : EvalState)
    (hc : ProductionCompletes (B evalUnbounded) s) :
    (evalUnbounded c).runState s = (B evalUnbounded).runState s :=
  production_eq_of_step c B hstep s hc

set_option linter.unusedVariables false in
/-- Production completes exactly when its finite body does over production. The `Finite` premise
    is no longer needed (`production_completes_iff_of_step`). -/
theorem production_completes_iff_body (c : EvalCall) (B : EvalRec → EvalM c.Ret)
    (hstep : ∀ rec, evalStep rec c = B rec) (hB : Finite B) (s : EvalState) :
    ProductionCompletes (evalUnbounded c) s ↔ ProductionCompletes (B evalUnbounded) s :=
  production_completes_iff_of_step c B hstep s

/-- A body run that never consults the evaluator answer at `s` is production's outcome there. -/
theorem production_of_answer_free (c : EvalCall) (s : EvalState) (r : Except Error c.Ret × EvalState)
    (h : ∀ rec, (evalStep rec c).runState s = r) (hr : r.1 ≠ .error .fuelExhausted) :
    (evalUnbounded c).runState s = r := by
  have hfuel : (evalFuel 1 c).runState s = r := by
    rw [evalFuel_succ, normalize_of_complete _ s (by rw [h]; exact hr), h]
  exact ((production_completes_iff c s r).2
    ⟨1, hfuel, (evalFuel_completes_iff 1 c s).2 (by rw [hfuel]; exact hr)⟩).1

/-! ### The production row readers -/

theorem finite_whileVerdictSlots (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Finite (fun rec => EvalBody.whileVerdictSlots rec a ctx env) :=
  finite_of_step (.whileVerdictSlots a ctx env) _ (fun _ => rfl)

theorem finite_evalAlgOutputSlots (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Finite (fun rec => EvalBody.evalAlgOutputSlots rec a ctx env) :=
  finite_of_step (.evalAlgOutputSlots a ctx env) _ (fun _ => rfl)

/-- **The production `while` reader IS its activated-body run** wherever that completes: the
    same outcome and state (`whileVerdictSlots_completes_iff` is the completion equivalence). -/
theorem whileVerdictSlots_production (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (hc : ProductionCompletes (EvalBody.whileVerdictSlots evalUnbounded a ctx env) s) :
    (whileVerdictSlots a ctx env).runState s = (EvalBody.whileVerdictSlots evalUnbounded a ctx env).runState s :=
  production_eq_of_step (.whileVerdictSlots a ctx env) _ (fun _ => rfl) s hc

theorem whileVerdictSlots_completes_iff (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    ProductionCompletes (whileVerdictSlots a ctx env) s ↔
      ProductionCompletes (EvalBody.whileVerdictSlots evalUnbounded a ctx env) s :=
  production_completes_iff_of_step (.whileVerdictSlots a ctx env) _ (fun _ => rfl) s

/-- The same for the supply reader (`repeat`, the left-to-right reading). -/
theorem evalAlgOutputSlots_production (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (hc : ProductionCompletes (EvalBody.evalAlgOutputSlots evalUnbounded a ctx env) s) :
    (evalAlgOutputSlots a ctx env).runState s = (EvalBody.evalAlgOutputSlots evalUnbounded a ctx env).runState s :=
  production_eq_of_step (.evalAlgOutputSlots a ctx env) _ (fun _ => rfl) s hc

/-- **CF-4 at the production `while` reader.** For a checked, non-builtin step body, the production
    `whileVerdictSlots` IS `WhileRound.conditionFirst` over the production `formOutputRow` in the ONE
    entered context, from the entered state — wherever that run completes. -/
theorem whileVerdictSlots_entered (a : Algorithm) (ha : NotBuiltin a) (hp : Passes a)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (hc : ((WhileRound.conditionFirst (formOutputRow (enteredCtx a ctx s) env) a.output).runState
      (enteredState a ctx env s)).1 ≠ .error .fuelExhausted) :
    (whileVerdictSlots a ctx env).runState s =
      (WhileRound.conditionFirst (formOutputRow (enteredCtx a ctx s) env) a.output).runState
        (enteredState a ctx env s) := by
  have hbody : (EvalBody.whileVerdictSlots evalUnbounded a ctx env).runState s =
      (WhileRound.conditionFirst (formOutputRow (enteredCtx a ctx s) env) a.output).runState
        (enteredState a ctx env s) :=
    readRows_entered (EvalRec.formOutputRow evalUnbounded) _ a ha hp ctx env s
  rw [whileVerdictSlots_production a ctx env s (by unfold ProductionCompletes; rw [hbody]; exact hc), hbody]

/-- **CF-4 at the production supply reader** (`repeat`): every row formed once, left to right, in
    the ONE entered context. -/
theorem evalAlgOutputSlots_entered (a : Algorithm) (ha : NotBuiltin a) (hp : Passes a)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (hc : ((OutputRows.formLeftToRight (formOutputRow (enteredCtx a ctx s) env) a.output).runState
      (enteredState a ctx env s)).1 ≠ .error .fuelExhausted) :
    (evalAlgOutputSlots a ctx env).runState s =
      (OutputRows.formLeftToRight (formOutputRow (enteredCtx a ctx s) env) a.output).runState
        (enteredState a ctx env s) := by
  have hbody : (EvalBody.evalAlgOutputSlots evalUnbounded a ctx env).runState s =
      (OutputRows.formLeftToRight (formOutputRow (enteredCtx a ctx s) env) a.output).runState
        (enteredState a ctx env s) :=
    readRows_entered (EvalRec.formOutputRow evalUnbounded) _ a ha hp ctx env s
  rw [evalAlgOutputSlots_production a ctx env s (by unfold ProductionCompletes; rw [hbody]; exact hc), hbody]

/-! ## 4. The condition-first laws at the production `while` reader

The row-control theorems of `WhileRound.lean`, composed with the boundary: every row is formed by
the production `formOutputRow` in the ONE entered context `pushed := enteredCtx a ctx s` and
environment `env`, threading the state from the entered state `s₀ := enteredState a ctx env s`.
Each statement is about the production operation `whileVerdictSlots`; no premise says that
production behaves like a callback. The only premises beyond the row facts are the body checks,
and — where the result is an arbitrary row error — that the error is a completed outcome. -/

section ProductionLaws
variable (a : Algorithm) (ha : NotBuiltin a) (hp : Passes a) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
include ha hp

/-- CF-1 at production: a `false` flag found after an effectful empty trailing suffix STOPS the
    round in the state discovery reached; no earlier row is formed. -/
theorem production_cf1_false_skips_earlier_rows
    (pre : List Expr) (r : Expr) (trail : List Expr) (hrows : a.output = pre ++ r :: trail)
    (s₁ s₂ : EvalState) (x : Result) (xs : List Result) (f : Result)
    (htrail : EmptySuffix (formOutputRow (enteredCtx a ctx s) env) trail (enteredState a ctx env s) s₁)
    (hr : (formOutputRow (enteredCtx a ctx s) env r).runState s₁ = (.ok (x :: xs), s₂))
    (hlast : (x :: xs).getLast? = some f) (hf : Result.asBool? f = some false) :
    (whileVerdictSlots a ctx env).runState s = (.ok none, s₂) := by
  have h := cf1_false_skips_earlier_rows _ pre r trail _ s₁ s₂ x xs f htrail hr hlast hf
  rw [← hrows] at h
  rw [whileVerdictSlots_entered a ha hp ctx env s (by rw [h]; nofun), h]

/-- CF-2 at production, accepted transitions: after a `true` flag the earlier rows are formed
    left to right from discovery's final state, in the SAME entered context; the next state is
    the supply without its last item. -/
theorem production_cf2_true_forms_earlier_rows
    (pre : List Expr) (r : Expr) (trail : List Expr) (hrows : a.output = pre ++ r :: trail)
    (s₁ s₂ s₃ : EvalState) (x : Result) (xs : List Result) (f : Result) (ys : List Result)
    (htrail : EmptySuffix (formOutputRow (enteredCtx a ctx s) env) trail (enteredState a ctx env s) s₁)
    (hr : (formOutputRow (enteredCtx a ctx s) env r).runState s₁ = (.ok (x :: xs), s₂))
    (hlast : (x :: xs).getLast? = some f) (hf : Result.asBool? f = some true)
    (hpre : (OutputRows.formLeftToRight (formOutputRow (enteredCtx a ctx s) env) pre).runState s₂ = (.ok ys, s₃)) :
    (whileVerdictSlots a ctx env).runState s = (.ok (some (WhileRound.nextSlots (ys ++ x :: xs))), s₃) := by
  have h := cf2_true_forms_earlier_rows_once _ pre r trail _ s₁ s₂ x xs f htrail hr hlast hf
  rw [hpre, ← hrows] at h
  simp only at h
  rw [whileVerdictSlots_entered a ha hp ctx env s (by rw [h]; nofun), h]

/-- CF-2 at production, first transition failure: after a `true` flag the round fails with the
    FIRST failing earlier row's error, in the state that row left (no rollback of discovery). -/
theorem production_cf2_transition_failure
    (pre : List Expr) (r : Expr) (trail : List Expr) (hrows : a.output = pre ++ r :: trail)
    (s₁ s₂ s₃ : EvalState) (x : Result) (xs : List Result) (f : Result) (err : Error)
    (herr : err ≠ .fuelExhausted)
    (htrail : EmptySuffix (formOutputRow (enteredCtx a ctx s) env) trail (enteredState a ctx env s) s₁)
    (hr : (formOutputRow (enteredCtx a ctx s) env r).runState s₁ = (.ok (x :: xs), s₂))
    (hlast : (x :: xs).getLast? = some f) (hf : Result.asBool? f = some true)
    (hpre : (OutputRows.formLeftToRight (formOutputRow (enteredCtx a ctx s) env) pre).runState s₂ = (.error err, s₃)) :
    (whileVerdictSlots a ctx env).runState s = (.error err, s₃) := by
  have h := cf2_true_forms_earlier_rows_once _ pre r trail _ s₁ s₂ x xs f htrail hr hlast hf
  rw [hpre, ← hrows] at h
  simp only at h
  rw [whileVerdictSlots_entered a ha hp ctx env s (by rw [h]; intro h'; apply herr; injection h'), h]

/-- CF-5a at production: a row failing during discovery fails the round with its own error, in
    the state it left; no earlier row is formed and the visited suffix is not rolled back. -/
theorem production_cf5_discovery_failure
    (pre : List Expr) (r : Expr) (trail : List Expr) (hrows : a.output = pre ++ r :: trail)
    (s₁ s₂ : EvalState) (err : Error) (herr : err ≠ .fuelExhausted)
    (htrail : EmptySuffix (formOutputRow (enteredCtx a ctx s) env) trail (enteredState a ctx env s) s₁)
    (hr : (formOutputRow (enteredCtx a ctx s) env r).runState s₁ = (.error err, s₂)) :
    (whileVerdictSlots a ctx env).runState s = (.error err, s₂) := by
  have h := cf5_discovery_failure_first _ pre r trail _ s₁ s₂ err htrail hr
  rw [← hrows] at h
  rw [whileVerdictSlots_entered a ha hp ctx env s (by rw [h]; intro h'; apply herr; injection h'), h]

/-- CF-5b at production: a non-Boolean flag is the value-kind error, before any earlier row. -/
theorem production_cf5_nonboolean_flag
    (pre : List Expr) (r : Expr) (trail : List Expr) (hrows : a.output = pre ++ r :: trail)
    (s₁ s₂ : EvalState) (x : Result) (xs : List Result) (f : Result)
    (htrail : EmptySuffix (formOutputRow (enteredCtx a ctx s) env) trail (enteredState a ctx env s) s₁)
    (hr : (formOutputRow (enteredCtx a ctx s) env r).runState s₁ = (.ok (x :: xs), s₂))
    (hlast : (x :: xs).getLast? = some f) (hf : Result.asBool? f = none) :
    (whileVerdictSlots a ctx env).runState s =
      (.error (Error.typeMismatch
        (booleanRequiredMessage "while continuation flag (the step's last output)" f)), s₂) := by
  have h := cf5_nonboolean_flag_first _ pre r trail _ s₁ s₂ x xs f htrail hr hlast hf
  rw [← hrows] at h
  rw [whileVerdictSlots_entered a ha hp ctx env s (by rw [h]; nofun), h]

/-- No row supplies an item: every row is formed right to left (effects kept) and the round is
    the missing-flag `badArity`. -/
theorem production_cf_all_rows_empty_no_flag (t : EvalState)
    (h : EmptySuffix (formOutputRow (enteredCtx a ctx s) env) a.output (enteredState a ctx env s) t) :
    (whileVerdictSlots a ctx env).runState s =
      (.error (Error.withContext whileStepWithoutFlagContext Error.badArity), t) := by
  have h' := cf_all_rows_empty_no_flag _ _ _ t h
  rw [whileVerdictSlots_entered a ha hp ctx env s (by rw [h']; nofun), h']

end ProductionLaws

/-- A failed body check reaches NOTHING at production: the check's error from the entry state —
    no body entry, no row, no activation recorded. -/
theorem production_check_failure_reaches_no_row (a : Algorithm) (ha : NotBuiltin a) (e : Error)
    (hf : Fails a e) (he : e ≠ .fuelExhausted) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (whileVerdictSlots a ctx env).runState s = (.error e, s) ∧
    (evalAlgOutputSlots a ctx env).runState s = (.error e, s) := by
  constructor
  · exact production_of_answer_free (.whileVerdictSlots a ctx env) s _
      (fun rec => readRows_check_fails _ _ a ha e hf ctx env s) (by intro h; apply he; injection h)
  · exact production_of_answer_free (.evalAlgOutputSlots a ctx env) s _
      (fun rec => readRows_check_fails _ _ a ha e hf ctx env s) (by intro h; apply he; injection h)

/-- A builtin body (a host-built clause body) is the bare builtin refusal at production, from
    every entry state and without a completion premise: `bareBuiltinError` with the state
    unchanged — no check, no entry, no row — for both row readers. -/
theorem production_builtin_body_refused (b : Builtin) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (whileVerdictSlots (.builtin b) ctx env).runState s = (.error (bareBuiltinError b), s) ∧
    (evalAlgOutputSlots (.builtin b) ctx env).runState s = (.error (bareBuiltinError b), s) :=
  ⟨production_of_answer_free (.whileVerdictSlots (.builtin b) ctx env) s _ (fun _ => rfl)
      (by intro h; apply bareBuiltinError_ne_fuelExhausted b; injection h),
   production_of_answer_free (.evalAlgOutputSlots (.builtin b) ctx env) s _ (fun _ => rfl)
      (by intro h; apply bareBuiltinError_ne_fuelExhausted b; injection h)⟩

/-! ## 5. The round's dispatch: one invocation, then ONE body reader

A production `while` round (`runNeedWhileRound`) is the ONE dispatcher `runNeedStepWith` over
production, with the production `whileVerdictSlots` as the row reader: a user step binds through
the one binder and reads its body ONCE; a clause family dispatches ONCE and reads the ONE selected
(already activated) body; a builtin is one atomic row; an alias resolves its target once and is
that target's round. The family's selection, binder activation (`needActivateBranch` /
`wireSelectedBranchBody`) and body entry are separate operations: the body entry is `readRows`'s,
performed once inside that one `whileVerdictSlots` call.

The equation holds in both directions. A completed round is its dispatch
(`runNeedWhileRound_unfolds` and the shape forms `runNeedWhileRound_user`, `…_family`, `…_builtin`,
`…_alias`: `production_unfolds`). A completed dispatch is the round (`runNeedWhileRound_folds` and
`…_user_folds`, `…_family_folds`, `…_builtin_folds`, `…_alias_folds`: `production_folds`). So the
two complete together (`runNeedWhileRound_completes_iff`) and agree on every completed outcome and
exit state, an ordinary error included (`runNeedWhileRound_run_iff`). With no premise they are
equal up to the normalization of incompleteness (`runNeedWhileRound_normalized`,
`…_user_normalized`, `…_family_normalized`: `production_fixpoint`). The raw equation is not
claimed: an incomplete production round keeps its entry state, while its dispatch may keep another
(`EvaluatorCore` § Finite use).

The channels the dispatch passes to the binder and the family dispatcher are finite
(`finite_bindNeedPatterns`, `finite_bindUserHead`, `finite_selectNeedFamilyBranch`): each has an
ordered dialogue, so it is reached at finite fuel wherever it completes over production. The fold
equations do not depend on this, since `production_folds` holds for every call.

These are equations about ONE round. They bound neither the number of rounds nor the fuel. The
drivers' traces (`FiniteLoopCorrespondence.lean`) keep each round as one atomic production subcall
and still describe completed driver runs only. There a completed dispatch supplies a trace's round
premise (`WhileTrace.stop_of_dispatch`, `…next_of_dispatch`, `…roundError_of_dispatch`, § 12); the
projection and the dispatch's completion stay hypotheses. -/

theorem runNeedWhileRound_unfolds (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced)
    (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (runNeedWhileRound step ctx env cells stepName) s) :
    (runNeedWhileRound step ctx env cells stepName).runState s =
      (EvalBody.runNeedStepWith evalUnbounded whileVerdictSlots
        (fun out => WhileRound.ofSupply (loopStepBuiltinRows out))
        (fun target => runNeedWhileRound target ctx env cells stepName) step ctx env cells stepName).runState s :=
  (production_unfolds (.runNeedWhileRound step ctx env cells stepName) s hc).symm

/-- A user step: the head binder over the state cells' addresses (`bindUserHead`: the one binder,
    after the unpacking step that leaves every head but an assignment deconstruction's unchanged; a
    binder reads no written slot),
    ONE fresh binding context, then exactly ONE production `whileVerdictSlots` of the step body
    with the bound context, entered as an ACTUAL CALL (`EvalCtx.enteringInvocation`): the round
    owns the bindings of the step's inner properties. -/
theorem runNeedWhileRound_user (p : Option ScopeCtx) (pp : List ParameterPattern) (o : List Expr)
    (pr : List PropDef) (out : List Expr) (d : Option PropertyIdentity)
    (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (runNeedWhileRound (.mk p pp o pr out d) ctx env cells stepName) s) :
    (runNeedWhileRound (.mk p pp o pr out d) ctx env cells stepName).runState s =
      (do
        let some bindings ← bindUserHead
            ((Algorithm.parameterPatterns (.mk p pp o pr out d)).map NeedPattern.ofParameter) (cells.map Prod.fst)
          | throw Error.badArity
        let next ← needBindingContext ctx bindings
        whileVerdictSlots (.mk p pp o pr out d) { next with enteringInvocation := true }
          (ValEnv.shadow env (Algorithm.params (.mk p pp o pr out d))) : EvalM _).runState s := by
  rw [runNeedWhileRound_unfolds _ ctx env cells stepName s hc]; rfl

/-- A clause family: the ordinary family dispatcher ONCE, then exactly ONE production
    `whileVerdictSlots` of the selected, activated body — no second dispatch, no second body. -/
theorem runNeedWhileRound_family (p : Option ScopeCtx) (o : List Expr) (br : List CondBranch)
    (d : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String)
    (s : EvalState)
    (hc : ProductionCompletes (runNeedWhileRound (.conditional p o br d) ctx env cells stepName) s) :
    (runNeedWhileRound (.conditional p o br d) ctx env cells stepName).runState s =
      (withCtx s!"while evaluating call to {stepName}" do
        let (body, next, values) ← selectNeedFamilyBranch bindingChannels (.conditional p o br d) (cells.map Prod.fst) ctx env stepName
        whileVerdictSlots body next values).runState s := by
  rw [runNeedWhileRound_unfolds _ ctx env cells stepName s hc]; rfl

/-- A builtin step: its ordinary argument roles over the state cells, each argument keeping its
    cell's written slot (`source?`) — the arguments the ordinary dispatch `evalSuppliedCallCounted`
    builds from the same sourced supply; its ONE result is ONE atomic row read by
    `WhileRound.ofSupply`. -/
theorem runNeedWhileRound_builtin (b : Builtin) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced)
    (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (runNeedWhileRound (.builtin b) ctx env cells stepName) s) :
    (runNeedWhileRound (.builtin b) ctx env cells stepName).runState s =
      (withCtx s!"while evaluating call to {stepName}" do
        let out ← applyBuiltinCountedResolved b (cells.map fun (address, source?) =>
          ({ algorithm := Algorithm.ofExpr (.emptySequence 0), need? := some address, source? := source? } : ResolvedArgumentAlgorithm)) ctx env
        WhileRound.ofSupply (loopStepBuiltinRows out)).runState s := by
  rw [runNeedWhileRound_unfolds _ ctx env cells stepName s hc]; rfl

/-- An alias step: its target resolved once by the existing alias route; the round is the
    target's round over the same cells. -/
theorem runNeedWhileRound_alias (p : Option ScopeCtx) (o : List Expr) (pr : List PropDef) (t : Expr)
    (d : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (runNeedWhileRound (.alias p o pr t d) ctx env cells stepName) s) :
    (runNeedWhileRound (.alias p o pr t d) ctx env cells stepName).runState s =
      (do
        let target ← resolveAliasTarget (.alias p o pr t d) ctx
        runNeedWhileRound target ctx env cells stepName).runState s := by
  rw [runNeedWhileRound_unfolds _ ctx env cells stepName s hc]; rfl

/-- **The round's dispatch, CONVERSE direction.** Wherever the dispatch over production completes,
    an ordinary error included, the production round completes with exactly its outcome and exit
    state (`EvaluatorCore.production_folds` at `.runNeedWhileRound`). -/
theorem runNeedWhileRound_folds (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced)
    (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (EvalBody.runNeedStepWith evalUnbounded whileVerdictSlots
        (fun out => WhileRound.ofSupply (loopStepBuiltinRows out))
        (fun target => runNeedWhileRound target ctx env cells stepName) step ctx env cells stepName) s) :
    (runNeedWhileRound step ctx env cells stepName).runState s =
      (EvalBody.runNeedStepWith evalUnbounded whileVerdictSlots
        (fun out => WhileRound.ofSupply (loopStepBuiltinRows out))
        (fun target => runNeedWhileRound target ctx env cells stepName) step ctx env cells stepName).runState s :=
  production_folds (.runNeedWhileRound step ctx env cells stepName) s hc

/-- A production round and its dispatch over production complete from the same states. -/
theorem runNeedWhileRound_completes_iff (step : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (cells : List NeedSupply.Sourced) (stepName : String) (s : EvalState) :
    ProductionCompletes (runNeedWhileRound step ctx env cells stepName) s ↔
      ProductionCompletes (EvalBody.runNeedStepWith evalUnbounded whileVerdictSlots
        (fun out => WhileRound.ofSupply (loopStepBuiltinRows out))
        (fun target => runNeedWhileRound target ctx env cells stepName) step ctx env cells stepName) s :=
  production_completes_iff_step (.runNeedWhileRound step ctx env cells stepName) s

/-- **A round IS its dispatch on every completed outcome**, in both directions: for a completed
    outcome `r` (a verdict or an ordinary error, with its exit state), the production round returns
    `r` exactly when its dispatch over production does. A premise of a `while` trace about one round
    can therefore be read off that round's dispatch, and back. -/
theorem runNeedWhileRound_run_iff (step : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (cells : List NeedSupply.Sourced) (stepName : String) (s : EvalState)
    (r : Except Error (Option (List Result)) × EvalState) (hr : r.1 ≠ .error .fuelExhausted) :
    (runNeedWhileRound step ctx env cells stepName).runState s = r ↔
      (EvalBody.runNeedStepWith evalUnbounded whileVerdictSlots
        (fun out => WhileRound.ofSupply (loopStepBuiltinRows out))
        (fun target => runNeedWhileRound target ctx env cells stepName) step ctx env cells stepName).runState s = r := by
  constructor
  · intro h
    rw [← h]
    exact (runNeedWhileRound_unfolds step ctx env cells stepName s
      (by unfold ProductionCompletes; rw [h]; exact hr)).symm
  · intro h
    rw [← h]
    exact runNeedWhileRound_folds step ctx env cells stepName s
      (by unfold ProductionCompletes; rw [h]; exact hr)

/-- **The round's dispatch with no premise**: equal up to the normalization of incompleteness
    (`EvaluatorCore.production_fixpoint` at `.runNeedWhileRound`). Where neither side completes, the
    raw exit states may differ. -/
theorem runNeedWhileRound_normalized (step : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (cells : List NeedSupply.Sourced) (stepName : String) :
    (runNeedWhileRound step ctx env cells stepName).normalizeIncomplete =
      (EvalBody.runNeedStepWith evalUnbounded whileVerdictSlots
        (fun out => WhileRound.ofSupply (loopStepBuiltinRows out))
        (fun target => runNeedWhileRound target ctx env cells stepName) step ctx env cells stepName).normalizeIncomplete :=
  production_fixpoint (.runNeedWhileRound step ctx env cells stepName)

/-- The user step, CONVERSE direction (`runNeedWhileRound_user`): wherever the one binder, the
    fresh binding context and the ONE body reading complete over production, the round has exactly
    their outcome and exit state. -/
theorem runNeedWhileRound_user_folds (p : Option ScopeCtx) (pp : List ParameterPattern) (o : List Expr)
    (pr : List PropDef) (out : List Expr) (d : Option PropertyIdentity)
    (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (do
        let some bindings ← bindUserHead
            ((Algorithm.parameterPatterns (.mk p pp o pr out d)).map NeedPattern.ofParameter) (cells.map Prod.fst)
          | throw Error.badArity
        let next ← needBindingContext ctx bindings
        whileVerdictSlots (.mk p pp o pr out d) { next with enteringInvocation := true }
          (ValEnv.shadow env (Algorithm.params (.mk p pp o pr out d))) : EvalM _) s) :
    (runNeedWhileRound (.mk p pp o pr out d) ctx env cells stepName).runState s =
      (do
        let some bindings ← bindUserHead
            ((Algorithm.parameterPatterns (.mk p pp o pr out d)).map NeedPattern.ofParameter) (cells.map Prod.fst)
          | throw Error.badArity
        let next ← needBindingContext ctx bindings
        whileVerdictSlots (.mk p pp o pr out d) { next with enteringInvocation := true }
          (ValEnv.shadow env (Algorithm.params (.mk p pp o pr out d))) : EvalM _).runState s :=
  runNeedWhileRound_folds _ ctx env cells stepName s hc

/-- The user step with NO premise, up to the normalization of incompleteness. -/
theorem runNeedWhileRound_user_normalized (p : Option ScopeCtx) (pp : List ParameterPattern) (o : List Expr)
    (pr : List PropDef) (out : List Expr) (d : Option PropertyIdentity)
    (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    (runNeedWhileRound (.mk p pp o pr out d) ctx env cells stepName).normalizeIncomplete =
      (do
        let some bindings ← bindUserHead
            ((Algorithm.parameterPatterns (.mk p pp o pr out d)).map NeedPattern.ofParameter) (cells.map Prod.fst)
          | throw Error.badArity
        let next ← needBindingContext ctx bindings
        whileVerdictSlots (.mk p pp o pr out d) { next with enteringInvocation := true }
          (ValEnv.shadow env (Algorithm.params (.mk p pp o pr out d))) : EvalM _).normalizeIncomplete :=
  runNeedWhileRound_normalized _ ctx env cells stepName

/-- A clause family, CONVERSE direction (`runNeedWhileRound_family`): wherever the ONE dispatch and
    the ONE reading of the selected body complete over production, the round has exactly their
    outcome and exit state. -/
theorem runNeedWhileRound_family_folds (p : Option ScopeCtx) (o : List Expr) (br : List CondBranch)
    (d : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String)
    (s : EvalState)
    (hc : ProductionCompletes (withCtx s!"while evaluating call to {stepName}" do
        let (body, next, values) ← selectNeedFamilyBranch bindingChannels (.conditional p o br d) (cells.map Prod.fst) ctx env stepName
        whileVerdictSlots body next values) s) :
    (runNeedWhileRound (.conditional p o br d) ctx env cells stepName).runState s =
      (withCtx s!"while evaluating call to {stepName}" do
        let (body, next, values) ← selectNeedFamilyBranch bindingChannels (.conditional p o br d) (cells.map Prod.fst) ctx env stepName
        whileVerdictSlots body next values).runState s :=
  runNeedWhileRound_folds _ ctx env cells stepName s hc

/-- A clause family with NO premise, up to the normalization of incompleteness. -/
theorem runNeedWhileRound_family_normalized (p : Option ScopeCtx) (o : List Expr) (br : List CondBranch)
    (d : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    (runNeedWhileRound (.conditional p o br d) ctx env cells stepName).normalizeIncomplete =
      (withCtx s!"while evaluating call to {stepName}" do
        let (body, next, values) ← selectNeedFamilyBranch bindingChannels (.conditional p o br d) (cells.map Prod.fst) ctx env stepName
        whileVerdictSlots body next values).normalizeIncomplete :=
  runNeedWhileRound_normalized _ ctx env cells stepName

/-- A builtin step, CONVERSE direction (`runNeedWhileRound_builtin`). -/
theorem runNeedWhileRound_builtin_folds (b : Builtin) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced)
    (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (withCtx s!"while evaluating call to {stepName}" do
        let out ← applyBuiltinCountedResolved b (cells.map fun (address, source?) =>
          ({ algorithm := Algorithm.ofExpr (.emptySequence 0), need? := some address, source? := source? } : ResolvedArgumentAlgorithm)) ctx env
        WhileRound.ofSupply (loopStepBuiltinRows out)) s) :
    (runNeedWhileRound (.builtin b) ctx env cells stepName).runState s =
      (withCtx s!"while evaluating call to {stepName}" do
        let out ← applyBuiltinCountedResolved b (cells.map fun (address, source?) =>
          ({ algorithm := Algorithm.ofExpr (.emptySequence 0), need? := some address, source? := source? } : ResolvedArgumentAlgorithm)) ctx env
        WhileRound.ofSupply (loopStepBuiltinRows out)).runState s :=
  runNeedWhileRound_folds _ ctx env cells stepName s hc

/-- For either alias reference flag, a completed resolution followed by the target's round gives
    the alias round's outcome and exit state. -/
theorem runNeedWhileRound_alias_folds (p : Option ScopeCtx) (o : List Expr) (pr : List PropDef) (t : Expr)
    (d : Option PropertyIdentity) (reference : Bool) (ctx : EvalCtx) (env : ValEnv)
    (cells : List NeedSupply.Sourced) (stepName : String) (s : EvalState)
    (hc : ProductionCompletes (do
        let target ← resolveAliasTarget (.alias p o pr t d reference) ctx
        runNeedWhileRound target ctx env cells stepName) s) :
    (runNeedWhileRound (.alias p o pr t d reference) ctx env cells stepName).runState s =
      (do
        let target ← resolveAliasTarget (.alias p o pr t d reference) ctx
        runNeedWhileRound target ctx env cells stepName).runState s :=
  runNeedWhileRound_folds _ ctx env cells stepName s hc

/-! ### The binder and family channels are finite

The binder `bindNeedPatterns` at the channels `rec.bindingChannels` of the evaluator answer, the
head binder `EvalBody.bindUserHead` of the user step and of the ordinary user call, and the family
dispatcher `selectNeedFamilyBranch` each have an ordered dialogue, for every pattern list, cell
supply, family flag and callee. They are therefore `Finite` (`Sequential.finite`): monotone, and
wherever such a run completes over production some fuel iterate gives exactly its outcome and exit
state. -/

theorem finite_bindNeedPatterns (patterns : List NeedPattern) (cells : List Nat) (family : Bool) :
    Finite (fun rec : EvalRec => bindNeedPatterns rec.bindingChannels patterns cells family) :=
  (by dialogue : EvaluatorDialogue.Sequential _).finite

theorem finite_bindUserHead (patterns : List NeedPattern) (cells : List Nat) :
    Finite (fun rec : EvalRec => EvalBody.bindUserHead rec patterns cells) :=
  (by dialogue : EvaluatorDialogue.Sequential _).finite

theorem finite_selectNeedFamilyBranch (a : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv)
    (name : String) :
    Finite (fun rec : EvalRec => selectNeedFamilyBranch rec.bindingChannels a cells ctx env name) :=
  (by dialogue : EvaluatorDialogue.Sequential _).finite

/-- info: 'KatLang.WhileRoundProduction.runNeedWhileRound_run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runNeedWhileRound_run_iff

/-- info: 'KatLang.WhileRoundProduction.runNeedWhileRound_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runNeedWhileRound_normalized

/-- info: 'KatLang.WhileRoundProduction.finite_bindNeedPatterns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_bindNeedPatterns

/-- info: 'KatLang.WhileRoundProduction.finite_selectNeedFamilyBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_selectNeedFamilyBranch

/-! ## 6. Shared parameter cells -/

/-- The callee-side context of a completed binding: ONE fresh binding context; the bound names map
    to the binder's own addresses (prepended); no cell is allocated or touched. -/
theorem needBindingContext_run (ctx : EvalCtx) (bindings : NeedEnv) (s : EvalState) :
    (needBindingContext ctx bindings).runState s =
      (.ok { ctx with bindingContext := s.nextBindingContext,
                      needEnv := bindings ++ ctx.needEnv.filter
                        (fun entry => !(bindings.map Prod.fst).contains entry.fst) },
       { s with nextBindingContext := s.nextBindingContext + 1 }) := rfl

theorem lookupAssoc_append_left {A : Type} (x : Ident) (l r : Assoc Ident A) (v : A)
    (h : lookupAssoc x l = some v) : lookupAssoc x (l ++ r) = some v := by
  induction l with
  | nil => simp [lookupAssoc] at h
  | cons kv rest ih =>
    obtain ⟨k, w⟩ := kv
    simp only [lookupAssoc, List.cons_append] at h ⊢
    split
    · rename_i hk; rw [ite_eq_left hk] at h; exact h
    · rename_i hk; rw [ite_eq_right hk] at h; exact ih h

/-- **The rows read the binder's cells.** A name the binder bound to address `addr` is found at
    `addr` in the context every row of the round is formed in (`enteredCtx` over the binding's
    context, entered as the round's actual call): the SAME supplied or structurally allocated
    cell, never a fresh Ready copy. -/
theorem round_parameter_cell (a : Algorithm) (ctx : EvalCtx) (bindings : NeedEnv) (s t : EvalState)
    (x : Ident) (addr : Nat) (hx : lookupAssoc x bindings = some addr)
    (hnext : (needBindingContext ctx bindings).runState s = (.ok next, t)) :
    lookupAssoc x (enteredCtx a { next with enteringInvocation := true } t).needEnv = some addr := by
  rw [needBindingContext_run] at hnext
  injection hnext with hctx _
  injection hctx with hctx
  rw [(entered_needEnv a { next with enteringInvocation := true } t).1, ← hctx]
  exact lookupAssoc_append_left x _ _ addr hx

/-- A cell completed with a completed outcome is reused by the production demand: its outcome,
    the state unchanged — nothing is evaluated or formed again. -/
theorem completed_cell_reused (addr : Nat) (s : EvalState) (cell : NeedCell)
    (o : Except Error CountedResult) (hc : s.needs[addr]? = some cell) (hs : cell.state = .completed o)
    (ho : o ≠ .error .fuelExhausted) :
    (demandNeedRecursive addr).runState s = (o, s) :=
  production_of_answer_free (.demandNeedRecursive addr) s (o, s)
    (fun _ => KatLang.NeedControl.Memo.completed_sticky _ _ _ addr s cell o hc hs) ho

/-- **A cell completed during discovery is the cell the transitions read.** After ANY disciplined
    computation — every production operation is (`evalUnbounded_disciplined`), so every later row
    of the round — the cell still holds the same completed outcome, and its production demand
    returns it without evaluating. -/
theorem completed_cell_reused_after {α : Type} (m : EvalM α) (hm : KatLang.CallPlan.Disciplined m)
    (addr : Nat) (s : EvalState) (cell : NeedCell) (o : Except Error CountedResult)
    (hc : s.needs[addr]? = some cell) (hs : cell.state = .completed o) (ho : o ≠ .error .fuelExhausted) :
    (demandNeedRecursive addr).runState (m.runState s).2 = (o, (m.runState s).2) := by
  obtain ⟨cell', hc', hk⟩ := hm s addr cell hc
  exact completed_cell_reused addr _ cell' o hc' (hk.completed o hs) ho

/-- The transition reader over the production row formation is disciplined. -/
theorem transitions_disciplined (ctx : EvalCtx) (env : ValEnv) (rows : List Expr) :
    KatLang.CallPlan.Disciplined (OutputRows.formLeftToRight (formOutputRow ctx env) rows) :=
  KatLang.EvaluatorDiscipline.disc_formLeftToRight _
    (fun e => KatLang.EvaluatorDiscipline.evalUnbounded_disciplined (.formOutputRow ctx env e)) rows

/-! ## 7. Shared property caches — what is proved, separately

Context sharing and state threading (§ 1, § 4) are necessary for cache sharing but do not by
themselves prove that a property is evaluated once. The cache claims proved here are about the
production property access (`evalZeroArgPropertyAccessCounted`) and its key. -/

/-- An EXPORTED binding's key is scoped by its OWNING INVOCATION `oi` (the inner-property lifetime
    rule; `none` is the run-scoped binding of a declaring chain no actual call entered): it ignores
    the access kind, context, environment and retained owner context. -/
theorem cacheKey_exported_context_free (k k' : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (hexp : binding.exposure.isExported = true) (ctx ctx' : EvalCtx)
    (env env' : ValEnv) (oc oc' : Option Nat) (oi : Option Nat) :
    zeroArgPropertyCacheKey k owner binding ctx env oc oi =
      zeroArgPropertyCacheKey k' owner binding ctx' env' oc' oi := by
  simp [zeroArgPropertyCacheKey, propertyKeyBindingContext, hexp]

/-- With a retained declaring-owner context `n` and one owning invocation `oi`, a key ignores the
    access kind, context and environment: a LOCAL-only binding keys on `n`, an exported one on `oi`. -/
theorem cacheKey_retained_owner_context (k k' : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (ctx ctx' : EvalCtx) (env env' : ValEnv) (n : Nat) (oi : Option Nat) :
    zeroArgPropertyCacheKey k owner binding ctx env (some n) oi =
      zeroArgPropertyCacheKey k' owner binding ctx' env' (some n) oi := by
  simp [zeroArgPropertyCacheKey, propertyKeyBindingContext]

/-- A LOCAL-only binding's key ignores the owning invocation: it keys on its declaring binding
    context (which already separates two calls of its owner). -/
theorem cacheKey_local_invocation_free (k : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (hlocal : binding.exposure.isExported = false) (ctx : EvalCtx) (env : ValEnv)
    (oc oi oi' : Option Nat) :
    zeroArgPropertyCacheKey k owner binding ctx env oc oi = zeroArgPropertyCacheKey k owner binding ctx env oc oi' := by
  simp [zeroArgPropertyCacheKey, propertyKeyBindingContext, hlocal]

/-- Without a retained owner context, equal explicit inputs — the binding context, the value
    environment and the owning invocation — give the same key (the relevant equality direction; no
    injectivity is claimed). -/
theorem cacheKey_same_inputs (k k' : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef)
    (ctx ctx' : EvalCtx) (env : ValEnv) (hb : ctx.bindingContext = ctx'.bindingContext) (oi : Option Nat) :
    zeroArgPropertyCacheKey k owner binding ctx env none oi =
      zeroArgPropertyCacheKey k' owner binding ctx' env none oi := by
  simp [zeroArgPropertyCacheKey, propertyKeyBindingContext, hb]

/-- A cacheable READ of the publication law whose key holds `v` returns `v` and changes nothing. -/
theorem publication_read_hit (rec : EvalRec) (k : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolved : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (v : CountedResult) (hcache : isCacheableZeroArgPropertyAlgorithm resolved = true)
    (hhit : ZeroArgPropertyCache.lookup s.zeroArgPropertyCache
      (zeroArgPropertyCacheKey k owner binding ctx env (propertyOwnerBindingContext resolved.parent s) (propertyOwnerInvocation resolved.parent s)) = some v) :
    (EvalBody.zeroArgPropertyPublication rec k owner binding resolved ctx env .read).runState s = (.ok v, s) := by
  simp only [EvalBody.zeroArgPropertyPublication, hcache, ite_true, EvalM.bind_runState]
  show (match ZeroArgPropertyCache.lookup s.zeroArgPropertyCache _ with
    | some cached => (pure cached : EvalM CountedResult)
    | none => _).runState s = _
  rw [hhit]; rfl

/-- **A published entry is reused by the production access**: a cacheable property-style read whose
    key (at the read's state) holds `v` returns `v` and leaves the state unchanged — no evaluation,
    no owner mark, no publication — unless it is a REFUSED detached read (`hadmitted`,
    EXPORTED-DETACHED: a local-only read keyed on a detached activation is refused before the cache
    is consulted; an exported binding is never refused, and its key is the reader's). A LOCAL-only
    read is stated outside every retained cell's computation (`hquiet`): inside one it also records
    its input read on that cell (ledger R-1, `noteLocalOnlyRead`), which writes the input records. -/
theorem property_cache_hit_production (k : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolved : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (v : CountedResult) (hcache : isCacheableZeroArgPropertyAlgorithm resolved = true)
    (hhit : ZeroArgPropertyCache.lookup s.zeroArgPropertyCache
      (zeroArgPropertyCacheKey k owner binding ctx env (propertyOwnerBindingContext resolved.parent s) (propertyOwnerInvocation resolved.parent s)) = some v)
    (hadmitted : localOnlyReadRefused binding resolved ctx = false)
    (hquiet : binding.exposure.isExported = false → ctx.inputRecord = none) :
    (evalZeroArgPropertyAccessCounted k owner binding resolved ctx env).runState s = (.ok v, s) := by
  refine production_of_answer_free (.evalZeroArgPropertyAccessCounted k owner binding resolved ctx env .read) s _
    (fun rec => ?_) nofun
  show (EvalBody.evalZeroArgPropertyAccessCounted rec k owner binding resolved ctx env .read).runState s = _
  cases hexp : binding.exposure.isExported with
  | true =>
    -- The request is served (ledger R-1): a hit leaves the state it found, so restoring the served owner set
    -- returns the entry state.
    rw [KatLang.DetachedEvaluation.exported_access_is_detached rec k owner binding resolved ctx env .read s hexp,
      servingDetached_runState]
    split
    · refine publication_read_hit rec k owner binding resolved _ _ s v hcache ?_
      rw [cacheKey_exported_context_free k k owner binding hexp _ ctx _ env _ _ _]
      exact hhit
    · have hpub := publication_read_hit rec k owner binding resolved (ctx.detach s.lexicalActivations.size (chainActivations resolved.parent)) []
        { s with cellInputs :=
          { s.cellInputs with serving := (ctx.detach s.lexicalActivations.size (chainActivations resolved.parent)).servingOwners ++ s.cellInputs.serving } } v hcache (by
            rw [cacheKey_exported_context_free k k owner binding hexp _ ctx _ env _ _ _]
            exact hhit)
      rw [hpub]
      rfl
  | false =>
    rw [KatLang.DetachedEvaluation.local_only_access_is_attached_unmarked rec k owner binding resolved ctx env .read hexp
      (by rw [hadmitted, Bool.and_false]) (hquiet hexp)]
    exact publication_read_hit rec k owner binding resolved ctx env s v hcache hhit

/-- An exported binding's read is never a refused detached read. -/
theorem exported_read_admitted (binding : PropDef) (resolved : Algorithm) (ctx : EvalCtx)
    (hexp : binding.exposure.isExported = true) : localOnlyReadRefused binding resolved ctx = false := by
  simp [localOnlyReadRefused, hexp]

/-- Q-37: an entry published before a production computation survives it with its value — e.g.
    an entry published during discovery survives the round's transitions. -/
theorem published_entry_survives (c : EvalCall) (s : EvalState) (key : ZeroArgPropertyCacheKey)
    (v : CountedResult) (h : ZeroArgPropertyCache.lookup s.zeroArgPropertyCache key = some v) :
    ZeroArgPropertyCache.lookup ((evalUnbounded c).runState s).2.zeroArgPropertyCache key = some v :=
  KatLang.EvaluatorCacheLaws.cache_entries_survive c s key v h

/-- The transition reader over the production row formation keeps every published entry. -/
theorem transitions_keep_cache (ctx : EvalCtx) (env : ValEnv) (rows : List Expr) :
    Preserves KatLang.EvaluatorCacheLaws.CacheKept (OutputRows.formLeftToRight (formOutputRow ctx env) rows) :=
  KatLang.EvaluatorCacheLaws.pres_formLeftToRight _
    (fun e => KatLang.EvaluatorCacheLaws.cache_entries_survive (.formOutputRow ctx env e)) rows

/-- **An EXPORTED property published during discovery is reused by every later read of the
    round.** If the cache holds the exported binding's entry for the owning invocation `oi` at `s₂`
    and `t` keeps the entries of `s₂` (every production computation does), then a property-style
    read of that binding through the production access — in ANY context and environment whose
    declaring chain still has the owning invocation `oi` (`hstable`: the same round, the same call) —
    returns the published value at `t` without evaluating. A read whose chain has ANOTHER owning
    invocation is a different key (`InnerPropertyLifetime.exported_keys_of_distinct_invocations_differ`). -/
theorem exported_publication_reused (k k' : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (hexp : binding.exposure.isExported = true) (resolved : Algorithm)
    (hcache : isCacheableZeroArgPropertyAlgorithm resolved = true)
    (ctx₀ : EvalCtx) (env₀ : ValEnv) (oc oi : Option Nat) (s₂ t : EvalState) (v : CountedResult)
    (hpub : ZeroArgPropertyCache.lookup s₂.zeroArgPropertyCache (zeroArgPropertyCacheKey k owner binding ctx₀ env₀ oc oi) = some v)
    (hkept : KatLang.EvaluatorCacheLaws.CacheKept s₂ t) (ctx : EvalCtx) (env : ValEnv)
    (hstable : propertyOwnerInvocation resolved.parent t = oi) :
    (evalZeroArgPropertyAccessCounted k' owner binding resolved ctx env).runState t = (.ok v, t) := by
  refine property_cache_hit_production k' owner binding resolved ctx env t v hcache ?_
    (exported_read_admitted binding resolved ctx hexp) (fun h => by rw [hexp] at h; cases h)
  rw [hstable, cacheKey_exported_context_free k' k owner binding hexp ctx ctx₀ env env₀ _ oc oi]
  exact hkept _ v hpub

/-- The LOCAL-only counterpart, low level: the read's declaring-owner context must still be the
    retained `n` the entry was published under (`hstable`). A premise here; derived from the
    intervening operations by `OwnerContextStability.local_publication_reused_after_production`.
    A local-only key ignores the owning invocation (`cacheKey_local_invocation_free`), so `oi` is
    whatever the publication recorded. -/
theorem local_publication_reused (k k' : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolved : Algorithm) (hcache : isCacheableZeroArgPropertyAlgorithm resolved = true)
    (hlocal : binding.exposure.isExported = false)
    (ctx₀ : EvalCtx) (env₀ : ValEnv) (n : Nat) (oi : Option Nat) (s₂ t : EvalState) (v : CountedResult)
    (hpub : ZeroArgPropertyCache.lookup s₂.zeroArgPropertyCache (zeroArgPropertyCacheKey k owner binding ctx₀ env₀ (some n) oi) = some v)
    (hkept : KatLang.EvaluatorCacheLaws.CacheKept s₂ t) (ctx : EvalCtx) (env : ValEnv)
    (hstable : propertyOwnerBindingContext resolved.parent t = some n)
    (hadmitted : localOnlyReadRefused binding resolved ctx = false) (hunmarked : ctx.inputRecord = none) :
    (evalZeroArgPropertyAccessCounted k' owner binding resolved ctx env).runState t = (.ok v, t) := by
  refine property_cache_hit_production k' owner binding resolved ctx env t v hcache ?_ hadmitted
    (fun _ => hunmarked)
  rw [hstable, cacheKey_local_invocation_free k' owner binding hlocal ctx env (some n) _ oi,
    cacheKey_retained_owner_context k' k owner binding ctx ctx₀ env env₀ n oi]
  exact hkept _ v hpub

end KatLang.WhileRoundProduction
