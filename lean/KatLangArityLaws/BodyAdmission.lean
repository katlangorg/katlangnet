import KatLangArityLaws.FiniteLoopCorrespondence

open KatLang KatLang.EvaluatorCore KatLang.WhileRoundProduction

/-!
# The ONE body admission and the bare builtin refusal

Four evaluator operations READ an algorithm body: the two row readers that share
`ActivatedBody.readRows` (`EvalBody.evalAlgOutputSlots`, `EvalBody.whileVerdictSlots`), the output
reader `EvalBody.evalAlgOutputPreparedCore` and the written-slot reader
`EvalBody.evalExplicitSequenceValueItems`. Each makes the same decision before anything else:

* a BUILTIN body is the bare builtin refusal `bareBuiltinError` — `tick` requires invocation
  (`bareBuiltinError_tick`), every other builtin is the arity error its empty call reports
  (`bareBuiltinError_arity`), over the WHOLE builtin universe, the internal pipeline builtins a host
  may build included. Nothing is checked, entered or read, and the entry state is the exit state
  (`bare_builtin_reads_fail`, for every evaluator answer; `production_bare_builtin_reads_fail`, at
  production). An actual invocation is the builtin dispatch (`EvalBody.applyBuiltinCounted`), never
  this refusal;
* any other body passes THE body admission `ActivatedBody.check` — a clause family read as a value,
  then a user body without written output — which is ONE definition, so the refusal cannot differ
  between readers (`readers_fail_with_admission`), and is entered ONCE (`enterAlgorithmBody`); the
  reader's own continuation then reads the rows in the entered context from the entered state
  (`FiniteLoop.prepared_body`, `explicit_items_admitted`, `readers_entered`).

## Old/new equations of the row readers (§ 4, a frozen layer)

At HEAD `1c058725` (2026-12-02) every builtin arm bound a success continuation behind the retired
evalBuiltinValueCounted (frozen as `legacyBuiltinValueCounted`) — for the row readers, the `atomic`
argument of `readRows` (`pure [out.fst]`, `WhileRound.ofSupply [out.fst]`). That value failed for
every builtin, so no continuation could run. § 4 keeps the row readers of that revision (`legacy*`)
and proves the current ones EQUAL to them, as `EvalM` values: for every evaluator answer `rec`, every
entry state, every outcome with its error kind, payload and context, and every exit state; for
`readRows`, for EVERY former continuation `atomic` and every `form` / `read` (`legacyReadRows_eq`).
Whole-run executions of the four readers and both output shapes are `BodyAdmissionGuards.lean`.
-/

namespace KatLang.BodyAdmission

/-! ## 1. The bare builtin refusal over the builtin universe -/

/-- A bare `tick` requires invocation. -/
theorem bareBuiltinError_tick :
    bareBuiltinError .tickBuiltin = Error.illegalInEval (builtinInvocationRequiredMessage .tickBuiltin) :=
  rfl

/-- Every other builtin — the surface builtins and the internal pipeline builtins alike — keeps the
    very arity error its empty call reports. -/
theorem bareBuiltinError_arity (b : Builtin) (h : b ≠ .tickBuiltin) :
    bareBuiltinError b = builtinArityError b 0 := by
  cases b <;> first | exact absurd rfl h | rfl

/-- The refusal leaves the state unchanged: it is the entry state, whatever that state is. -/
theorem bareBuiltinError_runState {α : Type} (b : Builtin) (s : EvalState) :
    (EvalM.error (bareBuiltinError b) : EvalM α).runState s = (.error (bareBuiltinError b), s) := rfl

/-- Every read of a builtin body is the refusal, for EVERY evaluator answer `rec`: no child request,
    no check, no entry, no row. -/
theorem bare_builtin_reads_fail (rec : EvalRec) (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    EvalBody.evalAlgOutputPreparedCore rec (.builtin b) ctx env = .error (bareBuiltinError b) ∧
    EvalBody.evalExplicitSequenceValueItems rec (.builtin b) ctx env = .error (bareBuiltinError b) ∧
    EvalBody.evalAlgOutputSlots rec (.builtin b) ctx env = .error (bareBuiltinError b) ∧
    EvalBody.whileVerdictSlots rec (.builtin b) ctx env = .error (bareBuiltinError b) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- At production, from every entry state and without a completion premise: the refusal, the state
    unchanged. -/
theorem production_bare_builtin_reads_fail (b : Builtin) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalAlgOutputPreparedCore (.builtin b) ctx env).runState s = (.error (bareBuiltinError b), s) ∧
    (evalExplicitSequenceValueItems (.builtin b) ctx env).runState s = (.error (bareBuiltinError b), s) ∧
    (evalAlgOutputSlots (.builtin b) ctx env).runState s = (.error (bareBuiltinError b), s) ∧
    (whileVerdictSlots (.builtin b) ctx env).runState s = (.error (bareBuiltinError b), s) :=
  ⟨production_of_answer_free (.evalAlgOutputPreparedCore (.builtin b) ctx env) s _ (fun _ => rfl)
      (by intro h; apply bareBuiltinError_ne_fuelExhausted b; injection h),
   production_of_answer_free (.evalExplicitSequenceValueItems (.builtin b) ctx env) s _ (fun _ => rfl)
      (by intro h; apply bareBuiltinError_ne_fuelExhausted b; injection h),
   (production_builtin_body_refused b ctx env s).2,
   (production_builtin_body_refused b ctx env s).1⟩

/-! ## 2. The ONE admission of a non-builtin body -/

/-- Every algorithm is a builtin or not one (by cases: no classical choice). -/
theorem builtin_or_notBuiltin (a : Algorithm) : (∃ b, a = .builtin b) ∨ NotBuiltin a := by
  cases a with
  | builtin b => exact .inl ⟨b, rfl⟩
  | _ => exact .inr (fun _ h => by cases h)

/-- The written-slot reader of a non-builtin body IS the admission, one body entry and the
    written-slot loop over the entered context (by definition). -/
theorem explicit_items_admitted (rec : EvalRec) (a : Algorithm) (ha : NotBuiltin a) (ctx : EvalCtx)
    (env : ValEnv) :
    EvalBody.evalExplicitSequenceValueItems rec a ctx env =
      (ActivatedBody.check a >>= fun _ => enterAlgorithmBody a ctx env >>= fun pushed =>
        rec.evalExplicitSequenceValueRowSlots (Algorithm.output a) pushed env) := by
  cases a with
  | builtin b => exact absurd rfl (ha b)
  | _ => rfl

/-- ONE admission decision: whichever of the four readers reads a non-builtin body, a failed
    admission is the admission's error from the entry state — no entry, no row, no state change. -/
theorem readers_fail_with_admission (rec : EvalRec) (a : Algorithm) (ha : NotBuiltin a) (e : Error)
    (hf : Fails a e) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (EvalBody.evalAlgOutputPreparedCore rec a ctx env).runState s = (.error e, s) ∧
    (EvalBody.evalExplicitSequenceValueItems rec a ctx env).runState s = (.error e, s) ∧
    (EvalBody.evalAlgOutputSlots rec a ctx env).runState s = (.error e, s) ∧
    (EvalBody.whileVerdictSlots rec a ctx env).runState s = (.error e, s) := by
  refine ⟨?_, ?_, readRows_check_fails _ _ a ha e hf ctx env s,
    readRows_check_fails _ _ a ha e hf ctx env s⟩
  · rw [FiniteLoop.prepared_body rec a ha, EvalM.bind_runState, hf s]
  · rw [explicit_items_admitted rec a ha, EvalM.bind_runState, hf s]

/-- An admitted body is entered ONCE and every reader's continuation runs in the entered context
    from the entered state (`enteredCtx` / `enteredState`: one lexical activation exactly when the
    entry records one). -/
theorem readers_entered (rec : EvalRec) (a : Algorithm) (ha : NotBuiltin a) (hp : Passes a)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (EvalBody.evalAlgOutputPreparedCore rec a ctx env).runState s =
      (rec.evalOutputRowsPreparedCore a.output (enteredCtx a ctx s) env).runState
        (enteredState a ctx env s) ∧
    (EvalBody.evalExplicitSequenceValueItems rec a ctx env).runState s =
      (rec.evalExplicitSequenceValueRowSlots a.output (enteredCtx a ctx s) env).runState
        (enteredState a ctx env s) ∧
    (EvalBody.evalAlgOutputSlots rec a ctx env).runState s =
      (OutputRows.formLeftToRight (rec.formOutputRow (enteredCtx a ctx s) env) a.output).runState
        (enteredState a ctx env s) ∧
    (EvalBody.whileVerdictSlots rec a ctx env).runState s =
      (WhileRound.conditionFirst (rec.formOutputRow (enteredCtx a ctx s) env) a.output).runState
        (enteredState a ctx env s) := by
  refine ⟨?_, ?_, readRows_entered _ _ a ha hp ctx env s, readRows_entered _ _ a ha hp ctx env s⟩
  · rw [FiniteLoop.prepared_body rec a ha, EvalM.bind_runState, hp s]
    simp only
    rw [EvalM.bind_runState, enter_run]
  · rw [explicit_items_admitted rec a ha, EvalM.bind_runState, hp s]
    simp only
    rw [EvalM.bind_runState, enter_run]

/-! ## 3. The builtin universe is closed

`allBuiltins` lists every builtin; `allBuiltins_complete` proves the list is the whole universe, so
the executable sweep in `BodyAdmissionGuards.lean` covers every builtin a host can build. -/

def allBuiltins : List Builtin :=
  [.ifBuiltin, .whileBuiltin, .repeatBuiltin, .atomsBuiltin, .rangeBuiltin, .filterBuiltin,
   .mapBuiltin, .orderBuiltin, .orderDescBuiltin, .countBuiltin, .containsBuiltin, .firstBuiltin,
   .lastBuiltin, .distinctBuiltin, .takeBuiltin, .skipBuiltin, .minBuiltin, .maxBuiltin, .sumBuiltin,
   .avgBuiltin, .reduceBuiltin, .tickBuiltin, .mappedBuiltin, .keptBuiltin, .takenBuiltin,
   .materializedBuiltin]

theorem allBuiltins_complete (b : Builtin) : b ∈ allBuiltins := by
  cases b <;> simp [allBuiltins]

/-! ## 4. Old/new equations

The row readers as they stood at HEAD `1c058725`, frozen VERBATIM — the only textual change is the
qualified name `ActivatedBody.check` where the original, inside `namespace ActivatedBody`, wrote
`check`. Every builtin arm binds its success continuation behind `legacyBuiltinValueCounted`. -/

/-- The retired evalBuiltinValueCounted, as it stood before this refactor. -/
def legacyBuiltinValueCounted : Builtin -> EvalM CountedResult
  | b =>
      if builtinMinimumArity b == 0 then
        .error (Error.illegalInEval (builtinInvocationRequiredMessage b))
      else
        .error (builtinArityError b 0)

/-- `ActivatedBody.readRows` before this refactor, with its builtin continuation `atomic`. -/
def legacyReadRows {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α)
    (atomic : CountedResult → EvalM α) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM α :=
  match a with
  | .builtin b => do
      let out <- legacyBuiltinValueCounted b
      atomic out
  | _ => do
      ActivatedBody.check a
      let pushedCtx <- enterAlgorithmBody a ctx env
      read (form pushedCtx env) (Algorithm.output a)

/-- `EvalBody.evalAlgOutputSlots` before this refactor. -/
def legacyEvalAlgOutputSlots (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    EvalM (List Result) :=
  legacyReadRows rec.formOutputRow OutputRows.formLeftToRight (fun out => pure [out.fst]) a ctx env

/-- `EvalBody.whileVerdictSlots` before this refactor. -/
def legacyWhileVerdictSlots (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    EvalM (Option (List Result)) :=
  legacyReadRows rec.formOutputRow WhileRound.conditionFirst
    (fun out => WhileRound.ofSupply [out.fst]) a ctx env

/-- The legacy builtin value IS the refusal, for every builtin. -/
theorem legacyBuiltinValueCounted_eq (b : Builtin) :
    legacyBuiltinValueCounted b = .error (bareBuiltinError b) := by
  cases b <;> rfl

/-- So its success continuation never runs: binding ANY continuation is the refusal, as an `EvalM`
    value — for every entry state, the state unchanged. -/
theorem legacy_builtin_then {β : Type} (b : Builtin) (k : CountedResult → EvalM β) :
    (legacyBuiltinValueCounted b >>= k) = .error (bareBuiltinError b) := by
  rw [legacyBuiltinValueCounted_eq]
  exact EvalM.ext fun s => by rw [EvalM.bind_runState]; rfl

/-- The statement the row readers' builtin arm carried before the refactor (the former
    readRows_builtin) still holds over the frozen value, for EVERY continuation `atomic`. -/
theorem readRows_builtin_legacy {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α) (atomic : CountedResult → EvalM α)
    (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    ActivatedBody.readRows form read (.builtin b) ctx env = (legacyBuiltinValueCounted b >>= atomic) :=
  (legacy_builtin_then b atomic).symm

/-- So does the former production_builtin_body_atomic, now without its completion premise. -/
theorem production_builtin_body_atomic_legacy (b : Builtin) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    (whileVerdictSlots (.builtin b) ctx env).runState s =
      (legacyBuiltinValueCounted b >>= fun out => WhileRound.ofSupply [out.fst]).runState s := by
  rw [(production_builtin_body_refused b ctx env s).1, legacy_builtin_then] <;> rfl

/-- **The row readers.** For EVERY `form`, `read` and former builtin continuation `atomic`, the
    current shared boundary IS the legacy one. -/
theorem legacyReadRows_eq {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α) (atomic : CountedResult → EvalM α)
    (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    legacyReadRows form read atomic a ctx env = ActivatedBody.readRows form read a ctx env := by
  cases a with
  | builtin b => exact legacy_builtin_then b atomic
  | _ => rfl

theorem legacyEvalAlgOutputSlots_eq (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    legacyEvalAlgOutputSlots rec a ctx env = EvalBody.evalAlgOutputSlots rec a ctx env :=
  legacyReadRows_eq rec.formOutputRow OutputRows.formLeftToRight (fun out => pure [out.fst]) a ctx env

theorem legacyWhileVerdictSlots_eq (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    legacyWhileVerdictSlots rec a ctx env = EvalBody.whileVerdictSlots rec a ctx env :=
  legacyReadRows_eq rec.formOutputRow WhileRound.conditionFirst
    (fun out => WhileRound.ofSupply [out.fst]) a ctx env

end KatLang.BodyAdmission
