import KatLangArityLaws.BodyAdmission
import KatLangArityLaws.EvaluatorInstallation

open KatLang KatLang.EvaluatorCore KatLang.WhileRoundProduction KatLang.BodyAdmission

/-!
# The body admission is a pure decision

`ActivatedBody.check` is the one admission every reader of a non-builtin body makes before it enters
the body (ledger row E-27, `BodyAdmission.lean`). Its two refusals — a clause family read as a value, a
user body without written output — inspect only the body, so the decision is the pure
`ActivatedBody.admissionError?` (`Algorithm → Option Error`), and `check`, the readers' one entry
point, is that decision lifted into `EvalM`. A name declared twice is no body check: the public
admission check refuses the tree (ledger row E-6).

* **The entry point (§ 1).** At every entry state, and followed by any continuation, the admission is
  the decision's refusal from the entry state, the continuation never running, or the continuation
  from the entry state (`check_runState`, `check_bind`, `check_bind_runState`).
* **The decision (§ 2).** `Passes a` holds exactly when the decision admits `a` and `Fails a e`
  exactly when it refuses `a` with `e` (`passes_iff`, `fails_iff`), so every law stated with those
  predicates (`WhileRoundProduction.lean`, `BodyAdmission.lean`, `FiniteLoopCorrespondence.lean`) is a
  law of the pure decision. The refusals are `admissionError?_conditional` and
  `admissionError?_missing_output`, the admission `admissionError?_admits`, and
  `admissionError?_kinds` says what each body shape is refused with. Only a clause family is refused
  as a value, and a family has no written output to miss (`conditional_refusal_exclusive`), so the two
  refusals never compete: asking the conditional refusal last decides every body the same way
  (`conditionalLast_eq`).
* **Where the check happens (§ 3).** At the four body readers, a refusal preserves the entry state
  (`readers_refuse`, `readRows_refuse`), and an admitted non-builtin body is entered once
  (`readers_admit`). These follow from `readers_fail_with_admission`, `readRows_check_fails` and
  `readers_entered` through § 2. A parameterless property owner is also checked before entry
  (`property_read_refuses`, `property_read_admits`). A property read with parameter patterns first
  binds the empty supply. If binding fails, that failure is returned. If it succeeds, the reader
  mints the binding context before checking the body (`property_read_binds_first`). FUEL:
  the check takes no fuel of its own and precedes every child request, so at every fuel `n + 1` a
  refused body is the refusal from the entry state (`fuel_readers_refuse`), and so it is at
  production, without a completion premise (`production_readers_refuse`).

Executed witnesses, a successful entry and negative controls for each position:
`BodyAdmissionDecisionGuards.lean`.
-/

namespace KatLang.BodyAdmissionDecision

/-! ## 1. The lifted entry point -/

/-- A failure skips every continuation, from every entry state. -/
theorem error_bind {α β : Type} (e : Error) (k : α → EvalM β) :
    (EvalM.error e >>= k) = (EvalM.error e : EvalM β) :=
  EvalM.ext fun s => by rw [EvalM.bind_runState]; rfl

/-- **The entry point** at every entry state: the decision's refusal as the error, otherwise
    success — and the exit state IS the entry state. -/
theorem check_runState (a : Algorithm) (s : EvalState) :
    (ActivatedBody.check a).runState s =
      ((match ActivatedBody.admissionError? a with
        | some e => .error e
        | none => .ok ()), s) := by
  unfold ActivatedBody.check
  cases ActivatedBody.admissionError? a <;> rfl

/-- **The entry point followed by ANY continuation `k`**, as an evaluator value: a refusal is that
    error and `k` never runs; an admitted body is `k ()`. -/
theorem check_bind {β : Type} (a : Algorithm) (k : Unit → EvalM β) :
    (ActivatedBody.check a >>= k) =
      (match ActivatedBody.admissionError? a with
       | some e => EvalM.error e
       | none => k ()) := by
  unfold ActivatedBody.check
  cases ActivatedBody.admissionError? a with
  | some e => exact error_bind e k
  | none => rfl

/-- The same at every entry state: a refusal from the entry state, or `k ()` from the entry state. -/
theorem check_bind_runState {β : Type} (a : Algorithm) (k : Unit → EvalM β) (s : EvalState) :
    (ActivatedBody.check a >>= k).runState s =
      (match ActivatedBody.admissionError? a with
       | some e => (.error e, s)
       | none => (k ()).runState s) := by
  rw [check_bind]
  cases ActivatedBody.admissionError? a <;> rfl

/-! ## 2. The pure decision -/

/-- The checks pass exactly when the decision admits the body. -/
theorem passes_iff (a : Algorithm) : Passes a ↔ ActivatedBody.admissionError? a = none := by
  constructor
  · intro h
    have h₁ := h EvalState.empty
    rw [check_runState] at h₁
    cases hd : ActivatedBody.admissionError? a with
    | none => rfl
    | some e =>
      rw [hd] at h₁
      simp at h₁
      cases h₁
  · intro h s
    rw [check_runState, h]

/-- The checks fail with `e` exactly when the decision refuses the body with `e`. -/
theorem fails_iff (a : Algorithm) (e : Error) :
    Fails a e ↔ ActivatedBody.admissionError? a = some e := by
  constructor
  · intro h
    have h₁ := h EvalState.empty
    rw [check_runState] at h₁
    cases hd : ActivatedBody.admissionError? a with
    | none =>
      rw [hd] at h₁
      simp at h₁
      cases h₁
    | some e' =>
      rw [hd] at h₁
      simp at h₁
      cases h₁
      rfl
  · intro h s
    rw [check_runState, h]

/-- **A clause family read as a value.** -/
theorem admissionError?_conditional (a : Algorithm) (err : Error)
    (hc : conditionalValueAccessError? "conditional" a = some err) :
    ActivatedBody.admissionError? a = some err := by
  unfold ActivatedBody.admissionError?
  rw [hc]

/-- **A user body without written output.** -/
theorem admissionError?_missing_output (p : Option ScopeCtx) (pp : List ParameterPattern)
    (o : List Expr) (pr : List PropDef) (d : Option PropertyIdentity) :
    ActivatedBody.admissionError? (.mk p pp o pr [] d) = some (Error.missingOutput .own) := rfl

/-- **A successful admission**: a user body with written output. -/
theorem admissionError?_admits (p : Option ScopeCtx) (pp : List ParameterPattern) (o : List Expr)
    (pr : List PropDef) (e : Expr) (rows : List Expr) (d : Option PropertyIdentity) :
    ActivatedBody.admissionError? (.mk p pp o pr (e :: rows) d) = none := rfl

/-- A clause family is always refused as a value: its flat multi-binder compatibility core reports
    its ordinary call arity, any other family `noMatchingBranch`. -/
theorem conditional_family_refused (p : Option ScopeCtx) (opens : List Expr) (bs : List CondBranch)
    (d : Option PropertyIdentity) :
    ∃ err, conditionalValueAccessError? "conditional" (.conditional p opens bs d) = some err := by
  unfold conditionalValueAccessError?
  cases flatBinderUserEquivalent? (.conditional p opens bs d) with
  | some simple => exact ⟨_, rfl⟩
  | none => exact ⟨_, rfl⟩

/-- **The two refusals never compete.** Only a clause family is refused as a value, and a family has
    no written output to miss. -/
theorem conditional_refusal_exclusive (a : Algorithm) (err : Error)
    (hc : conditionalValueAccessError? "conditional" a = some err) :
    ∀ p pp o pr d, a ≠ Algorithm.mk p pp o pr [] d := by
  cases a with
  | conditional _ _ _ _ => exact fun _ _ _ _ _ h => Algorithm.noConfusion h
  | _ => exact nomatch hc

/-- The two refusals with the clause-family refusal LAST. -/
def conditionalLast (a : Algorithm) : Option Error :=
  match a with
  | .mk _ _ _ _ [] _ => some (Error.missingOutput .own)
  | _ => conditionalValueAccessError? "conditional" a

/-- The place of the conditional refusal is not observable: first or last, every body is decided the
    same way. -/
theorem conditionalLast_eq (a : Algorithm) : conditionalLast a = ActivatedBody.admissionError? a := by
  cases a with
  | mk _ _ _ _ rows _ => cases rows <;> rfl
  | conditional p opens bs d =>
    show conditionalValueAccessError? "conditional" (.conditional p opens bs d) = _
    unfold ActivatedBody.admissionError?
    cases conditionalValueAccessError? "conditional" (.conditional p opens bs d) <;> rfl
  | _ => rfl

/-- **What each body shape is refused with.** A user body: a missing output; a clause family: always
    its value refusal; an alias: nothing; a builtin: nothing (no reader asks: each reads a builtin body
    as the bare builtin refusal before any admission, `bare_builtin_reads_fail`). -/
theorem admissionError?_kinds (a : Algorithm) (e : Error) (h : ActivatedBody.admissionError? a = some e) :
    (∃ p opens bs d, a = Algorithm.conditional p opens bs d ∧
      conditionalValueAccessError? "conditional" a = some e) ∨
    ((∃ p pp o pr d, a = Algorithm.mk p pp o pr [] d) ∧ e = Error.missingOutput .own) := by
  cases a with
  | mk p pp o pr rows d =>
    cases rows with
    | nil =>
      rw [admissionError?_missing_output p pp o pr d] at h
      injection h with h
      exact .inr ⟨⟨p, pp, o, pr, d, rfl⟩, h.symm⟩
    | cons r rows =>
      rw [admissionError?_admits p pp o pr r rows d] at h
      exact nomatch h
  | conditional p opens bs d =>
    obtain ⟨err, hc⟩ := conditional_family_refused p opens bs d
    rw [admissionError?_conditional _ err hc] at h
    exact .inl ⟨p, opens, bs, d, rfl, h ▸ hc⟩
  | builtin _ => exact nomatch h
  | alias p opens pr t d r => exact nomatch h

/-- The decision never refuses with the R7 incomplete outcome. -/
theorem admissionError?_ne_fuelExhausted (a : Algorithm) (e : Error)
    (h : ActivatedBody.admissionError? a = some e) : e ≠ .fuelExhausted := by
  rcases admissionError?_kinds a e h with ⟨p, opens, bs, d, rfl, hc⟩ | ⟨_, rfl⟩
  · unfold conditionalValueAccessError? at hc
    cases hf : flatBinderUserEquivalent? (.conditional p opens bs d) with
    | some simple =>
      rw [hf] at hc
      injection hc with hc
      rw [← hc]
      nofun
    | none =>
      rw [hf] at hc
      injection hc with hc
      rw [← hc]
      nofun
  · nofun

/-! ## 3. Where the check happens -/

/-- **ENTRY, refused.** Whichever of the four readers reads a refused non-builtin body, the
    decision's refusal from the entry state: no entry, no row, no state change — for EVERY evaluator
    answer `rec` (`readers_fail_with_admission`, through `fails_iff`). -/
theorem readers_refuse (rec : EvalRec) (a : Algorithm) (ha : NotBuiltin a) (e : Error)
    (h : ActivatedBody.admissionError? a = some e) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (EvalBody.evalAlgOutputPreparedCore rec a ctx env).runState s = (.error e, s) ∧
    (EvalBody.evalExplicitSequenceValueItems rec a ctx env).runState s = (.error e, s) ∧
    (EvalBody.evalAlgOutputSlots rec a ctx env).runState s = (.error e, s) ∧
    (EvalBody.whileVerdictSlots rec a ctx env).runState s = (.error e, s) :=
  readers_fail_with_admission rec a ha e ((fails_iff a e).2 h) ctx env s

/-- The activated-body boundary refuses the same way, for EVERY row-forming capability and row
    reader. -/
theorem readRows_refuse {α : Type} (form : EvalCtx → ValEnv → Expr → EvalM (List Result))
    (read : (Expr → EvalM (List Result)) → List Expr → EvalM α) (a : Algorithm) (ha : NotBuiltin a)
    (e : Error) (h : ActivatedBody.admissionError? a = some e) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    (ActivatedBody.readRows form read a ctx env).runState s = (.error e, s) :=
  readRows_check_fails form read a ha e ((fails_iff a e).2 h) ctx env s

/-- **ENTRY, admitted.** An admitted body is entered ONCE and every reader's continuation runs in
    the entered context from the entered state (`readers_entered`, through `passes_iff`). -/
theorem readers_admit (rec : EvalRec) (a : Algorithm) (ha : NotBuiltin a)
    (h : ActivatedBody.admissionError? a = none) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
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
        (enteredState a ctx env s) :=
  readers_entered rec a ha ((passes_iff a).2 h) ctx env s

/-- **A property read of a parameterless owner** asks the decision first, from the entry state: a
    refusal leaves the state unchanged — no declaring context read, no entry, no row. -/
theorem property_read_refuses (rec : EvalRec) (p : Option ScopeCtx) (op : List Expr)
    (pr : List PropDef) (o : List Expr) (d : Option PropertyIdentity) (e : Error)
    (h : ActivatedBody.admissionError? (.mk p [] op pr o d) = some e) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    (EvalBody.evalPropertyDemandCounted rec (.mk p [] op pr o d) ctx env).runState s = (.error e, s) := by
  show (ActivatedBody.check (.mk p [] op pr o d) >>= fun _ => _).runState s = _
  rw [check_bind_runState, h]

/-- An admitted parameterless owner continues, from the entry state, exactly as the property read
    did after the admission: its declaring context, ONE entry, its rows. -/
theorem property_read_admits (rec : EvalRec) (p : Option ScopeCtx) (op : List Expr)
    (pr : List PropDef) (o : List Expr) (d : Option PropertyIdentity)
    (h : ActivatedBody.admissionError? (.mk p [] op pr o d) = none) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    (EvalBody.evalPropertyDemandCounted rec (.mk p [] op pr o d) ctx env).runState s =
      ((do
        let inherited := (propertyOwnerBindingContext p (← get)).getD ctx.bindingContext
        let pushedCtx ← enterPropertyOwnerBody (.mk p [] op pr o d) ctx env inherited
        let out ← rec.evalOutputRowsPreparedCore o pushedCtx env
        pure out.counted) : EvalM CountedResult).runState s := by
  show (ActivatedBody.check (.mk p [] op pr o d) >>= fun _ => _).runState s = _
  rw [check_bind_runState, h]
  rfl

/-- **DEMAND BEFORE THE DECISION.** A property read of an owner whose pattern list is not empty binds
    the empty supply and mints the bound context FIRST; only then is the decision asked. A refusal is
    therefore reported from the state the binding left, and a pattern list that rejects the empty
    supply fails as the binder fails, whatever the decision would say. -/
theorem property_read_binds_first (rec : EvalRec) (p : Option ScopeCtx) (head : ParameterPattern)
    (tail : List ParameterPattern) (op : List Expr) (pr : List PropDef) (o : List Expr)
    (d : Option PropertyIdentity) (e : Error)
    (h : ActivatedBody.admissionError? (.mk p (head :: tail) op pr o d) = some e) (ctx : EvalCtx)
    (env : ValEnv) :
    EvalBody.evalPropertyDemandCounted rec (.mk p (head :: tail) op pr o d) ctx env =
      ((do
        let some bindings ← bindNeedPatterns rec.bindingChannels
            ((Algorithm.parameterPatterns (.mk p (head :: tail) op pr o d)).map NeedPattern.ofParameter) []
          | throw Error.badArity
        let _ ← needBindingContext ctx bindings
        EvalM.error e) : EvalM CountedResult) := by
  rw [EvaluatorInstallation.property_demand_binds]
  simp only [check_bind, h]
  rfl

/-- A step that fails with an ordinary error at `s` fails so at the next fuel, from `s`. -/
private theorem fuel_of_step (c : EvalCall) (n : Nat) (s : EvalState) (e : Error)
    (he : e ≠ .fuelExhausted) (hstep : (evalStep (evalFuel n) c).runState s = (.error e, s)) :
    (evalFuel (n + 1) c).runState s = (.error e, s) := by
  rw [evalFuel_succ, normalize_of_complete _ s (by rw [hstep]; intro h'; apply he; injection h'),
    hstep]

/-- **FUEL.** The check is part of the reader's own evaluator step and takes no fuel of its own: at
    EVERY fuel `n + 1` a refused non-builtin body is the refusal from the entry state, before any
    child request. -/
theorem fuel_readers_refuse (n : Nat) (a : Algorithm) (ha : NotBuiltin a) (e : Error)
    (h : ActivatedBody.admissionError? a = some e) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalFuel (n + 1) (.evalAlgOutputPreparedCore a ctx env)).runState s = (.error e, s) ∧
    (evalFuel (n + 1) (.evalExplicitSequenceValueItems a ctx env)).runState s = (.error e, s) ∧
    (evalFuel (n + 1) (.evalAlgOutputSlots a ctx env)).runState s = (.error e, s) ∧
    (evalFuel (n + 1) (.whileVerdictSlots a ctx env)).runState s = (.error e, s) := by
  have he := admissionError?_ne_fuelExhausted a e h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := readers_refuse (evalFuel n) a ha e h ctx env s
  exact ⟨fuel_of_step (.evalAlgOutputPreparedCore a ctx env) n s e he h₁,
    fuel_of_step (.evalExplicitSequenceValueItems a ctx env) n s e he h₂,
    fuel_of_step (.evalAlgOutputSlots a ctx env) n s e he h₃,
    fuel_of_step (.whileVerdictSlots a ctx env) n s e he h₄⟩

/-- **At production**, from every entry state and without a completion premise: the refusal, the
    state unchanged, at all four readers. -/
theorem production_readers_refuse (a : Algorithm) (ha : NotBuiltin a) (e : Error)
    (h : ActivatedBody.admissionError? a = some e) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalAlgOutputPreparedCore a ctx env).runState s = (.error e, s) ∧
    (evalExplicitSequenceValueItems a ctx env).runState s = (.error e, s) ∧
    (evalAlgOutputSlots a ctx env).runState s = (.error e, s) ∧
    (whileVerdictSlots a ctx env).runState s = (.error e, s) := by
  have he := admissionError?_ne_fuelExhausted a e h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact production_of_answer_free (.evalAlgOutputPreparedCore a ctx env) s _
      (fun rec => (readers_refuse rec a ha e h ctx env s).1) (by intro h'; apply he; injection h')
  · exact production_of_answer_free (.evalExplicitSequenceValueItems a ctx env) s _
      (fun rec => (readers_refuse rec a ha e h ctx env s).2.1) (by intro h'; apply he; injection h')
  · exact production_of_answer_free (.evalAlgOutputSlots a ctx env) s _
      (fun rec => (readers_refuse rec a ha e h ctx env s).2.2.1) (by intro h'; apply he; injection h')
  · exact production_of_answer_free (.whileVerdictSlots a ctx env) s _
      (fun rec => (readers_refuse rec a ha e h ctx env s).2.2.2) (by intro h'; apply he; injection h')

end KatLang.BodyAdmissionDecision
