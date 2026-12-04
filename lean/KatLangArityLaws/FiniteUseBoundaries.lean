import KatLangArityLaws.FiniteLoopCorrespondence
import KatLangArityLaws.RecursiveMapWholeRead

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.WhileRoundProduction
open Lean.Order

/-!
# The limits of finite use (ledger E-1, December 2026)

`EvaluatorCore` § Finite use derives finite use from the ordered dialogue. Every sequential
computation that completes over production is its run over every large enough fuel iterate
(`Sequential.fuel_eventually`). Production folds through its own bodies (`production_folds`), and
it is a fixed point of the evaluator step up to the normalization of incompleteness
(`production_fixpoint`). `WhileRoundProduction` restates finite use as `Sequential.fuelReached` and
`Sequential.finite`. The kernel examples below show where these statements stop. They are stated
at valid argument types. The finite-use result assumes completion of the run under consideration.
Reachability of the constructed states from a public program is outside these examples.

* **A threshold, not a bound** (§ 1). `n` nested negations complete at fuel `2n + 1`
  (`negs_upper`, `negs_production`) and are incomplete at every fuel `m ≤ n` (`negs_lower`), so no
  fuel serves every call (`no_uniform_bound_over_calls`). One sequential computation that reads its
  request depth from the state is `FuelReached` (`depthB_fuelReached`), yet no fuel serves all of
  its entry states (`no_uniform_bound_over_states`).
* **The completion premise is needed** (§ 2). Production keeps the noncanonical entry state of a
  request that never completes, while every fuel iterate returns THE canonical incomplete outcome
  (`demand6_production`), so `FuelReached` without its premise is false
  (`premise_free_fuelReached_false`).
* **The raw fixed point is false** (§ 3). Production and its body over production can both be
  incomplete with different retained states (`body_runL`), so `production_fixpoint` holds only
  after normalization (`raw_fixpoint_false`).
* **Monotonicity is not enough** (§ 4). A monotone, classical computation that tests infinitely
  many requests at once completes over production and over no fuel iterate
  (`askAll_not_fuelReached`), so it has no `Sequential` witness (`askAll_not_sequential`).
* **`Finite` does not give `Sequential`** (§ 5). A computation that succeeds exactly when one fixed
  request returns a marked incomplete pair is `Finite` (`inspectBad_finite`) and has no
  `Sequential` witness (`inspectBad_not_sequential`). A theorem about arbitrary `Finite` callbacks
  therefore does not acquire a `Sequential` premise.

Positive controls: every evaluator body is `Finite` through its dialogue, and so is a single
recursive call (the examples at the end of § 1).
-/

namespace KatLang.FiniteUseBoundaries
open KatLang.RecursiveMapWholeRead

/-! ## 1. A threshold, not a bound: nested negation -/

-- `n + 1` patterns clash with the `Expr` `+` notation of the CoreTests DSL that
-- `RecursiveMapWholeRead` imports, so the definitions match on `Nat.succ`.

/-- `n` nested unary minuses around `1`. -/
def negs : Nat → Expr
  | 0 => .num 1
  | Nat.succ n => .unary .minus (negs n)

/-- The value of `negs n`. -/
def negVal : Nat → Int
  | 0 => 1
  | Nat.succ n => - negVal n

theorem unary_minus_step (rec : EvalRec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState)
    (v : Int) (k : Nat) (h : (rec (.evalCounted e ctx env)).runState s = (.ok (.atom v, k), t)) :
    (evalStep rec (.evalUnaryCounted .minus e ctx env)).runState s = (.ok (.atom (-v), 1), t) := by
  have he : (rec.eval e ctx env).runState s = (.ok (.atom v), t) := by
    show ((rec (.evalCounted e ctx env)) >>= fun out => pure out.fst).runState s = _
    rw [EvalM.bind_runState, h]; rfl
  show (EvalBody.evalUnaryCounted rec .minus e ctx env).runState s = _
  unfold EvalBody.evalUnaryCounted
  rw [EvalM.bind_runState, he]
  rfl

/-- `negs n` completes by fuel `2n + 1`, from every state, without changing it. -/
theorem negs_upper (ctx : EvalCtx) (env : ValEnv) : ∀ (n : Nat) (s : EvalState),
    (evalFuel (2 * n + 1) (.evalCounted (negs n) ctx env)).runState s = (.ok (.atom (negVal n), 1), s)
  | 0, _ => rfl
  | Nat.succ n, s => by
    have ih := negs_upper ctx env n s
    have hu : (evalFuel (2 * n + 2) (.evalUnaryCounted .minus (negs n) ctx env)).runState s =
        (.ok (.atom (-negVal n), 1), s) := by
      rw [evalFuel_succ, normalize_of_complete _ s (by rw [unary_minus_step _ _ _ _ s s _ 1 ih]; nofun),
        unary_minus_step _ _ _ _ s s _ 1 ih]
    have hb : (evalStep (evalFuel (2 * n + 2)) (.evalCounted (negs (Nat.succ n)) ctx env)).runState s =
        (.ok (.atom (negVal (Nat.succ n)), 1), s) := by
      show (withNestedMissingOutput ((evalFuel (2 * n + 2)) (.evalUnaryCounted .minus (negs n) ctx env))).runState s = _
      rw [KatLang.FiniteLoop.nested_run, hu]
      rfl
    show (evalFuel (2 * n + 2 + 1) _).runState s = _
    rw [evalFuel_succ, normalize_of_complete _ s (by rw [hb]; nofun), hb]

/-- `negs n` is incomplete at every fuel `m ≤ n`. -/
theorem negs_lower (ctx : EvalCtx) (env : ValEnv) : ∀ (n m : Nat) (s : EvalState), m ≤ n →
    Inc (evalFuel m (.evalCounted (negs n) ctx env)) s
  | _, 0, _, _ => rfl
  | 0, Nat.succ _, _, h => absurd h (by omega)
  | Nat.succ n, Nat.succ m, s, h => by
    refine inc_succ ?_
    show Inc (withNestedMissingOutput ((evalFuel m) (.evalUnaryCounted .minus (negs n) ctx env))) s
    refine Inc.withNested ?_
    cases m with
    | zero => rfl
    | succ m =>
      refine inc_succ ?_
      show Inc (EvalBody.evalUnaryCounted (evalFuel m) .minus (negs n) ctx env) s
      unfold EvalBody.evalUnaryCounted
      exact Inc.bind_left (Inc.bind_left (negs_lower ctx env n m s (by omega)))

/-- Production completes `negs n` from every state, with its value and the state unchanged. -/
theorem negs_production (ctx : EvalCtx) (env : ValEnv) (n : Nat) (s : EvalState) :
    (evalUnbounded (.evalCounted (negs n) ctx env)).runState s = (.ok (.atom (negVal n), 1), s) :=
  ((production_completes_iff _ s _).2 ⟨2 * n + 1, negs_upper ctx env n s,
    (evalFuel_completes_iff _ _ s).2 (by rw [negs_upper]; nofun)⟩).1

/-- **No fuel bound shared by all calls**: no fuel answers every `negs n` as production does. -/
theorem no_uniform_bound_over_calls (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    ¬ ∃ m, ∀ n, (evalFuel m (.evalCounted (negs n) ctx env)).runState s =
      (evalUnbounded (.evalCounted (negs n) ctx env)).runState s := by
  rintro ⟨m, hm⟩
  have h := negs_lower ctx env m m s (Nat.le_refl m)
  unfold Inc at h
  rw [hm m, negs_production] at h
  cases h

/-- One sequential computation whose request depth is read from the entry state. -/
def depthB (ctx : EvalCtx) (env : ValEnv) (rec : EvalRec) : EvalM CountedResult :=
  get >>= fun st => rec (.evalCounted (negs st.nextBindingContext) ctx env)

/-- `depthB` is reached at finite fuel from every entry state where it completes over
    production (`Sequential.fuelReached`, its dialogue built by `dialogue`). -/
theorem depthB_fuelReached (ctx : EvalCtx) (env : ValEnv) : FuelReached (depthB ctx env) :=
  Sequential.fuelReached (B := fun rec => depthB ctx env rec) (by unfold depthB; dialogue)

/-- **No fuel bound shared by all entry states, for ONE sequential computation**: the threshold of
    `FuelReached` (`∀ s, … → ∃ m`) cannot be chosen before the state (`∃ m, ∀ s`). -/
theorem no_uniform_bound_over_states (ctx : EvalCtx) (env : ValEnv) :
    ¬ ∃ m, ∀ s, ProductionCompletes (depthB ctx env evalUnbounded) s →
      (depthB ctx env (evalFuel m)).runState s = (depthB ctx env evalUnbounded).runState s := by
  rintro ⟨m, hm⟩
  let s : EvalState := { ({} : EvalState) with nextBindingContext := m }
  have hprod : (depthB ctx env evalUnbounded).runState s = (.ok (.atom (negVal m), 1), s) := by
    unfold depthB; rw [EvalM.bind_runState]; exact negs_production ctx env m s
  have hc : ProductionCompletes (depthB ctx env evalUnbounded) s := by
    unfold ProductionCompletes; rw [hprod]; nofun
  have h := negs_lower ctx env m m s (Nat.le_refl m)
  unfold Inc at h
  have hrun : (depthB ctx env (evalFuel m)).runState s =
      (evalFuel m (.evalCounted (negs m) ctx env)).runState s := by
    unfold depthB; rw [EvalM.bind_runState]; rfl
  rw [← hrun, hm s hc, hprod] at h
  cases h

/-- Positive control: every evaluator body is finite through its dialogue. -/
example (c : EvalCall) : Finite (fun rec => evalStep rec c) := (evalStep_sequential c).finite

/-- Positive control: a single recursive call, `WhileRoundProduction.finite_call`, at its type. -/
example : type_of% @finite_call := fun c => (seq_ask c).finite

/-! ## 2. The completion premise is needed -/

/-- A seven-cell state from the whole-read witness of `RecursiveMapWholeRead` (E-24 (vii)): its
    materialization cell 6 is demanded and never completes. -/
abbrev s₁ : EvalState := matAlloc rootOutputState (.listValue [.deferred 3]) []

theorem s₁_size : s₁.needs.size = 7 := by
  rw [matAlloc_size, rootOutputState_size]

theorem demand6_never_completes : ∀ f, Inc (evalFuel f (.demandNeedRecursive 6)) s₁ :=
  fun f => gen_incomplete f 0 [progW, preludeAlg] 1 0 [] _ gen_root

/-- Production keeps the entry state of the request that never completes. -/
theorem demand6_production :
    (evalUnbounded (.demandNeedRecursive 6)).runState s₁ = (.error .fuelExhausted, s₁) := by
  apply production_incomplete_state
  intro hc
  obtain ⟨k, _, hck⟩ := (production_completes_iff _ s₁ _).1 ⟨rfl, hc⟩
  exact hck (evalFuel_incomplete_normal k _ s₁ (demand6_never_completes k))

/-- **`FuelReached` without its completion premise is false**, already for one recursive request:
    production keeps the noncanonical entry state, and every fuel iterate returns the canonical
    empty one. -/
theorem premise_free_fuelReached_false :
    ¬ ∀ s, ∃ m, ((fun rec : EvalRec => rec (.demandNeedRecursive 6)) (evalFuel m)).runState s =
      ((fun rec : EvalRec => rec (.demandNeedRecursive 6)) evalUnbounded).runState s := by
  intro h
  obtain ⟨m, hm⟩ := h s₁
  have hf : (evalFuel m (.demandNeedRecursive 6)).runState s₁ = (.error .fuelExhausted, {}) :=
    evalFuel_incomplete_normal m _ s₁ (demand6_never_completes m)
  have h' : (({} : EvalState)).needs.size = s₁.needs.size := by
    have := hf.symm.trans (hm.trans demand6_production)
    exact congrArg (fun x => x.2.needs.size) this
  rw [s₁_size] at h'
  exact absurd h' (by decide)

/-! ## 3. The raw fixed point is false -/

/-- An empty call stack: the `param` arm reads the value environment directly. -/
def ctx0 : EvalCtx := { callStack := [] }

/-- `L` holds a list whose one position is the deferred cell 3 of `rootOutputState`. -/
def env0 : ValEnv := [("L", .listValue [.deferred 3])]

/-- The whole read of `L`. -/
def runL : EvalCall := .evalRunValue (.param "L") ctx0 env0

theorem param_answer_free (rec : EvalRec) :
    (evalStep rec (.evalCounted (.param "L") ctx0 env0)).runState rootOutputState =
      (.ok (.listValue [.deferred 3], Result.valueCount (.listValue [.deferred 3])), rootOutputState) := rfl

/-- The body of `runL` over production allocates the materialization (seven cells) and then stops
    incomplete at the request that never completes, keeping the seven-cell state. -/
theorem body_runL : (evalStep evalUnbounded runL).runState rootOutputState = (.error .fuelExhausted, s₁) := by
  have hp : (evalUnbounded (.evalCounted (.param "L") ctx0 env0)).runState rootOutputState =
      (.ok (.listValue [.deferred 3], Result.valueCount (.listValue [.deferred 3])), rootOutputState) :=
    production_of_answer_free _ _ _ param_answer_free nofun
  have hv : (EvalRec.eval evalUnbounded (.param "L") ctx0 env0).runState rootOutputState =
      (.ok (.listValue [.deferred 3]), rootOutputState) := by
    show ((evalUnbounded (.evalCounted (.param "L") ctx0 env0)) >>= fun out => pure out.fst).runState _ = _
    rw [EvalM.bind_runState, hp]; rfl
  show (EvalBody.evalRunValue evalUnbounded (.param "L") ctx0 env0).runState rootOutputState = _
  unfold EvalBody.evalRunValue
  dsimp only
  rw [EvalM.bind_runState, hv]
  show (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (.listValue [.deferred 3]) []).runState
    rootOutputState = _
  rw [materializeVia_lazy_run _ _ [] rootOutputState rfl, rootOutputState_size]
  show (Prod.fst <$> evalUnbounded (.demandNeedRecursive 6)).runState s₁ = _
  rw [KatLang.CallPlan.map_run, demand6_production]
  rfl

/-- **The raw fixed-point equation is false**: production and its body over production differ as
    `EvalM` values. Both are incomplete from `rootOutputState`, production with that entry state
    (four cells) and the body with the seven cells it allocated. `production_fixpoint` is the
    equation after normalization. -/
theorem raw_fixpoint_false : evalUnbounded runL ≠ evalStep evalUnbounded runL := by
  intro h
  have hnc : ¬ ProductionCompletes (evalUnbounded runL) rootOutputState := by
    intro hc
    have := (production_completes_iff_step runL rootOutputState).1 hc
    unfold ProductionCompletes at this
    rw [body_runL] at this
    exact this rfl
  have hprod := production_incomplete_state _ _ hnc
  have h2 : (evalUnbounded runL).runState rootOutputState =
      (evalStep evalUnbounded runL).runState rootOutputState := by
    rw [h]
  rw [hprod, body_runL] at h2
  have h3 : rootOutputState.needs.size = s₁.needs.size := congrArg (fun x => x.2.needs.size) h2
  rw [s₁_size, rootOutputState_size] at h3
  exact absurd h3 (by decide)

/-! ## 4. Monotonicity is not enough -/

section AskAll
open Classical

/-- A MONOTONE computation that tests infinitely many requests at once (every depth of `negs`):
    it succeeds exactly when all of them complete. Production passes this test and every finite
    fuel iterate fails it (`askAll_not_fuelReached`), ruling out a dialogue. -/
noncomputable def askAll (ctx : EvalCtx) (env : ValEnv) (rec : EvalRec) : EvalM Int :=
  ⟨fun s => if ∀ n, ((rec (.evalCounted (negs n) ctx env)).runState s).1 ≠ .error .fuelExhausted
    then (.ok 0, s) else (.error .fuelExhausted, {})⟩

theorem askAll_monotone (ctx : EvalCtx) (env : ValEnv) : monotone (askAll ctx env) := by
  intro r₁ r₂ h s
  by_cases hall : ∀ n, ((r₁ (.evalCounted (negs n) ctx env)).runState s).1 ≠ .error .fuelExhausted
  · right
    have heq : ∀ n, (r₁ (.evalCounted (negs n) ctx env)).runState s =
        (r₂ (.evalCounted (negs n) ctx env)).runState s := by
      intro n
      rcases h (.evalCounted (negs n) ctx env) s with hi | he
      · exfalso; unfold EvalM.IsIncompleteAt at hi; exact hall n (by rw [hi])
      · exact he
    have hall2 : ∀ n, ((r₂ (.evalCounted (negs n) ctx env)).runState s).1 ≠ .error .fuelExhausted :=
      fun n => by rw [← heq n]; exact hall n
    show (if _ then _ else _) = (if _ then _ else _)
    rw [ite_eq_left hall, ite_eq_left hall2]
  · left
    show (if _ then _ else _) = _
    rw [ite_eq_right hall]

/-- **Monotone is not enough for finite use**: `askAll` is monotone and completes over
    production, yet it is incomplete over every fuel iterate. -/
theorem askAll_not_fuelReached (ctx : EvalCtx) (env : ValEnv) : ¬ FuelReached (askAll ctx env) := by
  intro hF
  let s : EvalState := {}
  have hprod : (askAll ctx env evalUnbounded).runState s = (.ok 0, s) := by
    show (if _ then _ else _) = _
    rw [ite_eq_left (fun n => by rw [negs_production]; nofun)]
  obtain ⟨m, hm⟩ := hF s (by unfold ProductionCompletes; rw [hprod]; nofun)
  have hfuel : (askAll ctx env (evalFuel m)).runState s = (.error .fuelExhausted, {}) := by
    show (if _ then _ else _) = _
    rw [ite_eq_right (fun hall => hall m (negs_lower ctx env m m s (Nat.le_refl m)))]
  rw [hfuel, hprod] at hm
  cases hm

end AskAll

/-- So `askAll` has no `Sequential` witness: one would give it finite use. -/
theorem askAll_not_sequential (ctx : EvalCtx) (env : ValEnv) : Sequential (askAll ctx env) → False :=
  fun h => askAll_not_fuelReached ctx env h.fuelReached

/-! ## 5. `Finite` does not give `Sequential` -/

/-- A state no fuel iterate and no production run returns with an incomplete outcome from `{}`. -/
abbrev marked : EvalState := { nextBindingContext := 2 }

/-- The one request `inspectBad` inspects. -/
abbrev fixed : EvalCall := .demandNeedRecursive 0

/-- The answer `inspectBad` tests for: the incomplete outcome with the `marked` state. -/
abbrev Hit (r : EvalRec) : Prop := (r fixed).runState {} = (.error .fuelExhausted, marked)

theorem marked_ne_empty : marked ≠ ({} : EvalState) := by
  intro h
  have e := congrArg EvalState.nextBindingContext h
  cases e

/-- Succeeds exactly when `fixed` returns the marked incomplete pair from `{}`; classical. -/
noncomputable def inspectBad (r : EvalRec) : EvalM Bool := by
  classical
  exact if Hit r then pure true else EvalM.incomplete

theorem hit_excludes_bottom {r : EvalRec} (h : Hit r) : ¬ (r fixed).IsIncompleteAt {} := by
  intro inc
  exact marked_ne_empty (congrArg Prod.snd (h.symm.trans inc))

/-- `inspectBad` is `Finite`: a hit survives a larger oracle in `EvalM.Approx`, and production never
    hits (its incomplete outcome keeps the entry state `{}`), so `FuelReached` holds vacuously. -/
theorem inspectBad_finite : Finite inspectBad := by
  classical
  constructor
  · intro a b hab s
    by_cases ha : Hit a
    · have hEq := (hab fixed {}).resolve_left (hit_excludes_bottom ha)
      have hb : Hit b := hEq.symm.trans ha
      exact Or.inr (by simp only [inspectBad, ite_eq_left ha, ite_eq_left hb])
    · left
      simp only [inspectBad, ite_eq_right ha]
      rfl
  · intro s hc
    have hp : ¬ Hit evalUnbounded := by
      intro h
      have eq := production_incomplete_state fixed {} (fun h' => h' (congrArg Prod.fst h))
      exact hit_excludes_bottom h eq
    unfold ProductionCompletes at hc
    simp only [inspectBad, ite_eq_right hp] at hc
    exact False.elim (hc rfl)

/-- An oracle whose every answer is the marked incomplete pair. -/
def badRec : EvalRec := fun _ => ⟨fun _ => (.error .fuelExhausted, marked)⟩

/-- **`inspectBad` has no `Sequential` witness.** Over `badRec` it succeeds. A dialogue that starts
    with a request stops at `badRec`'s incomplete answer, and a `done` dialogue cannot tell
    `badRec` from the zero-fuel oracle, over which `inspectBad` is incomplete. -/
theorem inspectBad_not_sequential (h : Sequential inspectBad) : False := by
  classical
  obtain ⟨d, hd⟩ := h ({} : EvalState)
  have hbad : Hit badRec := rfl
  have hzero : ¬ Hit (evalFuel 0) := fun hz => hit_excludes_bottom hz rfl
  have high := hd badRec
  have low := hd (evalFuel 0)
  rw [inspectBad, ite_eq_left hbad] at high
  rw [inspectBad, ite_eq_right hzero] at low
  cases d with
  | done v =>
    have e : (Except.ok true : Except Error Bool) = .error .fuelExhausted :=
      congrArg Prod.fst (high.symm.trans low)
    cases e
  | ask c s k =>
    have e : (Except.error Error.fuelExhausted : Except Error Bool) = .ok true := congrArg Prod.fst high
    cases e

/-! ## Axioms -/

/-- info: 'KatLang.FiniteUseBoundaries.no_uniform_bound_over_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_uniform_bound_over_calls

/-- info: 'KatLang.FiniteUseBoundaries.depthB_fuelReached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depthB_fuelReached

/-- info: 'KatLang.FiniteUseBoundaries.no_uniform_bound_over_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_uniform_bound_over_states

/-- info: 'KatLang.FiniteUseBoundaries.premise_free_fuelReached_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms premise_free_fuelReached_false

/-- info: 'KatLang.FiniteUseBoundaries.raw_fixpoint_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_fixpoint_false

/-- info: 'KatLang.FiniteUseBoundaries.askAll_not_fuelReached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms askAll_not_fuelReached

/-- info: 'KatLang.FiniteUseBoundaries.askAll_not_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms askAll_not_sequential

/-- info: 'KatLang.FiniteUseBoundaries.inspectBad_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inspectBad_finite

/-- info: 'KatLang.FiniteUseBoundaries.inspectBad_not_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inspectBad_not_sequential

end KatLang.FiniteUseBoundaries
