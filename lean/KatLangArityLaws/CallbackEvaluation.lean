import KatLangArityLaws.RepeatedSpreadProduction
import KatLangArityLaws.PlanConservativity
import KatLangArityLaws.DotFunnel

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorInstallation
open KatLang.RepeatedSpread (settled settled_run settled_settled production_is_settled)

/-!
# A callback call is the ordinary call: resolved and written invocations (Q-66 item 3, December 2026)

HO-02 and HO-03 say that a callback operation calls its callee as an ordinary call does. The binder half was
proved earlier: both routes bind corresponding Ready supplies alike (`SupplyCorrespondence.lean`, ledger E-8). This
module proves it for whole invocations of the production evaluator. `CallbackEvaluationConsumers.lean` carries it
to a demanded `map` position, `filter` verdict and `reduce` step. Ledger row E-42.

* § 1 reads a composed computation as production reads a body. A production operation that does not complete keeps
  the state it started from, while a composition may keep the state of a completed prefix. `settled`
  applies the first convention to any computation, `Same` is equality under it, and for production operations
  `Same` is equality (`Same.eq`). This is the only observation weaker than equality used here: it concerns the
  state of an INCOMPLETE run, which no completed result depends on.
* § 2, THEOREM 1. `callback_is_ordinary_invocation`: for every callee (user algorithm, clause family, flat binder,
  builtin, callable alias), every NONEMPTY list of counted arguments, every context, environment, callee name and
  property origin, the callback `evalResolvedCallbackCallCounted` equals `ordinaryInvocation`. That is one computation:
  resolve an alias, allocate one Ready cell per argument in order, dispatch those cells with no written source
  (`evalSuppliedCallCounted`). Outcomes are equal as a whole: the value with its emitted count, or the error with
  its frames and payloads. So are the final states of completed runs. `callback_is_supplied_call` is the form
  without the alias phase. `callback_fuel_iff` speaks of completion at SOME fuel on each side and compares no depth.
* § 3, THEOREM 2. `written_call_is_callback`: the written call `evalResolvedCallCounted` equals the callback whenever
  forming its supply allocates those arguments Ready (`FormsReady`, an equation about supply formation alone).
  `ConstantSpreads.formsReady` discharges that premise for spreads of literal lists of constants, so
  `F([c₁, …]*, [d₁, …]*, …)` with at least one constant has no premise left. `written_call_after_preparation` and `spread_call_after_operand`
  compare from the state in which preparation ended, for a spread whose operand is evaluated first.

Not claimed:

* An EMPTY argument list. An ordinary call with no argument may publish the property its origin names
  (`evalZeroArgPropertyAccessCounted`), and a callback has no origin to publish under.
* A plain written argument. `F(E)` supplies a SUSPENDED cell: `E` runs only if `F` demands it, and the cell can
  carry a callable identity or be captured as a call. A callback supplies a computed VALUE
  (`CallbackEvaluationGuards.plain_argument_is_not_ready`, with the guards beside it).
* An alias resolved AFTER the arguments are allocated, as a dispatch over existing cells does. Resolving may
  allocate, so the heaps can differ.
* Binding results: what environment a head produces for given arguments is `BindingResults.lean` (Q-66 item 1, ledger
  E-9), and is not used here.
* Anything about C#.
-/

namespace KatLang.CallbackEvaluation

/-! ## 1. Reading a composed computation as production reads a body -/

/-- The same computation up to the state an INCOMPLETE run keeps. -/
def Same {α : Type} (m m' : EvalM α) : Prop := settled m = settled m'

section Same
variable {α β : Type}

theorem Same.of_eq {m m' : EvalM α} (h : m = m') : Same m m' := congrArg settled h
theorem Same.refl (m : EvalM α) : Same m m := rfl
theorem Same.symm {m m' : EvalM α} (h : Same m m') : Same m' m := Eq.symm h
theorem Same.trans {m₁ m₂ m₃ : EvalM α} (h : Same m₁ m₂) (k : Same m₂ m₃) : Same m₁ m₃ := Eq.trans h k

theorem Same.cases {m m' : EvalM α} (h : Same m m') (s : EvalState) :
    ((m.runState s).1 ≠ .incomplete ∧ m.runState s = m'.runState s) ∨
    ((m.runState s).1 = .incomplete ∧ (m'.runState s).1 = .incomplete) := by
  have h := congrArg (fun k => k.runState s) h
  simp only [settled_run] at h
  rcases hm : m.runState s with ⟨_ | _ | _, t⟩ <;> rcases hm' : m'.runState s with ⟨_ | _ | _, t'⟩ <;>
    rw [hm, hm'] at h <;> simp_all

theorem Same.of_cases {m m' : EvalM α}
    (h : ∀ s, m.runState s = m'.runState s ∨
      ((m.runState s).1 = .incomplete ∧ (m'.runState s).1 = .incomplete)) : Same m m' := by
  apply EvalM.ext; intro s
  rw [settled_run, settled_run]
  rcases h s with h | ⟨h, h'⟩
  · rw [h]
  · rcases hm : m.runState s with ⟨o, t⟩
    rcases hm' : m'.runState s with ⟨o', t'⟩
    rw [hm] at h; rw [hm'] at h'
    simp only at h h'
    subst h; subst h'; rfl

theorem Same.settled (m : EvalM α) : Same (RepeatedSpread.settled m) m := settled_settled m

theorem Same.bind {m m' : EvalM α} {f f' : α → EvalM β} (h : Same m m')
    (hf : ∀ s a t, m.runState s = (.ok a, t) → Same (f a) (f' a)) : Same (m >>= f) (m' >>= f') := by
  apply Same.of_cases; intro s
  rw [EvalM.bind_runState, EvalM.bind_runState]
  rcases h.cases s with ⟨hc, he⟩ | ⟨h1, h2⟩
  · rw [← he]
    rcases hm : m.runState s with ⟨e | a | _, t⟩
    · exact .inl rfl
    · rcases (hf s a t hm).cases t with ⟨_, h⟩ | h
      · exact .inl h
      · exact .inr h
    · exact .inl rfl
  · rcases hm : m.runState s with ⟨o, t⟩
    rcases hm' : m'.runState s with ⟨o', t'⟩
    rw [hm] at h1; rw [hm'] at h2
    simp only at h1 h2
    subst h1; subst h2
    exact .inr ⟨rfl, rfl⟩

theorem Same.bind_left {m m' : EvalM α} (h : Same m m') (f : α → EvalM β) : Same (m >>= f) (m' >>= f) :=
  h.bind fun _ _ _ _ => .refl _

theorem Same.attempt {m m' : EvalM α} (h : Same m m') : Same (evalAttempt m) (evalAttempt m') := by
  apply Same.of_cases; intro s
  simp only [evalAttempt]
  rcases h.cases s with ⟨_, he⟩ | ⟨h1, h2⟩
  · rw [he]; exact .inl rfl
  · rcases hm : m.runState s with ⟨o, t⟩
    rcases hm' : m'.runState s with ⟨o', t'⟩
    rw [hm] at h1; rw [hm'] at h2
    simp only at h1 h2
    subst h1; subst h2
    exact .inr ⟨rfl, rfl⟩

theorem Same.withCtx {m m' : EvalM α} (h : Same m m') (c : String) :
    Same (KatLang.withCtx c m) (KatLang.withCtx c m') := h.attempt.bind_left _

theorem Same.nested {m m' : EvalM α} (h : Same m m') :
    Same (withNestedMissingOutput m) (withNestedMissingOutput m') := h.attempt.bind_left _

/-- Completion in both directions. -/
theorem Same.completes_iff {m m' : EvalM α} (h : Same m m') (s : EvalState) :
    ProductionCompletes m s ↔ ProductionCompletes m' s := by
  unfold ProductionCompletes
  rcases h.cases s with ⟨_, he⟩ | ⟨h1, h2⟩
  · rw [he]
  · rw [h1, h2]

/-- The same completed runs: outcome and final state, in both directions. -/
theorem Same.run_iff {m m' : EvalM α} (h : Same m m') (s : EvalState) (r : EvalOutcome α × EvalState)
    (hr : r.1 ≠ .incomplete) : m.runState s = r ↔ m'.runState s = r := by
  rcases h.cases s with ⟨_, he⟩ | ⟨h1, h2⟩
  · rw [he]
  · exact ⟨fun h => absurd (h ▸ h1) hr, fun h => absurd (h ▸ h2) hr⟩

end Same

/-- A production operation is its body over production. -/
theorem same_body (c : EvalCall) : Same (evalUnbounded c) (evalStep evalUnbounded c) := by
  show settled _ = settled _
  rw [production_is_settled c, settled_settled]

/-- An incomplete run of `m` keeps its entry state, as every production operation's does. -/
def Keeps {α : Type} (m : EvalM α) : Prop := settled m = m

theorem production_keeps (c : EvalCall) : Keeps (evalUnbounded c) := by
  show settled _ = _
  rw [production_is_settled c, settled_settled]

/-- Computations that are the same up to an incomplete run's state are EQUAL when both keep the entry
    state there. -/
theorem Same.eq {α : Type} {m m' : EvalM α} (h : Same m m') (k : Keeps m) (k' : Keeps m') : m = m' :=
  k.symm.trans (Eq.trans h k')

/-- A production operation IS the settled reading of whatever its body is the same as. -/
theorem production_is {c : EvalCall} {m : EvalM c.Ret} (h : Same (evalStep evalUnbounded c) m) :
    evalUnbounded c = settled m := (production_is_settled c).trans h

/-! ## 2. The two invocations -/

/-- The Ready cell a counted value is supplied in. -/
def readyCell (v : CountedResult) : NeedCell := { suspension := .ready v }

/-- The state with one Ready cell per argument appended, in order. -/
def withReady (args : List CountedResult) (s : EvalState) : EvalState :=
  { s with needs := s.needs ++ (args.map readyCell).toArray }

theorem mapM_ready_loop : ∀ (args : List CountedResult) (acc : List Nat) (s : EvalState),
    (List.mapM.loop readyNeed args acc).runState s =
      (.ok (acc.reverse ++ List.range' s.needs.size args.length), withReady args s)
  | [], acc, s => by
    simp [List.mapM.loop, withReady]
  | v :: rest, acc, s => by
    simp only [List.mapM.loop, EvalM.bind_runState]
    rw [show (readyNeed v).runState s = (.ok s.needs.size, { s with needs := s.needs.push (readyCell v) }) from rfl]
    simp only
    rw [mapM_ready_loop rest]
    simp [List.range', withReady]

/-- **Allocation, exactly**: one fresh Ready cell per counted argument, in order, at consecutive
    addresses. Nothing else changes and nothing is evaluated. -/
theorem ready_allocation (args : List CountedResult) (s : EvalState) :
    (args.mapM readyNeed).runState s =
      (.ok (List.range' s.needs.size args.length), withReady args s) := by
  unfold List.mapM
  rw [mapM_ready_loop]; rfl

/-- THE ORDINARY INVOCATION over the callback's arguments, as one state-threaded computation: one
    Ready cell per argument, each with no written source, then the dispatch of a formed supply
    (`evalSuppliedCallCounted`) that every ordinary call ends in. -/
def readyInvocation (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv)
    (calleeName : String) (origin : CalleeOrigin := .none) : EvalM CountedResult := do
  let cells ← args.mapM readyNeed
  evalSuppliedCallCounted origin callee (retainedSourced cells) ctx env calleeName

/-- The ordinary invocation with the callee phase in front, in the ordinary call's order: an alias is
    resolved BEFORE the arguments are supplied (`evalResolvedCallCounted`). On a callee that is no
    alias it is `readyInvocation` (`ordinary_of_not_alias`). -/
def ordinaryInvocation (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv)
    (calleeName : String) (origin : CalleeOrigin := .none) : EvalM CountedResult := do
  let target ← NeedPlan.normalizeCallee callee ctx
  readyInvocation target args ctx env calleeName origin

/-- What the dispatch of a formed NONEMPTY supply runs for a callee that is no alias. -/
theorem supplied_user (p : Option ScopeCtx) (pp : List ParameterPattern) (op : List Expr) (pr : List PropDef)
    (o : List Expr) (d : Option PropertyIdentity) (cells : List NeedSupply.Sourced) (hne : cells ≠ [])
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    evalSuppliedCallCounted origin (.mk p pp op pr o d) cells ctx env name =
      evalNeedUserSupply (.mk p pp op pr o d) (cells.map Prod.fst) ctx env := by
  refine Same.eq (.trans (same_body (.evalSuppliedCallCounted origin (.mk p pp op pr o d) cells ctx env name)) ?_)
    (production_keeps _) (production_keeps (.evalNeedUserSupply _ _ _ _))
  cases cells with
  | nil => exact absurd rfl hne
  | cons c rest => exact .refl _

theorem supplied_family (p : Option ScopeCtx) (op : List Expr) (branches : List CondBranch)
    (d : Option PropertyIdentity) (cells : List NeedSupply.Sourced) (hne : cells ≠ [])
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    evalSuppliedCallCounted origin (.conditional p op branches d) cells ctx env name =
      match flatBinderUserEquivalent? (.conditional p op branches d) with
      | some simple => evalNeedUserSupply simple (cells.map Prod.fst) ctx env
      | none => evalNeedFamilySupply (.conditional p op branches d) (cells.map Prod.fst) ctx env name := by
  have h : Same (evalSuppliedCallCounted origin (.conditional p op branches d) cells ctx env name)
      (match flatBinderUserEquivalent? (.conditional p op branches d) with
      | some simple => evalNeedUserSupply simple (cells.map Prod.fst) ctx env
      | none => evalNeedFamilySupply (.conditional p op branches d) (cells.map Prod.fst) ctx env name) := by
    refine .trans (same_body (.evalSuppliedCallCounted origin (.conditional p op branches d) cells ctx env name)) ?_
    cases cells with
    | nil => exact absurd rfl hne
    | cons c rest => exact .refl _
  refine h.eq (production_keeps _) ?_
  split
  · exact production_keeps (.evalNeedUserSupply _ _ _ _)
  · exact production_keeps (.evalNeedFamilySupply _ _ _ _ _)

theorem user_callback_production (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    Same (evalUserCallbackCallCounted callee args ctx env)
      (args.mapM readyNeed >>= fun cells => evalNeedUserSupply callee cells ctx env) :=
  same_body (.evalUserCallbackCallCounted callee args ctx env)

theorem family_callback_production (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx)
    (env : ValEnv) (name : String) :
    Same (evalConditionalCallbackCallCounted callee args ctx env name)
      (args.mapM readyNeed >>= fun cells => evalNeedFamilySupply callee cells ctx env name) :=
  same_body (.evalConditionalCallbackCallCounted callee args ctx env name)

theorem retained_fst (cells : List Nat) : (retainedSourced cells).map Prod.fst = cells := by
  simp [retainedSourced, Function.comp_def]

theorem retained_ne_nil {cells : List Nat} (h : cells ≠ []) : retainedSourced cells ≠ [] := by
  cases cells with
  | nil => exact absurd rfl h
  | cons _ _ => exact List.cons_ne_nil _ _

/-- The callback's body IS allocation and the supplied dispatch, for a callee that is no alias. -/
theorem callback_same (callee : Algorithm) (hcallee : PlanConservativity.isAliasAlg callee = false)
    (args : List CountedResult) (hargs : args ≠ []) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (origin : CalleeOrigin) :
    Same (evalResolvedCallbackCallCounted callee args ctx env name)
      (readyInvocation callee args ctx env name origin) := by
  have hlen : args.length ≠ 0 := fun h => hargs (List.length_eq_zero_iff.mp h)
  have hcells : ∀ {s : EvalState} {cells : List Nat} {t : EvalState},
      (args.mapM readyNeed).runState s = (.ok cells, t) → cells ≠ [] := by
    intro s cells t h
    rw [ready_allocation] at h; cases h
    exact fun h => hlen (by simpa using congrArg List.length h)
  refine .trans (same_body (.evalResolvedCallbackCallCounted callee args ctx env name)) ?_
  cases callee with
  | alias => cases hcallee
  | builtin b =>
    refine Same.bind (.refl _) fun s cells t _ => ?_
    rw [DotFunnel.supplied_builtin_production]
    refine .of_eq ?_
    show applyBuiltinCounted b _ ctx env = _
    congr 1
    simp [retainedSourced, DotFunnel.sourcedArgument, Function.comp_def]
  | mk p pp op pr o d =>
    refine .trans (user_callback_production _ args ctx env) (Same.bind (.refl _) fun s cells t h => ?_)
    rw [supplied_user _ _ _ _ _ _ _ (retained_ne_nil (hcells h)), retained_fst]
    exact .refl _
  | conditional p op branches d =>
    show Same (match flatBinderUserEquivalent? (.conditional p op branches d) with
      | some simple => evalUserCallbackCallCounted simple args ctx env
      | none => evalConditionalCallbackCallCounted (.conditional p op branches d) args ctx env name) _
    unfold readyInvocation
    split
    · rename_i simple hflat
      refine .trans (user_callback_production _ args ctx env) (Same.bind (.refl _) fun s cells t h => ?_)
      rw [supplied_family _ _ _ _ _ (retained_ne_nil (hcells h)), retained_fst, hflat]
      exact .refl _
    · rename_i hflat
      refine .trans (family_callback_production _ args ctx env name) (Same.bind (.refl _) fun s cells t h => ?_)
      rw [supplied_family _ _ _ _ _ (retained_ne_nil (hcells h)), retained_fst, hflat]
      exact .refl _

theorem ordinary_of_not_alias (callee : Algorithm) (hcallee : PlanConservativity.isAliasAlg callee = false)
    (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    ordinaryInvocation callee args ctx env name origin = readyInvocation callee args ctx env name origin := by
  unfold ordinaryInvocation
  rw [PlanConservativity.normalize_not_alias callee ctx hcallee, EvalM.pure_bind]

/-- **A CALLBACK IS THE ORDINARY INVOCATION** (HO-03), for every callee, every nonempty argument list,
    every context, environment, callee name and property origin. The equation is between whole
    computations: from every entry state the callback production run and the ordinary invocation have
    the same outcome, and the same final state when they complete. `settled` says only that an incomplete
    production run keeps its entry state. -/
theorem callback_is_ordinary_invocation (callee : Algorithm) (args : List CountedResult) (hargs : args ≠ [])
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    evalResolvedCallbackCallCounted callee args ctx env name =
      settled (ordinaryInvocation callee args ctx env name origin) := by
  have h : Same (evalResolvedCallbackCallCounted callee args ctx env name)
      (ordinaryInvocation callee args ctx env name origin) := by
    cases hg : PlanConservativity.isAliasAlg callee with
    | false => rw [ordinary_of_not_alias callee hg]; exact callback_same callee hg args hargs ctx env name origin
    | true =>
      refine .trans (same_body (.evalResolvedCallbackCallCounted callee args ctx env name)) ?_
      unfold ordinaryInvocation
      rw [PlanConservativity.normalize_alias callee ctx hg]
      have hbody : evalStep evalUnbounded (.evalResolvedCallbackCallCounted callee args ctx env name) =
          (resolveAliasTarget callee ctx >>= fun target =>
            evalResolvedCallbackCallCounted target args ctx env name) := by
        cases callee <;> first | rfl | cases hg
      rw [hbody]
      refine Same.bind (.refl _) fun s target t ht => ?_
      exact callback_same target (PlanConservativity.resolveAliasTarget_not_alias callee ctx s t target ht)
        args hargs ctx env name origin
  exact (production_keeps (.evalResolvedCallbackCallCounted callee args ctx env name)).symm.trans h

/-- The form without the alias phase: for a callee that is no alias, the arguments are allocated once, in order,
    and the dispatch of the formed supply runs. -/
theorem callback_is_supplied_call (callee : Algorithm) (hcallee : PlanConservativity.isAliasAlg callee = false)
    (args : List CountedResult) (hargs : args ≠ []) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (origin : CalleeOrigin) :
    evalResolvedCallbackCallCounted callee args ctx env name =
      settled (readyInvocation callee args ctx env name origin) := by
  rw [callback_is_ordinary_invocation callee args hargs ctx env name origin,
    ordinary_of_not_alias callee hcallee]

theorem callback_is_same (callee : Algorithm) (args : List CountedResult) (hargs : args ≠ [])
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    Same (evalResolvedCallbackCallCounted callee args ctx env name)
      (ordinaryInvocation callee args ctx env name origin) := by
  rw [callback_is_ordinary_invocation callee args hargs ctx env name origin]; exact .settled _

/-- Completion, in both directions. -/
theorem callback_completes_iff (callee : Algorithm) (args : List CountedResult) (hargs : args ≠ [])
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) (s : EvalState) :
    ProductionCompletes (evalResolvedCallbackCallCounted callee args ctx env name) s ↔
      ProductionCompletes (ordinaryInvocation callee args ctx env name origin) s :=
  (callback_is_same callee args hargs ctx env name origin).completes_iff s

/-- The same completed runs, in both directions: the counted value or the whole error, frames and payloads
    included, and the final state. -/
theorem callback_run_iff (callee : Algorithm) (args : List CountedResult) (hargs : args ≠ [])
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) (s : EvalState)
    (r : EvalOutcome CountedResult × EvalState) (hr : r.1 ≠ .incomplete) :
    (evalResolvedCallbackCallCounted callee args ctx env name).runState s = r ↔
      (ordinaryInvocation callee args ctx env name origin).runState s = r :=
  (callback_is_same callee args hargs ctx env name origin).run_iff s r hr

/-! ### Fuel -/

/-- The ordinary invocation over any evaluator answer. Production is `ordinaryInvocation`. -/
def ordinaryInvocationAt (rec : EvalRec) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx)
    (env : ValEnv) (calleeName : String) (origin : CalleeOrigin) : EvalM CountedResult := do
  let target ← rec.needPlanNormalizeCallee callee ctx
  let cells ← args.mapM readyNeed
  rec.evalSuppliedCallCounted origin target (retainedSourced cells) ctx env calleeName

theorem ordinaryInvocationAt_production (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx)
    (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    ordinaryInvocationAt evalUnbounded callee args ctx env name origin =
      ordinaryInvocation callee args ctx env name origin := rfl

theorem ordinaryInvocationAt_finite (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx)
    (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    WhileRoundProduction.Finite fun rec => ordinaryInvocationAt rec callee args ctx env name origin :=
  WhileRoundProduction.finite_bind (WhileRoundProduction.finite_call (.needPlanNormalizeCallee callee ctx))
    fun target => WhileRoundProduction.finite_bind (WhileRoundProduction.finite_const _) fun cells =>
      WhileRoundProduction.finite_call (.evalSuppliedCallCounted origin target (retainedSourced cells) ctx env name)

/-- **No fuel depth is compared.** A callback run completes with `r` at SOME fuel exactly when the ordinary
    invocation completes with `r` at some fuel, its own: the two routes nest differently and their
    thresholds may differ. -/
theorem callback_fuel_iff (callee : Algorithm) (args : List CountedResult) (hargs : args ≠ [])
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) (s : EvalState)
    (r : EvalOutcome CountedResult × EvalState) (hr : r.1 ≠ .incomplete) :
    (∃ n, (evalFuel n (.evalResolvedCallbackCallCounted callee args ctx env name)).runState s = r) ↔
      (∃ m, (ordinaryInvocationAt (evalFuel m) callee args ctx env name origin).runState s = r) := by
  have h1 := FiniteLoop.completedAt_call (.evalResolvedCallbackCallCounted callee args ctx env name) s r
  have h2 := DotFunnel.completedAt_finite_iff (ordinaryInvocationAt_finite callee args ctx env name origin) s r
  have h := callback_run_iff callee args hargs ctx env name origin s r hr
  exact ⟨fun hn => (h2.2 ⟨h.1 (h1.1 ⟨hr, hn⟩).1, hr⟩).2, fun hm => (h1.2 ⟨h.2 (h2.1 ⟨hr, hm⟩).1, hr⟩).2⟩

/-! ## 3. The ordinary WRITTEN call -/

/-- **The written call of a resolved callee, as production reads it**: the callee phase, the formation of
    its sourced supply, the dispatch of that supply. Every callee, bundle and origin. -/
theorem written_call_production (callee : Algorithm) (written : OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (name : String) (origin : CalleeOrigin) :
    evalResolvedCallCounted callee written ctx env name origin = settled (do
      let target ← NeedPlan.normalizeCallee callee ctx
      let cells ← NeedSupply.form evalSupplySpread ctx env written
      evalSuppliedCallCounted origin target cells ctx env name) := by
  have resolved : ∀ target, PlanConservativity.isAliasAlg target = false →
      Same (evalResolvedCallCounted target written ctx env name origin)
        (NeedSupply.form evalSupplySpread ctx env written >>= fun cells =>
          evalSuppliedCallCounted origin target cells ctx env name) := fun target hg =>
    .trans (same_body (.evalResolvedCallCounted target written ctx env name origin))
      (.of_eq (PlanConservativity.resolved_body_not_alias evalUnbounded target written ctx env name origin hg))
  refine (production_keeps (.evalResolvedCallCounted callee written ctx env name origin)).symm.trans ?_
  cases hg : PlanConservativity.isAliasAlg callee with
  | false => rw [PlanConservativity.normalize_not_alias callee ctx hg, EvalM.pure_bind]; exact resolved callee hg
  | true =>
    rw [PlanConservativity.normalize_alias callee ctx hg]
    refine Eq.trans (same_body (.evalResolvedCallCounted callee written ctx env name origin)) ?_
    have hbody : evalStep evalUnbounded (.evalResolvedCallCounted callee written ctx env name origin) =
        (resolveAliasTarget callee ctx >>= fun target =>
          evalResolvedCallCounted target written ctx env name origin) := by
      cases callee <;> first | rfl | cases hg
    rw [hbody]
    exact Same.bind (.refl _) fun s target t ht =>
      resolved target (PlanConservativity.resolveAliasTarget_not_alias callee ctx s t target ht)

/-- The sourced supply a callback forms: one Ready cell per argument, none with a written source. -/
def readySupply (args : List CountedResult) : EvalM (List NeedSupply.Sourced) := do
  pure (retainedSourced (← args.mapM readyNeed))

theorem readySupply_run (args : List CountedResult) (s : EvalState) : (readySupply args).runState s =
    (.ok (retainedSourced (List.range' s.needs.size args.length)), withReady args s) := by
  unfold readySupply
  rw [EvalM.bind_runState, ready_allocation]; rfl

/-- FORMING `written` SUPPLIES `args` READY: an equation about supply formation alone, for every entry state.
    Same cells, same addresses, same (absent) written sources and same state. It says nothing about a call. -/
def FormsReady (ctx : EvalCtx) (env : ValEnv) (written : OutputBundle) (args : List CountedResult) : Prop :=
  NeedSupply.form evalSupplySpread ctx env written = readySupply args

/-- **A WRITTEN CALL WHOSE SUPPLY FORMS READY IS THE CALLBACK**: the two production operations are EQUAL,
    for every callee, alias included (both resolve it before supplying anything). -/
theorem written_call_is_callback (callee : Algorithm) {written : OutputBundle} {args : List CountedResult}
    {ctx : EvalCtx} {env : ValEnv} (h : FormsReady ctx env written args) (hargs : args ≠ [])
    (name : String) (origin : CalleeOrigin) :
    evalResolvedCallCounted callee written ctx env name origin =
      evalResolvedCallbackCallCounted callee args ctx env name := by
  rw [written_call_production, callback_is_ordinary_invocation callee args hargs ctx env name origin, h]
  unfold ordinaryInvocation readyInvocation readySupply
  simp only [EvalM.bind_assoc, EvalM.pure_bind]

/-! ### Formation, discharged -/

theorem withReady_append (as bs : List CountedResult) (s : EvalState) :
    withReady bs (withReady as s) = withReady (as ++ bs) s := by
  simp [withReady, List.map_append, Array.append_assoc]

theorem readySupply_append (as bs : List CountedResult) :
    (readySupply as >>= fun head => readySupply bs >>= fun tail => pure (head ++ tail)) =
      readySupply (as ++ bs) := by
  apply EvalM.ext; intro s
  simp only [EvalM.bind_runState, readySupply_run]
  rw [withReady_append]
  simp only [withReady, Array.size_append, List.size_toArray, List.length_map, List.length_append,
    retainedSourced]
  rw [← List.range'_append_1]
  simp only [List.map_append]
  rfl

theorem FormsReady.nil (ctx : EvalCtx) (env : ValEnv) : FormsReady ctx env [] [] := by
  apply EvalM.ext; intro s; rw [readySupply_run]; simp [retainedSourced, withReady]; rfl

/-- Formation composes slot by slot. -/
theorem FormsReady.cons {ctx : EvalCtx} {env : ValEnv} {e : Expr} {rest : OutputBundle}
    {as bs : List CountedResult} (he : NeedSupply.slot evalSupplySpread ctx env e = readySupply as)
    (hr : FormsReady ctx env rest bs) : FormsReady ctx env (e :: rest) (as ++ bs) := by
  unfold FormsReady at hr ⊢
  rw [← readySupply_append]
  show (NeedSupply.slot evalSupplySpread ctx env e >>= fun head =>
    NeedSupply.form evalSupplySpread ctx env rest >>= fun tail => pure (head ++ tail)) = _
  rw [he, hr]

/-- The counted argument a supplied item becomes (`NeedSupply.slot`). -/
def counted (v : Result) : CountedResult := (v, Result.valueCount v)

theorem items_supply_loop : ∀ (values : List Result) (acc : List NeedSupply.Sourced) (s : EvalState),
    (List.mapM.loop (fun v => do pure (← readyNeed (v, Result.valueCount v), (none : Option Expr)))
      values acc : EvalM (List NeedSupply.Sourced)).runState s =
      (.ok (acc.reverse ++ retainedSourced (List.range' s.needs.size values.length)),
        withReady (values.map counted) s)
  | [], acc, s => by simp [List.mapM.loop, retainedSourced, withReady]
  | v :: rest, acc, s => by
    simp only [List.mapM.loop, EvalM.bind_runState]
    rw [show (readyNeed (v, Result.valueCount v)).runState s =
      (.ok s.needs.size, { s with needs := s.needs.push (readyCell (counted v)) }) from rfl]
    show (List.mapM.loop (fun v => do pure (← readyNeed (v, Result.valueCount v), (none : Option Expr)))
      rest ((s.needs.size, none) :: acc) : EvalM (List NeedSupply.Sourced)).runState _ = _
    rw [items_supply_loop rest]
    simp [List.range', retainedSourced, withReady]

theorem items_supply (values : List Result) :
    (values.mapM fun v => do pure (← readyNeed (v, Result.valueCount v), (none : Option Expr)) :
      EvalM (List NeedSupply.Sourced)) = readySupply (values.map counted) := by
  apply EvalM.ext; intro s
  unfold List.mapM
  rw [items_supply_loop, readySupply_run]
  simp

/-- The literal constants: each is its value in a list literal, with no computation to defer. -/
inductive Constant : Expr → Result → Prop
  | num (n : Int) : Constant (.num n) (.atom n)
  | string (text : String) : Constant (.stringLiteral text) (.str text)
  | bool (b : Bool) : Constant (.boolLiteral b) (Result.bool b)
  | empty : Constant .emptySequence (.sequenceValue [])

/-- The position is a value already: reading it demands no cell. -/
def Plain (v : Result) : Prop := ∀ cell, v ≠ .deferred cell

theorem Constant.plain {e : Expr} {v : Result} (h : Constant e v) : Plain v := by
  cases h <;> intro c hc <;> cases hc

/-- The slots of a list literal that are all constants, with their values. -/
inductive Constants : List Expr → List Result → Prop
  | nil : Constants [] []
  | cons {e : Expr} {v : Result} {es : List Expr} {vs : List Result} :
      Constant e v → Constants es vs → Constants (e :: es) (v :: vs)

theorem Constants.numbers : ∀ ns : List Int, Constants (ns.map Expr.num) (ns.map Result.atom)
  | [] => .nil
  | n :: ns => .cons (.num n) (Constants.numbers ns)

theorem pure_keeps {α : Type} (a : α) : Keeps (pure a : EvalM α) := rfl

theorem constant_counted {e : Expr} {v : Result} (h : Constant e v) (ctx : EvalCtx) (env : ValEnv) :
    ∃ n, evalCounted e ctx env = pure (v, n) := by
  cases h with
  | num n => exact ⟨1, (same_body (.evalCounted (.num n) ctx env)).eq (production_keeps _) (pure_keeps _)⟩
  | string t => exact ⟨1, (same_body (.evalCounted (.stringLiteral t) ctx env)).eq (production_keeps _) (pure_keeps _)⟩
  | bool b => exact ⟨1, (same_body (.evalCounted (.boolLiteral b) ctx env)).eq (production_keeps _) (pure_keeps _)⟩
  | empty => exact ⟨0, (same_body (.evalCounted .emptySequence ctx env)).eq (production_keeps _) (pure_keeps _)⟩

theorem constant_slot {e : Expr} {v : Result} (h : Constant e v) (ctx : EvalCtx) (env : ValEnv) :
    evalExplicitSequenceValueExprSlots e ctx env = pure [v] := by
  obtain ⟨n, hn⟩ := constant_counted h ctx env
  refine Same.eq (.trans (same_body (.evalExplicitSequenceValueExprSlots e ctx env)) (.of_eq ?_))
    (production_keeps _) (pure_keeps _)
  have : evalStep evalUnbounded (.evalExplicitSequenceValueExprSlots e ctx env) =
      (evalCounted e ctx env >>= fun out => pure [out.fst]) := by
    cases h <;> rfl
  rw [this, hn, EvalM.pure_bind]

theorem constants_collect (ctx : EvalCtx) (env : ValEnv) {es : List Expr} {vs : List Result}
    (h : Constants es vs) : ∀ acc, EvalBody.evalListLiteralCounted.collect evalUnbounded ctx env es acc =
      pure (acc.reverse ++ vs) := by
  induction h with
  | nil => intro acc; simp [EvalBody.evalListLiteralCounted.collect]
  | @cons e v es vs he _ ih =>
    intro acc
    have : EvalBody.evalListLiteralCounted.collect evalUnbounded ctx env (e :: es) acc =
        (evalExplicitSequenceValueExprSlots e ctx env >>= fun values =>
          EvalBody.evalListLiteralCounted.collect evalUnbounded ctx env es (values.reverse ++ acc)) := by
      cases he <;> rfl
    rw [this, constant_slot he, EvalM.pure_bind, ih]
    simp

/-- A literal list of constants evaluates to their list, from every state, and changes nothing. -/
theorem constant_list (ctx : EvalCtx) (env : ValEnv) {es : List Expr} {vs : List Result}
    (h : Constants es vs) : evalCounted (.listLiteral es) ctx env = pure (.listValue vs, 1) := by
  have h1 : evalListLiteralCounted es ctx env = pure (.listValue vs, 1) := by
    refine Same.eq (.trans (same_body (.evalListLiteralCounted es ctx env)) (.of_eq ?_))
      (production_keeps _) (pure_keeps _)
    show (EvalBody.evalListLiteralCounted.collect evalUnbounded ctx env es [] >>= fun items =>
      pure (Result.listValue items, 1)) = _
    rw [constants_collect ctx env h, EvalM.pure_bind]; rfl
  refine Same.eq (.trans (same_body (.evalCounted (.listLiteral es) ctx env)) (.of_eq ?_))
    (production_keeps _) (pure_keeps _)
  show withNestedMissingOutput (evalListLiteralCounted es ctx env) = _
  rw [h1]; rfl

theorem force_plain (demand : Nat → EvalM CountedResult) : ∀ vs : List Result, (∀ v ∈ vs, Plain v) →
    forceLevel demand (.listValue vs) = pure (.listValue vs) := by
  intro vs h
  have loop : ∀ (vs acc : List Result), (∀ v ∈ vs, Plain v) →
      List.mapM.loop (forcePosition demand) vs acc = (pure (acc.reverse ++ vs) : EvalM (List Result)) := by
    intro vs
    induction vs with
    | nil => intro acc _; simp [List.mapM.loop]
    | cons v vs ih =>
      intro acc h
      have hv : forcePosition demand v = pure v := by
        cases v <;> first | rfl | exact absurd rfl (h _ (List.mem_cons_self ..) _)
      simp only [List.mapM.loop, hv, EvalM.pure_bind]
      rw [ih _ fun w hw => h w (List.mem_cons_of_mem _ hw)]
      simp
  show Result.listValue <$> List.mapM (forcePosition demand) vs = _
  unfold List.mapM
  rw [loop vs [] h]; rfl

theorem Constants.plain {es : List Expr} {vs : List Result} (h : Constants es vs) : ∀ v ∈ vs, Plain v := by
  induction h with
  | nil => intro v hv; cases hv
  | cons he _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact he.plain
    · exact ih w hw

theorem Constants.normal {es : List Expr} {vs : List Result} (h : Constants es vs) :
    vs.map Result.normalize = vs := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    rw [List.map_cons, ih]
    cases he <;> simp [Result.normalize]

/-- The spread of a literal list of constants contributes its constants as values. -/
theorem constant_spread (ctx : EvalCtx) (env : ValEnv) {es : List Expr} {vs : List Result}
    (h : Constants es vs) :
    evalSupplySpread (.sequenceSpread (.listLiteral es)) ctx env = pure (.items vs) := by
  refine Same.eq (.trans (same_body (.evalSupplySpread (.sequenceSpread (.listLiteral es)) ctx env)) (.of_eq ?_))
    (production_keeps _) (pure_keeps _)
  have hoperand : evalSequenceSpreadOperandValue (.listLiteral es) ctx env = pure (.listValue vs) := by
    refine Same.eq (.trans (same_body (.evalSequenceSpreadOperandValue (.listLiteral es) ctx env)) (.of_eq ?_))
      (production_keeps _) (pure_keeps _)
    show (evalAttempt (evalCounted (.listLiteral es) ctx env >>= fun out => pure out.fst) >>= _) = _
    rw [constant_list ctx env h]; rfl
  show (evalSequenceSpreadOperandValue (.listLiteral es) ctx env >>= fun value =>
    peelSpreadLayers (forceLevel demandNeedRecursive) 0 value >>= fun p =>
      (openSupplySpread p.1 p.2 : EvalM SpreadOpening) >>= fun opening => match opening with
        | .items supplied => pure (.items (countedTopLevelValues (spreadSupplyResult supplied)))
        | .view a => NeedPlan.viewSupply evalSupplySpread productionPlanRoute.classify a) = _
  rw [hoperand, EvalM.pure_bind]
  show ((forceLevel demandNeedRecursive (.listValue vs) >>= fun w => pure (0, w)) >>= _) = _
  rw [force_plain _ vs h.plain, EvalM.pure_bind, EvalM.pure_bind]
  show pure (SpreadSupply.items (countedTopLevelValues (spreadSupplyResult vs))) = _
  rw [countedTopLevelValues_spreadSupplyResult, h.normal]

theorem constant_spread_slot (ctx : EvalCtx) (env : ValEnv) {es : List Expr} {vs : List Result}
    (h : Constants es vs) : NeedSupply.slot evalSupplySpread ctx env (.sequenceSpread (.listLiteral es)) =
      readySupply (vs.map counted) := by
  rw [RepeatedSpread.slot_of_no_slice _ _ _ _ rfl, constant_spread ctx env h, EvalM.pure_bind]
  exact items_supply vs

/-- THE DISCHARGED CLASS: a written bundle of any number of spreads, each of a literal list of any number of
    constants, with the arguments it supplies. -/
inductive ConstantSpreads : OutputBundle → List CountedResult → Prop
  | nil : ConstantSpreads [] []
  | cons {es : List Expr} {vs : List Result} {rest : OutputBundle} {args : List CountedResult} :
      Constants es vs → ConstantSpreads rest args →
      ConstantSpreads (.sequenceSpread (.listLiteral es) :: rest) (vs.map counted ++ args)

theorem ConstantSpreads.formsReady {written : OutputBundle} {args : List CountedResult}
    (h : ConstantSpreads written args) (ctx : EvalCtx) (env : ValEnv) : FormsReady ctx env written args := by
  induction h with
  | nil => exact .nil ctx env
  | cons he _ ih => exact .cons (constant_spread_slot ctx env he) ih

/-- **Written calls in the class ARE callbacks**: `F([c₁, …]*, [d₁, …]*, …)` with at least one constant
    is the callback of `F` on those constants, from every entry state. -/
theorem constant_spread_call_is_callback (callee : Algorithm) {written : OutputBundle}
    {args : List CountedResult} (h : ConstantSpreads written args) (hargs : args ≠ []) (ctx : EvalCtx)
    (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    evalResolvedCallCounted callee written ctx env name origin =
      evalResolvedCallbackCallCounted callee args ctx env name :=
  written_call_is_callback callee (h.formsReady ctx env) hargs name origin

/-- `F([n₁, …, nₖ]*)` for any numbers, `k ≥ 1`. -/
theorem number_spread_call_is_callback (callee : Algorithm) (n : Int) (ns : List Int) (ctx : EvalCtx)
    (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    evalResolvedCallCounted callee [.sequenceSpread (.listLiteral ((n :: ns).map .num))] ctx env name origin =
      evalResolvedCallbackCallCounted callee ((n :: ns).map fun n => (.atom n, 1)) ctx env name := by
  have h := ConstantSpreads.cons (Constants.numbers (n :: ns)) .nil
  have he : ((n :: ns).map Result.atom).map counted ++ [] = (n :: ns).map fun n => (.atom n, 1) := by
    simp [counted, Result.valueCount]
  rw [he] at h
  exact constant_spread_call_is_callback callee h (List.cons_ne_nil _ _) ctx env name origin

/-! ### A supply that needs preparation -/

/-- **From a common point after preparation.** If forming the written supply from `s` ends with exactly the cells
    and state that supplying `args` Ready from `u` ends with, then the written call from `s` and the callback
    from `u` have the same outcome, and the same final state when they complete. `u` is the point where the
    preparation is over and the allocation begins. The callee is no alias: an alias is resolved before the
    preparation on one side and after it on the other. -/
theorem written_call_after_preparation (callee : Algorithm)
    (hcallee : PlanConservativity.isAliasAlg callee = false) {written : OutputBundle}
    {args : List CountedResult} (hargs : args ≠ []) {ctx : EvalCtx} {env : ValEnv} {s u t : EvalState}
    {cells : List NeedSupply.Sourced}
    (hform : (NeedSupply.form evalSupplySpread ctx env written).runState s = (.ok cells, t))
    (hready : (readySupply args).runState u = (.ok cells, t)) (name : String) (origin : CalleeOrigin) :
    ((evalResolvedCallCounted callee written ctx env name origin).runState s).1 =
        ((evalResolvedCallbackCallCounted callee args ctx env name).runState u).1 ∧
      (ProductionCompletes (evalResolvedCallbackCallCounted callee args ctx env name) u →
        (evalResolvedCallCounted callee written ctx env name origin).runState s =
          (evalResolvedCallbackCallCounted callee args ctx env name).runState u) := by
  have hw : (evalResolvedCallCounted callee written ctx env name origin).runState s =
      match (evalSuppliedCallCounted origin callee cells ctx env name).runState t with
      | (.error e, x) => (.error e, x)
      | (.ok a, x) => (.ok a, x)
      | (.incomplete, _) => (.incomplete, s) := by
    rw [written_call_production, PlanConservativity.normalize_not_alias callee ctx hcallee, EvalM.pure_bind,
      settled_run, EvalM.bind_runState, hform]
    dsimp only
    rcases (evalSuppliedCallCounted origin callee cells ctx env name).runState t with ⟨_ | _ | _, x⟩ <;> rfl
  have hc : (evalResolvedCallbackCallCounted callee args ctx env name).runState u =
      match (evalSuppliedCallCounted origin callee cells ctx env name).runState t with
      | (.error e, x) => (.error e, x)
      | (.ok a, x) => (.ok a, x)
      | (.incomplete, _) => (.incomplete, u) := by
    have he : readyInvocation callee args ctx env name origin = (readySupply args >>= fun cells =>
        evalSuppliedCallCounted origin callee cells ctx env name) := by
      unfold readyInvocation readySupply; simp only [EvalM.bind_assoc, EvalM.pure_bind]
    rw [callback_is_supplied_call callee hcallee args hargs ctx env name origin, settled_run, he,
      EvalM.bind_runState, hready]
    dsimp only
    rcases (evalSuppliedCallCounted origin callee cells ctx env name).runState t with ⟨_ | _ | _, x⟩ <;> rfl
  unfold ProductionCompletes
  rw [hw, hc]
  rcases (evalSuppliedCallCounted origin callee cells ctx env name).runState t with ⟨_ | _ | _, x⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun h => absurd rfl h⟩

/-- **One spread slot, whatever its operand does**: if the operand has no known slice and its spread contributes
    values from `s`, ending in `u`, then `F(E*)` from `s` is the callback of `F` on those values from `u`. The
    premise is about the operand alone. A deferred list position, a filtered list and an effect in the operand
    are all covered. -/
theorem spread_call_after_operand (callee : Algorithm)
    (hcallee : PlanConservativity.isAliasAlg callee = false) {operand : Expr} {values : List Result}
    (hvalues : values ≠ []) {ctx : EvalCtx} {env : ValEnv} {s u : EvalState}
    (hslice : spreadCollectorSlice? operand ctx = pure none)
    (hspread : (evalSupplySpread (.sequenceSpread operand) ctx env).runState s = (.ok (.items values), u))
    (name : String) (origin : CalleeOrigin) :
    ((evalResolvedCallCounted callee [.sequenceSpread operand] ctx env name origin).runState s).1 =
        ((evalResolvedCallbackCallCounted callee (values.map counted) ctx env name).runState u).1 ∧
      (ProductionCompletes (evalResolvedCallbackCallCounted callee (values.map counted) ctx env name) u →
        (evalResolvedCallCounted callee [.sequenceSpread operand] ctx env name origin).runState s =
          (evalResolvedCallbackCallCounted callee (values.map counted) ctx env name).runState u) := by
  refine written_call_after_preparation callee hcallee (by simpa using hvalues) ?_
    (readySupply_run (values.map counted) u) name origin
  show (NeedSupply.slot evalSupplySpread ctx env (.sequenceSpread operand) >>= fun head =>
    pure [] >>= fun tail => pure (head ++ tail)).runState s = _
  rw [RepeatedSpread.slot_of_no_slice _ _ _ _ hslice, EvalM.bind_assoc, EvalM.bind_runState, hspread]
  show (RepeatedSpread.slotCells (.items values) >>= fun head => pure [] >>= fun tail => pure (head ++ tail)).runState u = _
  rw [show RepeatedSpread.slotCells (.items values) = readySupply (values.map counted) from items_supply values,
    EvalM.bind_runState, readySupply_run]
  simp only [EvalM.pure_bind, List.append_nil]
  rfl

end KatLang.CallbackEvaluation
