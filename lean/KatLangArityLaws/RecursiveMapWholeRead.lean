import KatLangArityLaws.EvaluatorCore
import KatLangArityLaws.NeedControl
import CoreTests.LazyCollections

open KatLang KatLang.EvaluatorCore
open KatLang.NeedControl.Allocation (allocate_run)

/-!
# An unfinished ordinary map (E-24 vii)

We follow the identified program F(x) = [x].map(F), F(1), including lexical lookup, supply,
the first VALUE demand of x, and projection of the callback. Every callback gets its own fresh
Ready cell. At a finite fuel bound a completed result would have to agree with two distinct
singleton lists. Induction decreases the bound at the recursive callback. In particular there
is no successful first iteration, cyclic data, or call to a post-processing operation.
-/
namespace KatLang.RecursiveMapWholeRead

/-! ## 1. Outcomes up to incompleteness -/

/-- `m` from `s` is incomplete, or ends with outcome `r` in state `t`. -/
def Ev {α : Type} (m : EvalM α) (s : EvalState) (r : EvalOutcome α) (t : EvalState) : Prop :=
  (m.runState s).1 = .incomplete ∨ m.runState s = (r, t)

variable {cap : Nat}

/-- Up to and including the given fuel bound, a completed call has exactly this outcome and state. -/
def EvF (cap : Nat) (c : EvalCall) (s : EvalState) (r : EvalOutcome c.Ret) (t : EvalState) : Prop :=
  ∀ j, j ≤ cap → (evalFuel j c).runState s = (.incomplete, {}) ∨ (evalFuel j c).runState s = (r, t)

@[local simp] theorem get_run (s : EvalState) : (get : EvalM EvalState).runState s = (.ok s, s) := rfl
@[local simp] theorem set_run (s t : EvalState) : (set t : EvalM PUnit).runState s = (.ok PUnit.unit, t) := rfl
@[local simp] theorem modify_run (f : EvalState → EvalState) (s : EvalState) :
    (modify f : EvalM PUnit).runState s = (.ok PUnit.unit, f s) := rfl
@[local simp] theorem pure_run {α : Type} (a : α) (s : EvalState) : (pure a : EvalM α).runState s = (.ok a, s) := rfl
@[local simp] theorem throw_run {α : Type} (e : Error) (s : EvalState) :
    (throw e : EvalM α).runState s = (.error e, s) := rfl
@[local simp] theorem error_run {α : Type} (e : Error) (s : EvalState) :
    (EvalM.error e : EvalM α).runState s = (.error e, s) := rfl

theorem Ev.of_eq {α : Type} {m : EvalM α} {s : EvalState} {r : EvalOutcome α} {t : EvalState}
    (h : m.runState s = (r, t)) : Ev m s r t := .inr h

theorem Ev.pure {α : Type} (a : α) (s : EvalState) : Ev (pure a : EvalM α) s (.ok a) s := .inr rfl

theorem Ev.bind {α β : Type} {m : EvalM α} {f : α → EvalM β} {s u t : EvalState} {a : α}
    {r : EvalOutcome β} (hm : Ev m s (.ok a) u) (hf : Ev (f a) u r t) : Ev (m >>= f) s r t := by
  unfold Ev at *
  rw [EvalM.bind_runState]
  rcases hm with hm | hm
  · left
    revert hm
    rcases m.runState s with ⟨o, v⟩
    intro hm
    simp only at hm
    subst hm
    rfl
  · rw [hm]
    exact hf

/-- A call's outcome at every fuel, from its body's outcome over every fuel iterate. -/
theorem EvF.of_body {c : EvalCall} {s : EvalState} {r : EvalOutcome c.Ret} {t : EvalState}
    (h : ∀ j, j < cap → Ev (evalStep (evalFuel j) c) s r t) : EvF cap c s r t := by
  intro j hj
  cases j with
  | zero => exact .inl rfl
  | succ j =>
    rw [evalFuel_succ]
    by_cases hc : ((evalStep (evalFuel j) c).runState s).1 = .incomplete
    · exact .inl (normalize_of_incomplete _ s hc)
    · rw [normalize_of_complete _ s hc]
      rcases h j hj with h' | h'
      · exact absurd h' hc
      · exact .inr h'

/-- A recursive call inside a body: its outcome up to incompleteness. -/
theorem EvF.ev {c : EvalCall} {s : EvalState} {r : EvalOutcome c.Ret} {t : EvalState}
    (h : EvF cap c s r t) (j : Nat) (hj : j < cap) : Ev (evalFuel j c) s r t := by
  rcases h j (Nat.le_of_lt hj) with h | h
  · left; rw [h]
  · right; exact h


/-! ## 2. The terms the run builds -/

/-- The body of `F`: `[x].map(F)` as the front end elaborates it. -/
def fBody : Expr := .dotMember (.listLiteral [.param "x"]) "map" (.resolve "map") (some [.resolve "F"])
def xPattern : ParameterPattern := .capture { name := "x", kind := .normal }
/-- `F` as identified. -/
def fDef : Algorithm := .mk none [xPattern] [] [] [fBody] (some (.syntax 2))
def fProp : PropDef :=
  { name := "F", alg := fDef, isPublic := false, exposure := .exported, identity := some (.syntax 1),
    requiredOwnerDepths := none }
def callF1 : Expr := .call (.resolve "F") [.num 1]
/-- The identified program. -/
def progA : Algorithm := .mk none [] [] [fProp] [callF1] (some (.syntax 0))
def preludeScope : ScopeCtx := preludeAlg.asScopeCtx
/-- The program wired under the prelude. -/
def progW : Algorithm := .mk (some preludeScope) [] [] [fProp] [callF1] (some (.syntax 0))
def progScope : ScopeCtx := .mk (some preludeScope) [] [] [fProp] [callF1] [] none (some (.syntax 0))
/-- `F` wired under the program: what every lookup of `F` yields. -/
def FW : Algorithm := .mk (some progScope) [xPattern] [] [] [fBody] (some (.syntax 2))
/-- The head scope of the `F` invocation recorded as activation `A`. -/
def fScope (A : Nat) : ScopeCtx := .mk (some progScope) ["x"] [] [] [fBody] [] (some A) (some (.syntax 2))
/-- The context of an `F` body entered over the caller stack `stk`, with `x` at cell `X`, binding
    context `B` and activation `A`. -/
def fCtx (stk : List Algorithm) (X B A : Nat) : EvalCtx :=
  { callStack := FW :: stk, needEnv := [("x", X)], bindingContext := B, headScope := some (fScope A) }

@[local simp] theorem FW_params : FW.params = ["x"] := rfl
@[local simp] theorem fCtx_head (stk : List Algorithm) (X B A : Nat) : (fCtx stk X B A).head? = some FW := rfl
@[local simp] theorem fCtx_site (stk : List Algorithm) (X B A : Nat) : siteScope? (fCtx stk X B A) = some (fScope A) := rfl
@[local simp] theorem fCtx_needEnv (stk : List Algorithm) (X B A : Nat) : (fCtx stk X B A).needEnv = [("x", X)] := rfl

/-! ## 3. Wrappers on success -/

theorem Ev.evalAttempt {α : Type} {m : EvalM α} {s t : EvalState} {a : α} (h : Ev m s (.ok a) t) :
    Ev (KatLang.evalAttempt m) s (.ok (.ok a)) t := by
  unfold Ev at *
  rcases h with h | h
  · left
    rcases hr : m.runState s with ⟨o, u⟩
    rw [hr] at h
    simp only at h
    subst h
    rw [evalAttempt_runState_of_incomplete m s u hr]
  · right
    exact evalAttempt_runState_of_complete m s t (.ok a) h

theorem Ev.withNested {α : Type} {m : EvalM α} {s t : EvalState} {a : α} (h : Ev m s (.ok a) t) :
    Ev (withNestedMissingOutput m) s (.ok a) t := by
  unfold withNestedMissingOutput
  exact Ev.bind (Ev.evalAttempt h) (Ev.pure _ _)

theorem Ev.withCtx {α : Type} {msg : String} {m : EvalM α} {s t : EvalState} {a : α} (h : Ev m s (.ok a) t) :
    Ev (KatLang.withCtx msg m) s (.ok a) t := by
  unfold KatLang.withCtx
  exact Ev.bind (Ev.evalAttempt h) (Ev.pure _ _)

theorem Ev.map {α β : Type} {f : α → β} {m : EvalM α} {s t : EvalState} {a : α} (h : Ev m s (.ok a) t) :
    Ev (f <$> m) s (.ok (f a)) t := by
  show Ev (m >>= fun x => (Pure.pure (f x) : EvalM β)) s _ t
  exact Ev.bind h (Ev.pure _ _)

/-! ## 4. The VALUE demand shell over one cell -/

def markEvaluating (s : EvalState) (a : Nat) : EvalState :=
  { s with needs := s.needs.modify a (fun c => { c with state := .evaluating }) }

def markCompleted (s : EvalState) (a : Nat) (o : Except Error CountedResult) : EvalState :=
  { s with needs := s.needs.modify a (fun c => { c with state := .completed o }) }

/-- A suspended Ready cell completes with its stored value. -/
theorem demand_ready (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (s : EvalState) (cell : NeedCell) (v : CountedResult)
    (hcell : s.needs[a]? = some cell) (hsusp : cell.suspension = .ready v) (hstate : cell.state = .suspended)
    :
    Ev (NeedDemand.step ev route demand a) s (.ok v) (markCompleted (markEvaluating s a) a (.ok v)) := by
  apply Ev.of_eq
  simp [NeedDemand.step, hcell, hstate, hsusp, NeedDemand.suspendedValue, KatLang.evalAttempt,
    markCompleted, markEvaluating, EvalM.bind_runState]
  rfl

/-- A suspended cell holding a written expression that is no call plan: its VALUE is `ev`'s,
    re-counted at the value boundary. -/
theorem demand_expression (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (s t : EvalState) (cell : NeedCell) (e : Expr)
    (ctx : EvalCtx) (env : ValEnv) (r : CountedResult)
    (hcell : s.needs[a]? = some cell) (hstate : cell.state = .suspended)
    (hsusp : cell.suspension = .expression e ctx env) (hshape : NeedPlan.callShape? e ctx env = none)
    (hev : Ev (ev e ctx env) (markEvaluating s a) (.ok r) t) :
    Ev (NeedDemand.step ev route demand a) s (.ok (reCountValueBoundary r))
      (markCompleted t a (.ok (reCountValueBoundary r))) := by
  have hv : Ev (NeedDemand.suspendedValue ev route demand a cell.suspension) (markEvaluating s a)
      (.ok (reCountValueBoundary r)) t := by
    rw [hsusp]
    simp only [NeedDemand.suspendedValue, hshape]
    exact Ev.map hev
  unfold NeedDemand.step
  refine Ev.bind (Ev.of_eq rfl : Ev (get : EvalM EvalState) s (.ok s) s) ?_
  simp only [hcell, hstate]
  refine Ev.bind (Ev.of_eq rfl : Ev (modify _ : EvalM PUnit) s (.ok PUnit.unit) (markEvaluating s a)) ?_
  refine Ev.bind (Ev.evalAttempt hv) ?_
  refine Ev.bind (Ev.of_eq rfl : Ev (modify _ : EvalM PUnit) t (.ok PUnit.unit)
    (markCompleted t a (.ok (reCountValueBoundary r)))) ?_
  exact Ev.pure _ _


/-! ## 5. The production VALUE demand at every fuel -/

theorem demandRec_ready (a : Nat) (s : EvalState) (cell : NeedCell) (v : CountedResult)
    (hcell : s.needs[a]? = some cell) (hsusp : cell.suspension = .ready v) (hstate : cell.state = .suspended)
    :
    EvF cap (.demandNeedRecursive a) s (.ok v) (markCompleted (markEvaluating s a) a (.ok v)) :=
  EvF.of_body fun _ _ => demand_ready _ _ _ a s cell v hcell hsusp hstate

theorem demandRec_expression (a : Nat) (s t : EvalState) (cell : NeedCell) (e : Expr) (ctx : EvalCtx)
    (env : ValEnv) (r : CountedResult) (hcell : s.needs[a]? = some cell) (hstate : cell.state = .suspended)
    (hsusp : cell.suspension = .expression e ctx env) (hshape : NeedPlan.callShape? e ctx env = none)
    (hev : EvF cap (.evalSuppliedAt a e ctx env) (markEvaluating s a) (.ok r) t) :
    EvF cap (.demandNeedRecursive a) s (.ok (reCountValueBoundary r))
      (markCompleted t a (.ok (reCountValueBoundary r))) :=
  EvF.of_body fun j hj => demand_expression _ _ _ a s t cell e ctx env r hcell hstate hsusp hshape (hev.ev j hj)

theorem evalCounted_listLiteral (els : List Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState)
    (r : CountedResult) (h : EvF cap (.evalListLiteralCounted els ctx env) s (.ok r) t) :
    EvF cap (.evalCounted (.listLiteral els) ctx env) s (.ok r) t :=
  EvF.of_body fun j hj => Ev.withNested (h.ev j hj)

theorem evalSuppliedAt_plain (a : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState)
    (r : CountedResult) (hlink : linkEdge? e = none) (h : EvF cap (.evalCounted e ctx env) s (.ok r) t) :
    EvF cap (.evalSuppliedAt a e ctx env) s (.ok r) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.evalSuppliedAt (evalFuel j) a e ctx env) s (.ok r) t
    unfold EvalBody.evalSuppliedAt
    rw [hlink]
    exact h.ev j hj


theorem Ev.evalAttempt_error {α : Type} {m : EvalM α} {s t : EvalState} {e : Error}
    (h : Ev m s (.error e) t) :
    Ev (KatLang.evalAttempt m) s (.ok (.error e)) t := by
  unfold Ev at *
  rcases h with h | h
  · left
    rcases hr : m.runState s with ⟨o, u⟩
    rw [hr] at h
    simp only at h
    subst h
    rw [evalAttempt_runState_of_incomplete m s u hr]
  · right
    exact evalAttempt_runState_of_complete m s t (.error e) h

/-! ## 7. Resolution inside `F` -/

/-- The prelude as the owner of its bindings. -/
def preludeOwner : Algorithm := .mk none [] [] preludeScope.props [] none
def mapProp : PropDef := publicProp "map" (.builtin .mapBuiltin)
def mapResolved : ResolvedProperty := { owner := preludeOwner, binding := mapProp, alg := .builtin .mapBuiltin }

theorem resolveAlg_listLiteral (els : List Expr) (ctx : EvalCtx) (s : EvalState) :
    EvF cap (.resolveAlg (.listLiteral els) ctx) s (.error (.notAnAlgorithm "list literal")) s :=
  EvF.of_body fun _ _ => Ev.of_eq rfl

theorem resolveDotReceiver_listLiteral (els : List Expr) (ctx : EvalCtx) (s : EvalState) :
    EvF cap (.resolveDotReceiver? (.listLiteral els) ctx) s (.ok none) s :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.resolveDotReceiver? (evalFuel j) (.listLiteral els) ctx) s _ s
    unfold EvalBody.resolveDotReceiver?
    exact Ev.bind (Ev.evalAttempt_error ((resolveAlg_listLiteral els ctx s).ev j hj)) (Ev.pure _ _)

theorem lookupStructural_map :
    lookupInParentsStructuralProperty progScope "map" =
      some { owner := preludeOwner, binding := mapProp, alg := .builtin .mapBuiltin } := rfl

theorem lookupRaw_map (ctx : EvalCtx) : lookupLexicalPropertyRaw FW "map" ctx = pure mapResolved := by
  unfold lookupLexicalPropertyRaw
  rw [show Algorithm.lookupPropDefAny? FW "map" = none from rfl, show Algorithm.parent FW = some progScope from rfl,
    ]
  dsimp only
  rw [lookupStructural_map]
  rfl

theorem lookup_map (stk : List Algorithm) (X B A : Nat) (s : EvalState) :
    EvF cap (.lookupLexicalProperty FW "map" (fCtx stk X B A)) s (.ok mapResolved) s :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.lookupLexicalProperty (evalFuel j) FW "map" (fCtx stk X B A)) s _ s
    unfold EvalBody.lookupLexicalProperty
    rw [lookupRaw_map]
    exact Ev.of_eq rfl


theorem resolveAlg_map (stk : List Algorithm) (X B A : Nat) (s : EvalState) :
    EvF cap (.resolveAlg (.resolve "map") (fCtx stk X B A)) s (.ok (.builtin .mapBuiltin)) s :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.resolveAlg (evalFuel j) (.resolve "map") (fCtx stk X B A)) s _ s
    exact Ev.bind ((lookup_map stk X B A s).ev j hj) (Ev.pure _ _)

/-! ## 8. The `map` builtin over `[x]` -/

def mapMetadata : SequenceBuiltinMetadata := { suffixArgs := [{ name := "mapper" }] }
def litX : Expr := .listLiteral [.param "x"]
def resolveF : Expr := .resolve "F"
/-- A supplied argument cell with its written source. -/
def suppliedArg (a : Nat) (src : Option Expr) : ResolvedArgumentAlgorithm :=
  { need := a, source? := src }
def itemOf (a : Nat) (src : Option Expr) : CallableCallItem :=
  { need := a, source? := src }

theorem demandItem (a : Nat) (src : Option Expr) (ctx : EvalCtx) (s t : EvalState)
    (v : CountedResult) (h : EvF cap (.demandNeedRecursive a) s (.ok v) t) :
    EvF cap (.demandSequenceBuiltinCallItemValue (itemOf a src) ctx) s
      (.ok { itemOf a src with value? := some v.fst }) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.demandSequenceBuiltinCallItemValue (evalFuel j) (itemOf a src) ctx) s _ t
    unfold EvalBody.demandSequenceBuiltinCallItemValue
    simp only [itemOf, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact Ev.bind (Ev.evalAttempt (h.ev j hj)) (Ev.pure _ _)

theorem bindMap (L M : Nat) (ctx : EvalCtx) (s t : EvalState) (v : Result)
    (h : EvF cap (.demandNeedRecursive L) s (.ok (v, 1)) t) (hv : v = .listValue [.atom 1]) :
    EvF cap (.bindSequenceBuiltinArguments .mapBuiltin mapMetadata [suppliedArg L (some litX), suppliedArg M (some resolveF)] ctx)
      s (.ok (.ordinary { items := [.atom 1] } [.needAlgorithm M])) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.bindSequenceBuiltinArguments (evalFuel j) .mapBuiltin mapMetadata _ ctx) s _ t
    unfold EvalBody.bindSequenceBuiltinArguments
    simp only [collectSequenceCallableCallItems, suppliedArg, mapMetadata, List.map, List.length_cons,
      List.length_nil, Builtin.readsRetainedCollector]
    simp only [show ((0 + 1 + 1 : Nat) != 1 + (0 + 1)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine Ev.bind ((demandItem L (some litX) ctx s t (v, 1) h).ev j hj) ?_
    subst hv
    apply Ev.of_eq
    simp [builtinCollectionItems,
      Result.projectionItems, prepareSequenceBuiltinInput, applySequenceBuiltinEmptyPolicy,
      EvalBody.bindSequenceBuiltinArguments.prepareControls, prepareSequenceBuiltinSuffixArgItem]


/-- The state after one allocation. -/
def pushCell (s : EvalState) (sus : NeedSuspension) : EvalState :=
  { s with needs := s.needs.push { suspension := sus } }

theorem applyMap (L M : Nat) (ctx : EvalCtx) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.applyBuiltinCountedSequence .mapBuiltin mapMetadata [suppliedArg L (some litX), suppliedArg M (some resolveF)] ctx [])
      s (.ok r) t) :
    EvF cap (.applyBuiltinCounted .mapBuiltin [suppliedArg L (some litX), suppliedArg M (some resolveF)] ctx [])
      s (.ok r) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.applyBuiltinCounted (evalFuel j) .mapBuiltin _ ctx []) s _ _
    unfold EvalBody.applyBuiltinCounted
    exact Ev.withNested (h.ev j hj)

theorem suppliedMap (L M : Nat) (ctx : EvalCtx) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.applyBuiltinCounted .mapBuiltin [suppliedArg L (some litX), suppliedArg M (some resolveF)] ctx [])
      s (.ok r) t) :
    EvF cap (.evalSuppliedCallCounted .none (.builtin .mapBuiltin) [(L, some litX), (M, some resolveF)] ctx [] "map")
      s (.ok r) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.evalSuppliedCallCounted (evalFuel j) .none (.builtin .mapBuiltin) _ ctx [] "map") s _ _
    unfold EvalBody.evalSuppliedCallCounted
    exact h.ev j hj

theorem formMap (spread : NeedSupply.SpreadEval) (ctx : EvalCtx) (s : EvalState) :
    (NeedSupply.form spread ctx [] [litX, resolveF]).runState s =
      (.ok [(s.needs.size, some litX), (s.needs.size + 1, some resolveF)],
        pushCell (pushCell s (.expression litX ctx [])) (.expression resolveF ctx [])) := by
  simp [NeedSupply.form, NeedSupply.slot, supplyNeed, litX, resolveF, allocate_run, pushCell, EvalM.bind_runState]


/-- The supply of `map([x], F)` in front of a state. -/
def mapSupplied (ctx : EvalCtx) (s : EvalState) : EvalState :=
  pushCell (pushCell s (.expression litX ctx [])) (.expression resolveF ctx [])

theorem resolvedMap (ctx : EvalCtx) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalSuppliedCallCounted .none (.builtin .mapBuiltin)
      [(s.needs.size, some litX), (s.needs.size + 1, some resolveF)] ctx [] "map") (mapSupplied ctx s) (.ok r) t) :
    EvF cap (.evalResolvedCallCounted (.builtin .mapBuiltin) [litX, resolveF] ctx [] "map" .none) s (.ok r) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.evalResolvedCallCounted (evalFuel j) (.builtin .mapBuiltin) _ ctx [] "map" .none) s _ _
    unfold EvalBody.evalResolvedCallCounted
    exact Ev.bind (Ev.of_eq (formMap _ ctx s)) (h.ev j hj)

theorem lexicalMap (stk : List Algorithm) (X B A : Nat) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalResolvedCallCounted (.builtin .mapBuiltin) [litX, resolveF] (fCtx stk X B A) [] "map" .none)
      s (.ok r) t) :
    EvF cap (.callLexicalWithReceiverCounted "map" litX (.resolve "map") (some [resolveF]) (fCtx stk X B A) [])
      s (.ok r) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.callLexicalWithReceiverCounted (evalFuel j) "map" litX (.resolve "map") _ _ []) s _ _
    unfold EvalBody.callLexicalWithReceiverCounted
    exact Ev.bind ((resolveAlg_map stk X B A s).ev j hj) (h.ev j hj)

theorem dotMap (stk : List Algorithm) (X B A : Nat) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.callLexicalWithReceiverCounted "map" litX (.resolve "map") (some [resolveF]) (fCtx stk X B A) [])
      s (.ok r) t) :
    EvF cap (.evalDotCallCounted litX "map" (.resolve "map") (some [resolveF]) (fCtx stk X B A) []) s (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalDotCallCounted litX "map" (.resolve "map") (some [resolveF]) (fCtx stk X B A) []) =
      EvalBody.evalDotCallCounted (evalFuel j) litX "map" (.resolve "map") (some [resolveF]) (fCtx stk X B A) [] := rfl
    rw [e]
    unfold EvalBody.evalDotCallCounted
    refine Ev.bind ((resolveDotReceiver_listLiteral [.param "x"] (fCtx stk X B A) s).ev j hj) ?_
    simp only [selectDotEdge, DotMiss.ofName]
    exact h.ev j hj

theorem countedBody (stk : List Algorithm) (X B A : Nat) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalDotCallCounted litX "map" (.resolve "map") (some [resolveF]) (fCtx stk X B A) []) s (.ok r) t) :
    EvF cap (.evalCounted fBody (fCtx stk X B A) []) s (.ok r) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.evalCounted (evalFuel j) fBody _ []) s _ _
    unfold EvalBody.evalCounted
    exact Ev.withCtx (h.ev j hj)

theorem rowsBody (ctx : EvalCtx) (s t : EvalState) (v : Result)
    (h : EvF cap (.evalCounted fBody ctx []) s (.ok (v, 1)) t) :
    EvF cap (.evalOutputRowsPreparedCore [fBody] ctx []) s (.ok { counted := (v, 1), outputSlots := [v] }) t :=
  EvF.of_body fun j hj => by
    show Ev (EvalBody.evalOutputRowsPreparedCore (evalFuel j) [fBody] ctx []) s _ _
    unfold EvalBody.evalOutputRowsPreparedCore
    rw [EvalBody.evalOutputRowsPreparedCore.collect.eq_2]
    refine Ev.bind (Ev.withNested (h.ev j hj)) ?_
    simp only [fBody]
    rw [EvalBody.evalOutputRowsPreparedCore.collect.eq_1]
    exact Ev.pure _ _


/-! ## 9. Entering `F` -/

/-- The activation an `F` call records for `x` at cell `X` in binding context `b`. -/
def fActivation (X b : Nat) : ParameterActivation :=
  { values := [], needs := [("x", X)], bindingContext := b, ownsInvocation := true }

def recordAct (s : EvalState) (X b : Nat) : EvalState :=
  { s with lexicalActivations := s.lexicalActivations.push (fActivation X b) }

/-- The context a binding boundary hands to `F`'s body. -/
def entryCtx (ctxC : EvalCtx) (X b : Nat) : EvalCtx :=
  { ctxC with bindingContext := b, needEnv := [("x", X)], enteringInvocation := true }

theorem enterF (ctxC : EvalCtx) (X b : Nat) (s : EvalState) :
    (enterAlgorithmBody FW (entryCtx ctxC X b) []).runState s =
      (.ok (fCtx ctxC.callStack X b s.lexicalActivations.size), recordAct s X b) := by
  rcases ctxC with ⟨cs, ne, bc, hs, ei⟩
  simp [enterAlgorithmBody, bodyBindingContext, entryCtx, recordParameterActivation, recordAct, fActivation, EvalM.bind_runState]
  rfl

theorem preparedF (ctxC : EvalCtx) (X b : Nat) (s t : EvalState) (out : PreparedAlgorithmOutput)
    (h : EvF cap (.evalOutputRowsPreparedCore [fBody] (fCtx ctxC.callStack X b s.lexicalActivations.size) [])
      (recordAct s X b) (.ok out) t) :
    EvF cap (.evalAlgOutputPreparedCore FW (entryCtx ctxC X b) []) s (.ok out) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalAlgOutputPreparedCore FW (entryCtx ctxC X b) []) =
      EvalBody.evalAlgOutputPreparedCore (evalFuel j) FW (entryCtx ctxC X b) [] := rfl
    rw [e]
    have hbody : EvalBody.evalAlgOutputPreparedCore (evalFuel j) FW (entryCtx ctxC X b) [] =
        (do let pushedCtx ← enterAlgorithmBody FW (entryCtx ctxC X b) []
            (evalFuel j).evalOutputRowsPreparedCore [fBody] pushedCtx []) := rfl
    rw [hbody]
    exact Ev.bind (Ev.of_eq (enterF ctxC X b s)) (h.ev j hj)


theorem countedF (ctxE : EvalCtx) (s t : EvalState) (out : PreparedAlgorithmOutput)
    (h : EvF cap (.evalAlgOutputPreparedCore FW ctxE []) s (.ok out) t) :
    EvF cap (.evalAlgOutputCountedCore FW ctxE []) s (.ok out.counted) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalAlgOutputCountedCore FW ctxE []) =
      EvalBody.evalAlgOutputCountedCore (evalFuel j) FW ctxE [] := rfl
    rw [e]
    exact Ev.bind (h.ev j hj) (Ev.pure _ _)

theorem bindX (ch : NeedChannels) (X : Nat) (s : EvalState) :
    (bindNeedPatterns ch [NeedPattern.ofParameter xPattern] [X]).runState s = (.ok (some [("x", X)]), s) := by
  simp [bindNeedPatterns, NeedBinder.bindPatterns, NeedBinder.bindLevel, NeedBinder.cardinalityGate,
    NeedBinder.bindSources, NeedBinder.sourceAddress, NeedBinder.bindOne, NeedBinder.bindName,
    NeedPattern.ofParameter, xPattern, needRepeatedNames, needLevelSources, needAcceptsCardinality,
    NeedBindState.withPlain, NeedEnv.rebind, needMinimumSuppliedSlots, needSourceAt, NeedPattern.isCollecting,
    NeedPattern.names]

def bumpBC (s : EvalState) : EvalState := { s with nextBindingContext := s.nextBindingContext + 1 }

theorem needBC (ctxC : EvalCtx) (X : Nat) (s : EvalState)
    (hne : ctxC.needEnv.filter (fun entry => !(["x"] : List Ident).contains entry.fst) = []) :
    (needBindingContext ctxC [("x", X)]).runState s =
      (.ok { ctxC with bindingContext := s.nextBindingContext, needEnv := [("x", X)] }, bumpBC s) := by
  simp only [needBindingContext, EvalCtx.bindParameters, EvalM.bind_runState, get_run, set_run, pure_run, List.map]
  rw [hne]
  rfl

theorem userSupplyF (ctxC : EvalCtx) (X : Nat) (s t : EvalState) (r : CountedResult)
    (hne : ctxC.needEnv.filter (fun entry => !(["x"] : List Ident).contains entry.fst) = [])
    (h : EvF cap (.evalAlgOutputCountedCore FW (entryCtx ctxC X s.nextBindingContext) []) (bumpBC s) (.ok r) t) :
    EvF cap (.evalNeedUserSupply FW [X] ctxC []) s (.ok (reCountValueBoundary r)) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalNeedUserSupply FW [X] ctxC []) =
      EvalBody.evalNeedUserSupply (evalFuel j) FW [X] ctxC [] := rfl
    rw [e]
    have hbody : EvalBody.evalNeedUserSupply (evalFuel j) FW [X] ctxC [] = (do
        let result <- (do
          let some bindings <- withNestedMissingOutput
              (bindNeedPatterns (evalFuel j).bindingChannels [NeedPattern.ofParameter xPattern] [X])
            | throw Error.badArity
          let next <- needBindingContext ctxC bindings
          (evalFuel j).evalAlgOutputCounted FW { next with enteringInvocation := true } [])
        pure (reCountValueBoundary result)) := by
      -- The head `[x]` is no unpacking receiver, so the head binder is the binder (issue #207).
      have hhead : unpackingHead? [NeedPattern.ofParameter xPattern] [X] = none := by
        simp [NeedPattern.ofParameter, xPattern, unpackingHead?]
      rw [← EvalBody.bindUserHead_ordinary (evalFuel j) [NeedPattern.ofParameter xPattern] [X] hhead]
      rfl
    rw [hbody]
    refine Ev.bind ?_ (Ev.pure _ _)
    refine Ev.bind (Ev.withNested (Ev.of_eq (bindX _ X s))) ?_
    dsimp only
    refine Ev.bind (Ev.of_eq (needBC ctxC X s hne)) ?_
    exact h.ev j hj


/-! ## 10. One call of `F` -/

/-- The body context of the `F` call made from `ctxC` in state `s` with `x` at cell `X`. -/
def callCtx (ctxC : EvalCtx) (X : Nat) (s : EvalState) : EvalCtx :=
  fCtx ctxC.callStack X s.nextBindingContext s.lexicalActivations.size

/-- The state after `map([x], F)` formed its supply inside that call. -/
def callSupplied (ctxC : EvalCtx) (X : Nat) (s : EvalState) : EvalState :=
  mapSupplied (callCtx ctxC X s) (recordAct (bumpBC s) X s.nextBindingContext)

@[local simp] theorem pushCell_size (s : EvalState) (sus : NeedSuspension) :
    (pushCell s sus).needs.size = s.needs.size + 1 := by simp [pushCell]
@[local simp] theorem markEvaluating_size (s : EvalState) (a : Nat) :
    (markEvaluating s a).needs.size = s.needs.size := by simp [markEvaluating]
@[local simp] theorem markCompleted_size (s : EvalState) (a : Nat) (o : Except Error CountedResult) :
    (markCompleted s a o).needs.size = s.needs.size := by simp [markCompleted]
@[local simp] theorem recordAct_needs (s : EvalState) (X b : Nat) : (recordAct s X b).needs = s.needs := rfl
@[local simp] theorem bumpBC_needs (s : EvalState) : (bumpBC s).needs = s.needs := rfl

theorem callSupplied_size (ctxC : EvalCtx) (X : Nat) (s : EvalState) :
    (callSupplied ctxC X s).needs.size = s.needs.size + 2 := by
  simp [callSupplied, mapSupplied]

theorem callSupplied_receiver (ctxC : EvalCtx) (X : Nat) (s : EvalState) :
    (callSupplied ctxC X s).needs[s.needs.size]? = some { suspension := .expression litX (callCtx ctxC X s) [] } := by
  simp [callSupplied, mapSupplied, pushCell, Array.getElem?_push]

/-! ## 11. The mapper `F`: its CALLABLE projection -/

theorem lookupStructural_F :
    lookupInParentsStructuralProperty progScope "F" = some { owner := progW, binding := fProp, alg := FW } := rfl

theorem lookupRaw_F (ctx : EvalCtx) :
    lookupLexicalPropertyRaw FW "F" ctx = pure { owner := progW, binding := fProp, alg := FW } := by
  unfold lookupLexicalPropertyRaw
  rw [show Algorithm.lookupPropDefAny? FW "F" = none from rfl, show Algorithm.parent FW = some progScope from rfl]
  dsimp only
  rw [lookupStructural_F]

theorem projectWritten_F (stk : List Algorithm) (X B A : Nat) (s : EvalState) :
    EvF cap (.projectNeedWritten resolveF (fCtx stk X B A)) s (.ok (some FW)) s :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.projectNeedWritten resolveF (fCtx stk X B A)) =
      EvalBody.projectNeedWritten (evalFuel j) resolveF (fCtx stk X B A) := rfl
    rw [e]
    unfold EvalBody.projectNeedWritten
    simp only [resolveF, fCtx]
    rw [lookupRaw_F]
    refine Ev.bind (Ev.evalAttempt (Ev.pure _ s)) ?_
    exact Ev.pure _ _

theorem projectWrittenAt_F (a : Nat) (stk : List Algorithm) (X B A : Nat) (s : EvalState) :
    EvF cap (.projectNeedWrittenAt a resolveF (fCtx stk X B A)) s (.ok (some FW)) s :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.projectNeedWrittenAt a resolveF (fCtx stk X B A)) =
      EvalBody.projectNeedWrittenAt (evalFuel j) a resolveF (fCtx stk X B A) := rfl
    rw [e]
    unfold EvalBody.projectNeedWrittenAt
    simp only [resolveF, linkEdge?]
    exact (projectWritten_F stk X B A s).ev j hj

def markProjecting (s : EvalState) (a : Nat) : EvalState :=
  { s with needs := s.needs.modify a (fun c => { c with callable := .projecting }) }

def markProjected (s : EvalState) (a : Nat) (o : Except Error (Option Algorithm)) : EvalState :=
  { s with needs := s.needs.modify a (fun c => { c with callable := .projected o }) }

theorem project_expression (written : Expr → EvalCtx → EvalM (Option Algorithm)) (a : Nat) (s t : EvalState)
    (cell : NeedCell) (src : Expr) (caller : EvalCtx) (values : ValEnv) (r : Option Algorithm)
    (hcell : s.needs[a]? = some cell) (hc : cell.callable = .unprojected)
    (hs : cell.suspension = .expression src caller values) (hwrap : shouldWrapArgExprAsValue src = false)
    (hw : Ev (written src caller) (markProjecting s a) (.ok r) t) :
    Ev (NeedProjection.step (NeedProjection.suspended written) a) s (.ok r) (markProjected t a (.ok r)) := by
  have hv : Ev (NeedProjection.suspended written cell.suspension) (markProjecting s a) (.ok r) t := by
    rw [hs]
    simp only [NeedProjection.suspended, hwrap, Bool.false_eq_true, ↓reduceIte]
    exact hw
  unfold NeedProjection.step
  refine Ev.bind (Ev.of_eq rfl : Ev (get : EvalM EvalState) s (.ok s) s) ?_
  simp only [hcell, hc]
  refine Ev.bind (Ev.of_eq rfl : Ev (modify _ : EvalM PUnit) s (.ok PUnit.unit) (markProjecting s a)) ?_
  refine Ev.bind (Ev.evalAttempt hv) ?_
  refine Ev.bind (Ev.of_eq rfl : Ev (modify _ : EvalM PUnit) t (.ok PUnit.unit) (markProjected t a (.ok r))) ?_
  exact Ev.pure _ _

theorem projectMapper (a : Nat) (stk : List Algorithm) (X B A : Nat) (s : EvalState) (cell : NeedCell)
    (hcell : s.needs[a]? = some cell) (hc : cell.callable = .unprojected)
    (hs : cell.suspension = .expression resolveF (fCtx stk X B A) []) :
    EvF cap (.projectNeedCallable a) s (.ok (some FW)) (markProjected (markProjecting s a) a (.ok (some FW))) :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.projectNeedCallable a) = EvalBody.projectNeedCallable (evalFuel j) a := rfl
    rw [e]
    exact project_expression _ a s _ cell resolveF (fCtx stk X B A) [] (some FW) hcell hc hs rfl
      ((projectWrittenAt_F a stk X B A _).ev j hj)

theorem mapperSlot (a : Nat) (s t : EvalState)
    (h : EvF cap (.projectNeedCallable a) s (.ok (some FW)) t) :
    EvF cap (.expectPreparedSequenceBuiltinAlgorithmSuffixArg .mapBuiltin [{ name := "mapper" }]
      [.needAlgorithm a] 0) s (.ok FW) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.expectPreparedSequenceBuiltinAlgorithmSuffixArg .mapBuiltin [{ name := "mapper" }]
        [.needAlgorithm a] 0) = EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg (evalFuel j) .mapBuiltin
        [{ name := "mapper" }] [.needAlgorithm a] 0 := rfl
    rw [e]
    unfold EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
    simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
    exact Ev.bind (h.ev j hj) (Ev.pure _ _)


theorem evalCounted_num (n : Int) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    EvF cap (.evalCounted (.num n) ctx env) s (.ok (.atom n, 1)) s :=
  EvF.of_body fun _ _ => Ev.of_eq rfl

theorem callbackUser (ctxF : EvalCtx) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalNeedUserSupply FW [s.needs.size] ctxF []) (pushCell s (.ready (.atom 1, 1))) (.ok r) t) :
    EvF cap (.evalUserCallbackCallCounted FW [(.atom 1, 1)] ctxF []) s (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalUserCallbackCallCounted FW [(.atom 1, 1)] ctxF []) =
      EvalBody.evalUserCallbackCallCounted (evalFuel j) FW [(.atom 1, 1)] ctxF [] := rfl
    rw [e]
    unfold EvalBody.evalUserCallbackCallCounted
    refine Ev.bind (Ev.of_eq (by simp [List.mapM, List.mapM.loop, readyNeed, allocate_run, pushCell, EvalM.bind_runState])) (h.ev j hj)

theorem callbackResolved (ctxF : EvalCtx) (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalUserCallbackCallCounted FW [(.atom 1, 1)] ctxF []) s (.ok r) t) :
    EvF cap (.evalResolvedCallbackCallCounted FW [(.atom 1, 1)] ctxF [] "map transform") s (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalResolvedCallbackCallCounted FW [(.atom 1, 1)] ctxF [] "map transform") =
      (evalFuel j) (.evalUserCallbackCallCounted FW [(.atom 1, 1)] ctxF []) := rfl
    rw [e]
    exact h.ev j hj

theorem mapCounted (ctxF : EvalCtx) (s t : EvalState) (v : Result)
    (h : EvF cap (.evalResolvedCallbackCallCounted FW [(.atom 1, 1)] ctxF [] "map transform") s (.ok (v, 1)) t) :
    EvF cap (.evalMapCounted [(.atom 1, 1)] FW ctxF []) s (.ok (.listValue [v], 1)) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalMapCounted [(.atom 1, 1)] FW ctxF []) =
      EvalBody.evalMapCounted (evalFuel j) [(.atom 1, 1)] FW ctxF [] := rfl
    rw [e]
    unfold EvalBody.evalMapCounted
    simp only [EvalBody.evalMapCounted.mapLoop]
    refine Ev.bind (Ev.bind (Ev.withCtx (h.ev j hj)) (Ev.bind (Ev.pure [] t) (Ev.pure _ t))) ?_
    exact Ev.pure _ _

def ItemOne (cell : NeedCell) : Prop :=
  cell.state = .suspended ∧
    (cell.suspension = .ready (.atom 1, 1) ∨ ∃ ctx, cell.suspension = .expression (.num 1) ctx [])

theorem demandX (X : Nat) (s : EvalState) (cell : NeedCell) (hX : s.needs[X]? = some cell) (h1 : ItemOne cell) :
    EvF cap (.demandNeedRecursive X) s (.ok (.atom 1, 1)) (markCompleted (markEvaluating s X) X (.ok (.atom 1, 1))) := by
  obtain ⟨hst, hready | ⟨ctx, hexpr⟩⟩ := h1
  · exact demandRec_ready X s cell _ hX hready hst
  · exact demandRec_expression X s (markEvaluating s X) cell (.num 1) ctx [] (.atom 1, 1) hX hst hexpr
      (by simp [NeedPlan.callShape?])
      (evalSuppliedAt_plain _ _ _ _ _ _ _ (by simp [linkEdge?]) (evalCounted_num 1 ctx [] _))

theorem getElem?_markEvaluating (s : EvalState) (a b : Nat) (h : a ≠ b) :
    (markEvaluating s a).needs[b]? = s.needs[b]? := by
  simp [markEvaluating, Array.getElem?_modify, h]
theorem getElem?_markCompleted (s : EvalState) (a b : Nat) (o : Except Error CountedResult) (h : a ≠ b) :
    (markCompleted s a o).needs[b]? = s.needs[b]? := by
  simp [markCompleted, Array.getElem?_modify, h]

/-- Completing the literal first reads the parameter through its original cell. -/
theorem literal (stk : List Algorithm) (X B A : Nat) (s t : EvalState)
    (h : EvF cap (.demandNeedRecursive X) s (.ok (.atom 1, 1)) t) :
    EvF cap (.evalListLiteralCounted [.param "x"] (fCtx stk X B A) []) s (.ok (.listValue [.atom 1], 1)) t := by
  let ctx := fCtx stk X B A
  have hp : EvF cap (.evalCounted (.param "x") ctx []) s (.ok (.atom 1, 1)) t := by
    refine EvF.of_body fun j hj => ?_
    show Ev (EvalBody.evalCounted (evalFuel j) (.param "x") ctx []) s _ _
    have hc : parameterContext "x" ctx [] = pure (ctx, []) := rfl
    simp only [EvalBody.evalCounted, hc]
    refine Ev.bind (Ev.pure _ _) ?_
    exact h.ev j hj
  have he : EvF cap (.evalExplicitSequenceValueExprSlots (.param "x") ctx []) s (.ok [.atom 1]) t :=
    EvF.of_body fun j hj => Ev.bind (hp.ev j hj) (Ev.pure _ _)
  have hr : EvF cap (.evalExplicitSequenceValueRowSlots [.param "x"] ctx []) s (.ok [.atom 1]) t := by
    refine EvF.of_body fun j hj => ?_
    show Ev (EvalBody.evalExplicitSequenceValueRowSlots (evalFuel j) [.param "x"] ctx []) s _ _
    simp only [EvalBody.evalExplicitSequenceValueRowSlots, EvalBody.evalExplicitSequenceValueRowSlots.collect]
    exact Ev.bind (Ev.withNested (he.ev j hj)) (Ev.pure _ _)
  exact EvF.of_body fun j hj => Ev.bind (hr.ev j hj) (Ev.pure _ _)

/-- Two incompatible candidate successes force the incomplete alternative. -/
theorem disjoint {c : EvalCall} {s t : EvalState} {r r' : EvalOutcome c.Ret}
    (h : EvF cap c s r t) (h' : EvF cap c s r' t) (hne : r ≠ r') :
    (evalFuel cap c).runState s = (.incomplete, {}) := by
  rcases h cap (Nat.le_refl _) with h | h
  · exact h
  rcases h' cap (Nat.le_refl _) with g | g
  · exact g
  exact False.elim (hne (congrArg Prod.fst (h.symm.trans g)))

def withInput (ctxC : EvalCtx) (X : Nat) (s : EvalState) : EvalState :=
  markEvaluating (callSupplied ctxC X s) s.needs.size

def finishedInput (ctxC : EvalCtx) (X : Nat) (s : EvalState) : EvalState :=
  markCompleted
    (markCompleted (markEvaluating (withInput ctxC X s) X) X (.ok (.atom 1, 1)))
    s.needs.size (.ok (.listValue [.atom 1], 1))

theorem input_old {ctxC : EvalCtx} {X : Nat} {s : EvalState} (hx : X < s.needs.size) :
    (withInput ctxC X s).needs[X]? = s.needs[X]? := by
  unfold withInput
  rw [getElem?_markEvaluating _ _ _ (by omega)]
  simp only [callSupplied, mapSupplied, pushCell, recordAct_needs, bumpBC_needs, Array.getElem?_push,
    Array.size_push, ite_eq_right (show X ≠ s.needs.size + 1 by omega), ite_eq_right (show X ≠ s.needs.size by omega)]

theorem mapper_intact {ctxC : EvalCtx} {X : Nat} {s : EvalState} (hx : X < s.needs.size) :
    (finishedInput ctxC X s).needs[s.needs.size + 1]? =
      some { suspension := .expression resolveF (callCtx ctxC X s) [] } := by
  unfold finishedInput withInput
  rw [getElem?_markCompleted _ _ _ _ (by omega), getElem?_markCompleted _ _ _ _ (by omega),
    getElem?_markEvaluating _ _ _ (by omega), getElem?_markEvaluating _ _ _ (by omega)]
  simp only [callSupplied, mapSupplied, pushCell, recordAct_needs, bumpBC_needs, Array.getElem?_push,
    Array.size_push, ite_true]

theorem fCall (limit : Nat) (ctxC : EvalCtx) (X : Nat) (s : EvalState) (cell : NeedCell)
    (hne : ctxC.needEnv.filter (fun entry => !(["x"] : List Ident).contains entry.fst) = [])
    (hx : X < s.needs.size) (hcell : s.needs[X]? = some cell) (hone : ItemOne cell) (v : Result) :
    EvF limit (.evalNeedUserSupply FW [X] ctxC []) s (.ok (.listValue [v], 1)) s := by
  induction limit using Nat.strongRecOn generalizing ctxC X s cell v with
  | ind limit ih =>
    let ctx := callCtx ctxC X s
    let L := s.needs.size
    let M := L + 1
    let t := finishedInput ctxC X s
    let u := markProjected (markProjecting t M) M (.ok (some FW))
    have hx' : (withInput ctxC X s).needs[X]? = some cell := (input_old (ctxC := ctxC) hx).trans hcell
    have hL : EvF limit (.demandNeedRecursive L) (callSupplied ctxC X s) (.ok (.listValue [.atom 1], 1)) t :=
      demandRec_expression L (callSupplied ctxC X s) _ _ litX ctx [] (.listValue [.atom 1], 1)
        (callSupplied_receiver ctxC X s) rfl rfl (by simp [NeedPlan.callShape?, litX])
        (evalSuppliedAt_plain _ _ _ _ _ _ _ (by simp [linkEdge?, litX])
          (evalCounted_listLiteral _ _ _ _ _ _ (literal _ _ _ _ _ _ (demandX X _ cell hx' hone))))
    have hb := bindMap L M ctx _ _ _ hL rfl
    have hp : EvF limit (.projectNeedCallable M) t (.ok (some FW)) u :=
      projectMapper M _ _ _ _ t _ (mapper_intact hx) rfl rfl
    have hmap : EvF limit (.applyBuiltinCountedSequence .mapBuiltin mapMetadata
        [suppliedArg L (some litX), suppliedArg M (some resolveF)] ctx []) (callSupplied ctxC X s)
        (.ok (.listValue [v], 1)) s := by
      refine EvF.of_body fun j hj => ?_
      have hc (w : Result) : EvF j (.evalMapCounted [(.atom 1, 1)] FW ctx []) u
          (.ok (.listValue [.listValue [w]], 1)) (pushCell u (.ready (.atom 1, 1))) :=
        mapCounted ctx u _ _ (callbackResolved _ _ _ _ (callbackUser _ _ _ _
          (ih j hj ctx u.needs.size (pushCell u (.ready (.atom 1, 1))) { suspension := .ready (.atom 1, 1) }
            rfl (by simp) (by simp only [pushCell, Array.getElem?_push, ite_true]) ⟨rfl, .inl rfl⟩ w)))
      have hi := disjoint (hc (.atom 0)) (hc (.atom 1)) (by intro h; cases h)
      show Ev (EvalBody.applyBuiltinCountedSequence (evalFuel j) .mapBuiltin mapMetadata _ ctx []) _ _ _
      unfold EvalBody.applyBuiltinCountedSequence
      refine Ev.bind (hb.ev j hj) ?_
      have check : checkStageCallback .mapBuiltin mapMetadata [.needAlgorithm M] = pure () := rfl
      refine Ev.bind (Ev.of_eq (by rw [check]; rfl) : Ev (checkStageCallback .mapBuiltin mapMetadata
        [.needAlgorithm M]) t (.ok ()) t) ?_
      refine Ev.bind ((mapperSlot M t u hp).ev j hj) ?_
      left
      exact congrArg Prod.fst hi
    exact userSupplyF ctxC X s s _ hne
      (countedF _ _ _ _ (preparedF ctxC X s.nextBindingContext (bumpBC s) _ _
        (rowsBody _ _ _ _ (countedBody _ _ _ _ _ _ _
          (dotMap _ _ _ _ _ _ _ (lexicalMap _ _ _ _ _ _ _ (resolvedMap _ _ _ _
            (suppliedMap _ _ _ _ _ _ (applyMap _ _ _ _ _ _ hmap)))))))))

/-! ## 17. The root: the program as `CoreTests/LazyCollections.lean` writes it -/

/-- `program` as `CoreTests/LazyCollections.lean` spells it: private properties, then output rows. -/
def program (props : List (String × Algorithm)) (rows : List Expr) : Expr := .algorithmExpr (algPrivate [] [] props rows)

/-- `F(x) = [x].map(F)` as `CoreTests/LazyCollections.lean` spells it. -/
def fAlg : Algorithm := alg ["x"] [] [] [.dotCall (.listLiteral [.param "x"]) "map" (some [.resolve "F"])]

/-- THE WITNESS: the program whose one output row is `F(1)`. -/
def witnessProgram : Expr := program [("F", fAlg)] [.call (.resolve "F") [.num 1]]

theorem id_fBody (n : Nat) : (identifyPropertyExpr fBody).run n = (fBody, n) := by
  simp only [fBody, identifyPropertyExpr, List.mapM, List.mapM.loop]
  rfl

theorem id_callF1 (n : Nat) : (identifyPropertyExpr callF1).run n = (callF1, n) := by
  simp only [callF1, identifyPropertyExpr, List.mapM, List.mapM.loop]
  rfl

theorem id_fAlg : (identifyPropertyAlgorithm fAlg).run 2 = (fDef, 3) := by
  rw [identifyPropertyAlgorithm]
  simp only [fAlg, alg, Algorithm.normalParameters, ParameterPattern.normalPatterns, Expr.dotCall]
  show (do
      let identity <- modifyGet (preparedAlgorithmIdentity none)
      return Algorithm.mk none [xPattern] (<- [].mapM identifyPropertyExpr) (<- [].mapM identifyPropertyDefinition)
        (<- [fBody].mapM identifyPropertyExpr) (some identity) : StateM Nat Algorithm).run 2 = _
  simp only [List.mapM, List.mapM.loop]
  simp [id_fBody, preparedAlgorithmIdentity, fDef]
  rfl

theorem id_fProp : (identifyPropertyDefinition (privateProp "F" fAlg)).run 1 = (fProp, 3) := by
  rw [identifyPropertyDefinition]
  simp [preparedPropertyIdentity, privateProp]
  rw [id_fAlg]
  rfl

theorem identified : (identifyPropertyExpr witnessProgram).run' 0 = .algorithmExpr progA := by
  simp only [witnessProgram, program, identifyPropertyExpr]
  rw [identifyPropertyAlgorithm]
  simp only [algPrivate, Algorithm.normalParameters, ParameterPattern.normalPatterns, propsPrivate, List.map,
    Algorithm.declarationId]
  simp only [List.mapM, List.mapM.loop]
  rw [show ((Expr.resolve "F").call [Expr.num 1]) = callF1 from rfl]
  simp [id_fProp, id_callF1, preparedAlgorithmIdentity]
  rfl

theorem preludeScope_def : preludeScope = .mk none [] [] preludeAlg.props [] [] none none := rfl

theorem wired_prog : wireToCaller { callStack := [preludeAlg] } progA = progW := by
  simp only [wireToCaller, List.head?, childOfInContext, scopeInContext, preludeScope, progA, progW]
  simp [activeDeclaration?, sameDeclaringScope, compatibleActivations, siteScope?, EvalCtx.head?, Algorithm.asScopeCtx,
    Algorithm.withParent, preludeAlg, Algorithm.parent, Algorithm.params, Algorithm.opens, Algorithm.props,
    Algorithm.output, Algorithm.branches, Algorithm.declarationId]

/-- The context of the program's rows. -/
def rootCtx : EvalCtx := { callStack := [progW, preludeAlg] }

theorem wired_F : childOfInContext progW fDef rootCtx = FW := by
  simp only [rootCtx, childOfInContext, scopeInContext, progW, FW, fDef, progScope]
  have hsame : sameDeclaringScope preludeScope preludeScope = true := by
    rw [preludeScope_def]; simp [sameDeclaringScope]
  have hcompat : compatibleActivations (some preludeScope) (some preludeScope) = true := by
    rw [preludeScope_def]; simp [compatibleActivations]
  simp [activeDeclaration?, sameDeclaringScope, compatibleActivations, siteScope?, EvalCtx.head?, Algorithm.asScopeCtx,
    Algorithm.withParent, Algorithm.parent, Algorithm.params, Algorithm.opens, Algorithm.props,
    Algorithm.output, Algorithm.branches, Algorithm.declarationId, hsame, hcompat, Algorithm.parameters,
    Algorithm.parameterPatterns, ScopeCtx.activation, show (PropertyIdentity.syntax 0 == PropertyIdentity.syntax 0) = true from rfl]


theorem lookupRaw_root :
    lookupLexicalPropertyRaw progW "F" rootCtx = pure { owner := progW, binding := fProp, alg := FW } := by
  unfold lookupLexicalPropertyRaw
  rw [show Algorithm.lookupPropDefAny? progW "F" = some fProp from rfl]
  dsimp only
  rw [show fProp.alg = fDef from rfl, wired_F]

theorem lookup_root (s : EvalState) :
    EvF cap (.lookupLexicalProperty progW "F" rootCtx) s (.ok { owner := progW, binding := fProp, alg := FW }) s :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.lookupLexicalProperty progW "F" rootCtx) =
      EvalBody.lookupLexicalProperty (evalFuel j) progW "F" rootCtx := rfl
    rw [e]
    unfold EvalBody.lookupLexicalProperty
    rw [lookupRaw_root]
    exact Ev.of_eq rfl

theorem resolveAlg_root (s : EvalState) : EvF cap (.resolveAlg (.resolve "F") rootCtx) s (.ok FW) s :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.resolveAlg (.resolve "F") rootCtx) =
      ((evalFuel j) (.lookupLexicalProperty progW "F" rootCtx) >>= fun r => pure r.alg) := rfl
    rw [e]
    exact Ev.bind ((lookup_root s).ev j hj) (Ev.pure _ _)

theorem callee_root (s : EvalState) : EvF cap (.resolveCalleeAlg (.resolve "F") rootCtx) s (.ok FW) s :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.resolveCalleeAlg (.resolve "F") rootCtx) =
      (evalFuel j) (.resolveAlg (.resolve "F") rootCtx) := rfl
    rw [e]
    exact (resolveAlg_root s).ev j hj

theorem supplied_root (s t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalNeedUserSupply FW [0] rootCtx []) s (.ok r) t) :
    EvF cap (.evalSuppliedCallCounted (.written (.resolve "F") rootCtx) FW [(0, some (.num 1))] rootCtx [] "F") s (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalSuppliedCallCounted (.written (.resolve "F") rootCtx) FW [(0, some (.num 1))]
        rootCtx [] "F") = (evalFuel j) (.evalNeedUserSupply FW [0] rootCtx []) := rfl
    rw [e]
    exact h.ev j hj

theorem formRoot (spread : NeedSupply.SpreadEval) (s : EvalState) :
    (NeedSupply.form spread rootCtx [] [.num 1]).runState s =
      (.ok [(s.needs.size, some (.num 1))], pushCell s (.expression (.num 1) rootCtx [])) := by
  simp [NeedSupply.form, NeedSupply.slot, supplyNeed, allocate_run, pushCell, EvalM.bind_runState]

theorem resolved_root (t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalSuppliedCallCounted (.written (.resolve "F") rootCtx) FW [(0, some (.num 1))] rootCtx [] "F")
      (pushCell EvalState.empty (.expression (.num 1) rootCtx [])) (.ok r) t) :
    EvF cap (.evalResolvedCallCounted FW [.num 1] rootCtx [] "F" (.written (.resolve "F") rootCtx)) EvalState.empty
      (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalResolvedCallCounted FW [.num 1] rootCtx [] "F" (.written (.resolve "F") rootCtx)) =
      (do let cells <- NeedSupply.form (evalFuel j).evalSupplySpread rootCtx [] [.num 1]
          (evalFuel j).evalSuppliedCallCounted (.written (.resolve "F") rootCtx) FW cells rootCtx [] "F") := rfl
    rw [e]
    exact Ev.bind (Ev.of_eq (formRoot _ EvalState.empty)) (h.ev j hj)

theorem callExpr_root (t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalResolvedCallCounted FW [.num 1] rootCtx [] "F" (.written (.resolve "F") rootCtx)) EvalState.empty
      (.ok r) t) :
    EvF cap (.evalCallCountedExpr (.resolve "F") [.num 1] rootCtx []) EvalState.empty (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalCallCountedExpr (.resolve "F") [.num 1] rootCtx []) =
      (do let callee <- withCtx (CtxMsg.call (.resolve "F")) ((evalFuel j).resolveCalleeAlg (.resolve "F") rootCtx)
          withCtx (CtxMsg.call (.resolve "F")) ((evalFuel j).evalResolvedCallCounted callee [.num 1] rootCtx []
            (openExprName (.resolve "F")) (.written (.resolve "F") rootCtx))) := rfl
    rw [e, show openExprName (.resolve "F") = "F" by simp [openExprName]]
    exact Ev.bind (Ev.withCtx ((callee_root _).ev j hj)) (Ev.withCtx (h.ev j hj))

theorem counted_root (t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalCallCountedExpr (.resolve "F") [.num 1] rootCtx []) EvalState.empty (.ok r) t) :
    EvF cap (.evalCounted callF1 rootCtx []) EvalState.empty (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalCounted callF1 rootCtx []) =
      (evalFuel j) (.evalCallCountedExpr (.resolve "F") [.num 1] rootCtx []) := rfl
    rw [e]
    exact h.ev j hj


theorem rows_root (t : EvalState) (v : Result)
    (h : EvF cap (.evalCounted callF1 rootCtx []) EvalState.empty (.ok (v, 1)) t) :
    EvF cap (.evalOutputRowsPreparedCore [callF1] rootCtx []) EvalState.empty
      (.ok { counted := (v, 1), outputSlots := [v] }) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalOutputRowsPreparedCore [callF1] rootCtx []) =
      EvalBody.evalOutputRowsPreparedCore (evalFuel j) [callF1] rootCtx [] := rfl
    rw [e]
    unfold EvalBody.evalOutputRowsPreparedCore
    rw [EvalBody.evalOutputRowsPreparedCore.collect.eq_2]
    refine Ev.bind (Ev.withNested (h.ev j hj)) ?_
    simp only [callF1]
    rw [EvalBody.evalOutputRowsPreparedCore.collect.eq_1]
    exact Ev.pure _ _

/-- The root context: the prelude alone. -/
def topCtx : EvalCtx := { callStack := [preludeAlg] }

theorem prepared_root (t : EvalState) (out : PreparedAlgorithmOutput)
    (h : EvF cap (.evalOutputRowsPreparedCore [callF1] rootCtx []) EvalState.empty (.ok out) t) :
    EvF cap (.evalAlgOutputPreparedCore progW topCtx []) EvalState.empty (.ok out) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalAlgOutputPreparedCore progW topCtx []) =
      (do let pushedCtx ← enterAlgorithmBody progW topCtx []
          (evalFuel j).evalOutputRowsPreparedCore [callF1] pushedCtx []) := rfl
    rw [e]
    exact Ev.bind (Ev.of_eq rfl) (h.ev j hj)

theorem countedCore_root (t : EvalState) (out : PreparedAlgorithmOutput)
    (h : EvF cap (.evalAlgOutputPreparedCore progW topCtx []) EvalState.empty (.ok out) t) :
    EvF cap (.evalAlgOutputCountedCore progW topCtx []) EvalState.empty (.ok out.counted) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalAlgOutputCountedCore progW topCtx []) =
      EvalBody.evalAlgOutputCountedCore (evalFuel j) progW topCtx [] := rfl
    rw [e]
    exact Ev.bind (h.ev j hj) (Ev.pure _ _)

theorem zeroArg_root (t : EvalState) (r : CountedResult)
    (h : EvF cap (.evalAlgOutputCountedCore progW topCtx []) EvalState.empty (.ok r) t) :
    EvF cap (.evalZeroArgumentDemandOutputCounted progW topCtx []) EvalState.empty (.ok r) t :=
  EvF.of_body fun j hj => by
    have e : evalStep (evalFuel j) (.evalZeroArgumentDemandOutputCounted progW topCtx []) =
      (evalFuel j) (.evalAlgOutputCountedCore progW topCtx []) := rfl
    rw [e]
    exact h.ev j hj


/-! ## 18. The whole read of `F(1)` -/

/-- The heap after the root call `F(1)` formed its supply: the written `1`. -/
def rootSupplied : EvalState := pushCell EvalState.empty (.expression (.num 1) rootCtx [])

def Inc {α : Type} (m : EvalM α) (s : EvalState) : Prop := (m.runState s).1 = .incomplete
theorem Inc.bind_left {α β : Type} {m : EvalM α} {f : α → EvalM β} {s : EvalState} (h : Inc m s) :
    Inc (m >>= f) s := by
  unfold Inc at *
  rw [EvalM.bind_runState]
  revert h
  rcases m.runState s with ⟨o, u⟩
  intro h
  simp only at h
  subst h
  rfl

theorem Inc.evalAttempt {α : Type} {m : EvalM α} {s : EvalState} (h : Inc m s) : Inc (KatLang.evalAttempt m) s := by
  unfold Inc at *
  rcases hr : m.runState s with ⟨o, u⟩
  rw [hr] at h
  simp only at h
  subst h
  rw [evalAttempt_runState_of_incomplete m s u hr]

theorem Inc.withNested {α : Type} {m : EvalM α} {s : EvalState} (h : Inc m s) :
    Inc (withNestedMissingOutput m) s := by
  unfold withNestedMissingOutput
  exact Inc.bind_left (Inc.evalAttempt h)

theorem inc_succ {c : EvalCall} {s : EvalState} {k : Nat} (h : Inc (evalStep (evalFuel k) c) s) :
    Inc (evalFuel (k + 1) c) s := by
  unfold Inc
  rw [evalFuel_succ, normalize_of_incomplete _ s h]


theorem root_output (limit : Nat) (v : Result) :
    EvF limit (.evalZeroArgumentDemandOutputCounted progW topCtx []) EvalState.empty
      (.ok (.listValue [v], 1)) rootSupplied :=
  zeroArg_root _ _ (countedCore_root _ _ (prepared_root _ _ (rows_root _ _ (counted_root _ _ (callExpr_root _ _
    (resolved_root _ _ (supplied_root _ _ _
      (fCall limit rootCtx 0 rootSupplied { suspension := .expression (.num 1) rootCtx [] }
        rfl (by decide) rfl ⟨rfl, .inr ⟨_, rfl⟩⟩ v))))))))

/-- Every finite approximation of the identified program is incomplete. -/
theorem wholeRead_incomplete (fuel : Nat) :
    ((evalFuel fuel (.evalRunValue ((identifyPropertyExpr witnessProgram).run' 0) topCtx [])).runState
      EvalState.empty).1 = .incomplete := by
  rw [identified]
  show Inc (evalFuel fuel (.evalRunValue (.algorithmExpr progA) topCtx [])) EvalState.empty
  cases fuel with
  | zero => rfl
  | succ k =>
    refine inc_succ ?_
    have e : evalStep (evalFuel k) (.evalRunValue (.algorithmExpr progA) topCtx []) =
      ((evalFuel k) (.evalZeroArgumentDemandOutputCounted progW topCtx []) >>= fun out => pure out.fst) := by
      show EvalBody.evalRunValue (evalFuel k) (.algorithmExpr progA) topCtx [] = _
      unfold EvalBody.evalRunValue
      dsimp only
      rw [show wireToCaller topCtx progA = progW from wired_prog]
      rfl
    rw [e]
    apply Inc.bind_left
    exact congrArg Prod.fst (disjoint (root_output k (.atom 0)) (root_output k (.atom 1)) (by intro h; cases h))

/-! ## 19. The observation `CoreTests/LazyCollections.lean` makes, and production -/

/-- The observation used in the finite guard is definitionally the core call of
    `wholeRead_incomplete`, including the identified program and initial state. -/
theorem fuelValue_F1_incomplete (fuel : Nat) :
    KatLangTests.LazyCollections.recursiveMapWholeReadAt fuel = .incomplete :=
  wholeRead_incomplete fuel

/-- **PRODUCTION DOES NOT COMPLETE.** The production evaluator at the same call (`evalUnbounded`, the
    fuel search over the same core) never completes from the empty state: by the production bridge a
    completed production outcome is a completed core outcome at some fuel, and there is none. -/
theorem wholeRead_production_incomplete :
    ¬ ProductionCompletes (evalUnbounded (.evalRunValue ((identifyPropertyExpr witnessProgram).run' 0) topCtx []))
      EvalState.empty := by
  intro hc
  obtain ⟨m, _, hm⟩ := (production_completes_iff _ EvalState.empty _).1 ⟨rfl, hc⟩
  exact hm (evalFuel_incomplete_normal m _ _ (wholeRead_incomplete m))

/-- info: 'KatLang.RecursiveMapWholeRead.wholeRead_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.RecursiveMapWholeRead.wholeRead_incomplete

/-- info: 'KatLang.RecursiveMapWholeRead.fuelValue_F1_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.RecursiveMapWholeRead.fuelValue_F1_incomplete

/-- info: 'KatLang.RecursiveMapWholeRead.wholeRead_production_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.RecursiveMapWholeRead.wholeRead_production_incomplete

end KatLang.RecursiveMapWholeRead
