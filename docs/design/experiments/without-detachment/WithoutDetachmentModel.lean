import KatLang

/-!
# Evaluation without detachment: an executable model (December 2026)

AN EXECUTABLE MODEL of the candidate rule the owner asked to compare on 2026-12-11 ("reconsider detached
evaluation, model first"): EXPOSURE IS STATIC. It decides who may read a member (accessibility) and how long its
value lives (the cache key); a computation reads what it lexically reaches, whoever demands it first. There is no
detached evaluation (`EvalCtx.detach`), no detached owner set or watermark, and no reuse judgment of retained cells
(ledger R-1). The comparison, its witnesses and its verdicts are in
`docs/design/evaluation-without-detachment-model-2026-12.md`; the replay that runs this model is
`docs/design/experiments/without-detachment/`.

This module is NOT the production evaluator, and it states no theorem (the owner stopped extending the proof chain).
It was written against `main` @ `a9710c6e`, and the column "Live body" below describes that evaluator. Since the owner
decision of 2026-12-12 (option B with B1 (ii)) the production evaluator runs these four arms as `Variant.freshContext`
does, apart from its inert bookkeeping: `EvalCtx.enterExportedCalculation` is that entry, no reader is judged
(`judgeRetainedCellReuse` has no caller) and no context is detached (`EvalCtx.detach` has no caller). The laws of
detachment, `RetainedCellReuse.lean` and `CellInputsErasure.lean` are retired (ledger § Retired frozen claims,
2026-12-13); the model and its replay are the evidence the decision rests on.

## What the model is

The live evaluator is open-recursive (`EvalCall`, `EvalRec`, `evalStep`). The model is `withoutStep`: the live
`evalStep` with FOUR arms replaced, every other arm delegated unchanged, under the same fuel search (`modelFuel`,
`modelSearch`, `modelOp`) and the same run boundary (`modelRunCountedM`). The live evaluator enters detachment through
the exported branch of `EvalBody.evalZeroArgPropertyAccessCounted` and the exported branch
of `aliasCellContext`, which `aliasBindingCell` reaches from three arms — so these four arms are all the
detachment there is:

| Arm | Live body | Model body |
| --- | --- | --- |
| `evalZeroArgPropertyAccessCounted` | an exported request over `ctx.detach`, no values, `servingDetached`; a local-only read refused when keyed on a detached activation (`localOnlyReadRefused`) and noted (`noteLocalOnlyRead`) | the publication law (`zeroArgPropertyPublication`, unchanged) over the READER's context and values (`Variant.none`), the reader's context with empty tiers (`Variant.tiersOnly`), or that context in a fresh binding context (`Variant.freshContext`); no refusal, no note |
| `aliasValue` | `reuseRetainedCell` over `aliasBindingCell` | the VALUE demand of `modelAliasBindingCell` |
| `resolveAliasChase` | the runtime step `runtimeAliasStepWith` (a judged reuse) | the same chase over `modelRuntimeAliasStep`: the cell's CALLABLE projection, unjudged |
| `aliasOriginBinding?` | `aliasBindingCell` | `modelAliasBindingCell` |

`modelAliasBindingCell` is `aliasBindingCell` with the row of an exported alias supplied in the USING context
(`Variant.none`; the tiers cleared under `Variant.tiersOnly`, and the binding context fresh as well under
`Variant.freshContext`) instead of the detached one, a local-only alias's row in
the using context (`EvalCtx.reattach` is the identity when nothing is detached), and NO input record
(`recordCellInputs`, `EvalCtx.inputRecord`): the key (`aliasBindingCellKey`) and the first-wins table are unchanged.
Because the model never detaches a context, `EvalCtx.isDetached` is false everywhere, so the live read sites that
refuse a detached input (`capturedParameter`, `memberAccessible?`, the open-step admissions) never refuse, and because
it never opens an input record, every live R-1 note (`noteCellInput`, `noteMemberAccess`, `noteOpenAdmission`,
`noteOpenAccess`) writes nothing and every live reuse judgment (`reuseRetainedCell`, kept in the delegated value-view
demand of `evalNeedUserSupplyOutput`) admits the reader and runs the channel itself.

## The three variants

* `Variant.none` — THE CANDIDATE RULE as the C# test seam runs it (`DetachedEvaluationTestSeam` with detachment and the
  retained-cell judgment off): an exported calculation runs in its reader's context with the reader's values, exactly
  as a local-only one does.
* `Variant.tiersOnly` — the NARROWER CHANGE the replay's counterexample suggests: an exported calculation starts with
  no inherited need cell and no value (the `needEnv := []` half of `EvalCtx.detach`, and the empty value environment
  beside it), and nothing else of detachment. Its binding context is the reader's, as under `EvalCtx.detach`, so the
  keys it computes are unchanged.
* `Variant.freshContext` — owner decision B1 (ii) of 2026-12-12, measured on 2026-12-13: an exported calculation
  INHERITS NOTHING FROM ITS READER — no need cell, no value and no binding context. It is `tiersOnly` whose entry is
  also a binding boundary that binds nothing (`needBindingContext` over the empty tier and no binding, which mints the
  next `EvalState.nextBindingContext` exactly as `EvalCtx.bindParameters` does at every call). The identity it replaces
  is `EvalCtx.bindingContext`, the one component of a context a key can read from the reader: the access-context
  fallback of a local-only key on a declaring chain with no activated level (`propertyKeyBindingContext`, so both
  `zeroArgPropertyCacheKey` and `aliasCellBindingContext`), the context a property-style read of a parameterless or
  collecting-only owner inherits on such a chain (`EvalBody.evalPropertyDemandCounted`), and the context an activation
  recorded below the entry carries (`recordParameterActivation`). A key computed inside the entry can therefore never
  name the reader's context. C#: the scratch seam's `fresh` mode, where `Evaluator.DetachedEvaluation` returns the
  context whose need tier is a freshly minted empty one (`MintNeedBindingContext` over no binding and no inherited
  tier, a `BoundNeedEnv`, which IS the binding-context identity even when empty: `Evaluator.BindingContextIdentity`).
-/

namespace KatLang.WithoutDetachmentModel

/-- Which part of detachment an exported calculation keeps: nothing (`none`), its empty inherited tiers
    (`tiersOnly`), or its empty inherited tiers in a fresh binding context (`freshContext`, B1 (ii)). -/
inductive Variant where
  | none
  | tiersOnly
  | freshContext
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The context and values an EXPORTED calculation runs in, from its reader's: the reader's own (`none`), the
    reader's context with no inherited need cell and no value (`tiersOnly`), or that context entered as a binding
    boundary that binds nothing, so its binding context is a fresh one (`freshContext`: `needBindingContext` over the
    empty tier, which is `EvalCtx.bindParameters []` there). Never a watermark, never an owner. Only `freshContext`
    changes the state (the minted `nextBindingContext`). -/
def exportedEntry (variant : Variant) (ctx : EvalCtx) (env : ValEnv) : EvalM (EvalCtx × ValEnv) :=
  match variant with
  | .none => pure (ctx, env)
  | .tiersOnly => pure ({ ctx with needEnv := [] }, [])
  | .freshContext => do
      let fresh <- needBindingContext { ctx with needEnv := [] } []
      pure (fresh, [])

/-! ## Alias cells -/

/-- THE MODEL'S BINDING CELL (`aliasBindingCell` without detachment and without R-1): a parameter row is the
    parameter's own cell; any other row is looked up under the unchanged key (`aliasBindingCellKey`, read in the
    using context before any entry) and, on a miss, supplied in the alias's entered body context — the using
    context, entered as `exportedEntry` for an exported alias (its tiers cleared under `Variant.tiersOnly`, and in a
    fresh binding context under `Variant.freshContext`) — with no values and no input record. -/
def modelAliasBindingCell (variant : Variant) (wired : Algorithm) (target : Expr) (ctx : EvalCtx) : EvalM Nat :=
  match target with
  | .param _ => supplyNeed target (ctx.push wired) []
  | _ => do
    let state ← get
    let key := aliasBindingCellKey wired ctx state
    match lookupAliasCell key state.aliasCells with
    | some address => pure address
    | none =>
      let rowCtx ← if aliasCellIsExported wired then (·.1) <$> exportedEntry variant ctx [] else pure ctx
      let declaringCtx ← enterAlgorithmBody wired rowCtx []
      let address ← supplyNeed target declaringCtx []
      modify fun s => { s with aliasCells := (key, address) :: s.aliasCells }
      pure address

/-- The bare read of a runtime-target alias (`EvalBody.aliasValue`): its binding cell's VALUE, unjudged. -/
def modelAliasValue (variant : Variant) (rec : EvalRec) (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    EvalM CountedResult := do
  match wired with
  | .alias _ _ _ target _ _ =>
      match target with
      | .param _ => rec.evalCounted target (ctx.push wired) env
      | _ => do
          let cell <- modelAliasBindingCell variant wired target ctx
          rec.demandNeedRecursive cell
  | other => rec.evalZeroArgumentDemandOutputCounted other ctx env

/-- One runtime step of an alias chase (`runtimeAliasStepWith`): the cell's CALLABLE projection, unjudged. -/
def modelRuntimeAliasStep (variant : Variant) (rec : EvalRec) (owner : Algorithm) (target : Expr) (ctx : EvalCtx) :
    EvalM RuntimeAliasStep := do
  let cell ← modelAliasBindingCell variant owner target ctx
  match ← rec.projectNeedCallable cell with
  | none => pure .terminal
  | some identity => pure (.continue identity)

/-- `EvalBody.resolveAliasChase` with the model's runtime step; every other line is the live chase. -/
def modelResolveAliasChase (variant : Variant) (rec : EvalRec) (followCarriers projectRuntime : Bool) (a : Algorithm)
    (ctx : EvalCtx) (visited : List AliasChaseKey) (last : Option (Algorithm × PropDef)) : EvalM AliasChaseEnd :=
  match a with
  | .alias _ _ _ target _ reference =>
      if !followCarriers && !reference then pure (.identity a last)
      else do
        let key := aliasChaseKey a
        if visited.contains key then
          .error (Error.illegalInEval aliasCycleMessage)
        else if (<- rec.aliasStepIsRuntime a target ctx (aliasStructureContext followCarriers key visited)) then
          if !projectRuntime then pure (.runtime a)
          else
            match <- modelRuntimeAliasStep variant rec a target ctx with
            | .terminal => pure (.valueView a)
            | .continue identity => rec.resolveAliasChase followCarriers projectRuntime identity ctx (key :: visited) none
        else do
          let staticStructure : Algorithm → EvalCtx → EvalM (Option Algorithm) := fun receiver stepCtx => do
            match <- rec.resolveAliasChase false false receiver stepCtx (aliasStructureContext followCarriers key visited) none with
            | .identity found _ => pure (some found)
            | _ => pure none
          let next <- resolveAliasStepWith staticStructure a target ctx
          rec.resolveAliasChase followCarriers projectRuntime next.alg ctx (key :: visited) (some (next.owner, next.binding))
  | other => pure (.identity other last)

/-- `EvalBody.aliasOriginBinding?` over the model's binding cell; every other line is the live definition. -/
def modelAliasOriginBinding? (variant : Variant) (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) :
    EvalM (Option (Algorithm × PropDef)) := do
  match <- evalAttempt (rec.resolveAliasValueTarget a ctx) with
  | .ok (.binding owner binding _ _) => pure (some (owner, binding))
  | .ok (.runtime alias _) =>
      match alias with
      | .alias _ _ _ target _ _ =>
          let cell <- modelAliasBindingCell variant alias target ctx
          match ((← get).needs[cell]?).map NeedCell.suspension with
          | some (.expression source caller _) =>
              match linkEdge? source with
              | some (receiver, _) =>
                  if <- rec.algorithmIntrinsicRoute receiver caller then
                    match <- evalAttempt (NeedLink.decodeCallee rec.planRoute.classify rec.demandNeedRecursive cell) with
                    | .ok callee => EvalBody.cellCalleeBinding? rec callee
                    | .error _ => pure none
                  else EvalBody.cellCalleeBinding? rec cell
              | none => EvalBody.cellCalleeBinding? rec cell
          | _ => EvalBody.cellCalleeBinding? rec cell
      | _ => pure none
  | _ => pure none

/-! ## Property entries -/

/-- THE ZERO-ARGUMENT PROPERTY ACCESS without detachment: the live publication law (`zeroArgPropertyPublication`:
    the same key, Q-37, CACHE-PUB-1) over the reader's context and values for a local-only binding, and over
    `exportedEntry` for an exported one. Nothing is refused here and nothing is noted: no context of a model run is
    detached, and no input record exists. -/
def modelPropertyAccess (variant : Variant) (rec : EvalRec) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) : EvalM CountedResult :=
  if binding.exposure.isExported then do
    let entry ← exportedEntry variant ctx env
    EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm entry.1 entry.2 request
  else
    EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env request

/-! ## The model evaluator -/

/-- THE MODEL STEP: the four replaced arms, every other arm the live `evalStep`. -/
def withoutStep (variant : Variant) (rec : EvalRec) : EvalRec := fun c =>
  match c with
  | .aliasValue wired ctx env => modelAliasValue variant rec wired ctx env
  | .resolveAliasChase followCarriers projectRuntime a ctx visited last =>
      modelResolveAliasChase variant rec followCarriers projectRuntime a ctx visited last
  | .aliasOriginBinding? a ctx => modelAliasOriginBinding? variant rec a ctx
  | .evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request =>
      modelPropertyAccess variant rec accessKind owner binding resolvedAlgorithm ctx env request
  | other => evalStep rec other

/-- The model at fuel `n` (`evalFuel` over `withoutStep`). -/
def modelFuel (variant : Variant) : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | .succ n => fun c => (withoutStep variant (modelFuel variant n) c).normalizeIncomplete

/-- The model's fuel search (`searchFuel` over `modelFuel`). -/
def modelSearch (variant : Variant) (c : EvalCall) (s : EvalState) (fuel : Nat) :
    Option (Except Error c.Ret × EvalState) :=
  match (modelFuel variant fuel c).runState s with
  | (.error .fuelExhausted, _) => modelSearch variant c s (2 * fuel + 1)
  | r => some r
partial_fixpoint

/-- The model at one call (`evalUnbounded` over `modelSearch`). -/
def modelOp (variant : Variant) (c : EvalCall) : EvalM c.Ret :=
  ⟨fun s => (modelSearch variant c s initialFuel).getD (.error .fuelExhausted, s)⟩

/-- The counted run of the differential corpora (`runCountedM` of `CoreTests/HostParentDifferential.lean`) over the
    model: the same admission prefix, root wiring, missing-root-input rule, materialization and run boundary. -/
def modelRunCountedM (variant : Variant) (e : Expr) (rootRows : RootRowInputs := []) : EvalM CountedResult :=
  withAdmittedProgram e fun e => do
    let ctx : EvalCtx := { callStack := [preludeAlg] }
    let counted <- match e with
      | .algorithmExpr a =>
          let wired := wireToCaller ctx a
          if Algorithm.acceptsZeroSuppliedArguments wired then
            modelOp variant (.evalZeroArgumentDemandOutputCounted wired ctx [])
          else
            missingRootInputsWith (fun root => modelOp variant (.evalAlgOutputCountedCore root ctx [])) wired rootRows
      | _ => modelOp variant (.evalCounted e ctx [])
    let value <- materializeVia (fun a => modelOp variant (.demandNeedRecursive a)) counted.fst
    let _ <- exportRunValue value
    pure (value, counted.snd)

/-- One model run from the empty state: its outcome and final state. -/
def modelRunCountedWithState (variant : Variant) (e : Expr) (rootRows : RootRowInputs := []) :
    Except Error CountedResult × EvalState :=
  (modelRunCountedM variant e rootRows).runState EvalState.empty

/-! ## Retention observations -/

/-- What a final state retains for the rule: lexical activations, alias binding cells, property entries and the R-1
    input records with their recorded reads, readers and forwards (always none under the model). -/
structure Retention where
  activations : Nat
  aliasCells : Nat
  propertyEntries : Nat
  r1Records : Nat
  r1Items : Nat
  deriving Repr, BEq

def retention (s : EvalState) : Retention :=
  { activations := s.lexicalActivations.size, aliasCells := s.aliasCells.length,
    propertyEntries := s.zeroArgPropertyCache.length, r1Records := s.cellInputs.records.length,
    r1Items := s.cellInputs.records.foldl (fun n (_, r) => n + r.reads.length + r.readers.length + r.forwards.length) 0 }

end KatLang.WithoutDetachmentModel
