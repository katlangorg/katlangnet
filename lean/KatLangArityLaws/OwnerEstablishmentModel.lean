import KatLang

/-!
# The owner establishment model (C1-c2, December 2026)

AN EXECUTABLE MODEL of the rule the owner chose as DIRECTION on 2026-12-10 (Option C1-c2 of
`docs/design/rule-consolidation-review-2026-12.md`, §4.3 to §4.5): a RETAINED BINDING — a runtime-alias
binding cell (ledger E-20) or a zero-argument property entry — is ESTABLISHED lazily under ITS OWN OWNER
and that owner's detachment, whoever demands it first, and is REUSED by binding identity. It needs no record
of the reads its computation made. The rule, the witnesses run through this model and their classification
are in `docs/design/detached-reuse-owner-establishment-model-2026-12.md`.

This module is NOT the production evaluator, and it states no theorem. The column "Live body" below describes the
evaluator it was compared with. The owner did not adopt this rule: the decision of 2026-12-12 (option B with B1 (ii))
replaced the open C1-c2 questions, deleted R-1 and detachment, and has an exported calculation inherit nothing from
its reader (`WithoutDetachmentModel.lean`, `Variant.freshContext`). The laws of `RetainedCellReuse.lean` and
`CellInputsErasure.lean` are retired (ledger § Retired frozen claims, 2026-12-13).

## What the model is

The live evaluator is open-recursive (`EvalCall`, `EvalRec`, `evalStep`). The model is `ownerStep`: the live
`evalStep` with FIVE arms replaced, every other arm delegated unchanged, under the same fuel search
(`modelFuel`, `modelSearch`, `modelOp`) and the same public entry (`modelRunResultM`, `modelRunCountedM`).

| Arm | Live body | Model body |
| --- | --- | --- |
| `aliasValue` | `reuseRetainedCell` over `aliasBindingCell` | `refuseAliasRead`, `modelAliasBindingCell`, the VALUE demand governed by the binding (`governWith`) |
| `resolveAliasChase` | the runtime step `runtimeAliasStepWith` (a reuse) | `modelRuntimeAliasStep`: the same, without the reuse judgment |
| `aliasOriginBinding?` | `aliasBindingCell` | `modelAliasBindingCell` |
| `evalNeedUserSupply` | a value view's reuse (`reuseRetainedCell`) | `refuseAliasRead` and the governed VALUE demand |
| `evalZeroArgPropertyAccessCounted` | the reader's context, detached for an exported binding, served (`servingDetached`) | a READ is calculated in the owner's context (`establishmentContext`); an explicit invocation keeps today's context |

What the model does NOT call, so what an implementation of the rule removes: `CellInputs` records of reads
(`recordCellInputs`, `aliasBindingCellRecorded`), the reuse judgment (`judgeRetainedCellReuse`,
`CellRecords.admit`, `CellInputs.dependsFor`), the reader admissions and forwards (`CellInputs.admit`,
`noteCellInputsAt`'s forwarding), `aliasCellContext`'s `EvalCtx.reattach`, and the two reuse refusal payloads
(`aliasReuseRefusal`). What it KEEPS, changed: the read-site notes (`noteCellInput`, `noteMemberAccess`,
`noteOpenAdmission`, `noteLocalOnlyRead`) become ONE check against the governing evaluation's served set
(below), with no record.

## The rule as the model states it

* OWNER. An exported binding's owner is its OWNING INVOCATION (`owningInvocationActivation?`, the activation
  behind `propertyOwnerInvocation`), or the run when no call owns its declaring chain. A local-only binding's
  owner is the invocation that minted its declaring binding context (`propertyOwnerBindingContext`), the run
  for the root context, and — when no invocation minted it — the nearest activation of the chain
  (`OwnerSource`).
* THE OWNER'S DETACHMENT is the detachment in force where the owner's body was ENTERED: the detachment fields
  of the context its body was entered in, together with the served set of the evaluation that demanded the
  entry (`noteFirstSight`, `entryOf?`). The run's is nothing detached.
* ESTABLISHMENT. A binding is established at its first demand, whoever the reader, with its owner's need and value tiers, binding context
  and entry detachment (`establishmentContext`) and, for an exported binding,
  detached from its own enclosing calls as today (`EvalCtx.detach`). The key, the publication law and the
  lifetime are unchanged (`aliasBindingCellKey`, `zeroArgPropertyPublication`).
* GOVERNANCE. Every evaluation runs under a SERVED SET: the activations whose inputs it may not take, read by
  every input read through an activation (`governWith`). A binding's own computation — a property's
  calculation, an alias cell's VALUE and CALLABLE channels — is governed by the binding (its establishment
  context's detached owners), whatever evaluation demanded it. Every other demand keeps the served set of the
  evaluation that makes it: a lazy position forced later, a held plan executed later, a returned callable
  called later.
* REFUSALS AT THE READ (E-22, RES-08, PROP-08). A read through an activation detached in the reading context
  or in its served set is refused where it happens, with that read's own refusal: a captured parameter
  (`unknownName`), a local-only member (`localOnlyProperty`), an `open` step. A read of a LOCAL-ONLY binding
  is refused before anything is established or reused (`refuseAliasRead` for an alias cell, the read arm of
  `modelPropertyAccess` for a property) when an activation it checks is detached here or served: under
  `Policy.literal` the activation keying it (today's `localOnlyReadRefused`, now also for alias cells and the
  served set), under `Policy.requiredOwners` also every activation it requires (the report's clause 6(c)).
* FIRST DEMANDS THAT ARE NOT BINDINGS stay as they are: a lazy position is computed once, under the evaluation
  that forces it first, and a held plan's classified route is retained, so a later demand takes either
  without a read.

## Storage

The model keeps its state in the one field the live evaluator leaves unused when no R-1 record is ever made,
`EvalState.cellInputs`: `serving` holds the served set; `records` holds a marker record at `servedAddress`
(whose watermark and readers are the served set, so that the live read-site notes refuse exactly a read
through a served activation, `CellRecords.lateRefused`), the first-sight frontier at `frontierAddress`, and one
ENTRY per lexical activation (its entry detachment) at address `id + 2`. Contexts of a model run are
marked with `servedAddress` (`EvalCtx.inputRecord`). The delegated notes can write the marker's scratch `reads` for deduplication within a step. Admission uses only the
served activations. Each evaluator step discards these scratch writes at entry and exit, including on failure. An implementation keeps the entry
detachment on the activation itself and the served set on the evaluation; it needs neither marker.
-/

namespace KatLang.OwnerEstablishmentModel

/-! ## Storage -/

/-- The DETACHMENT FIELDS of a context (`EvalCtx.detachedBefore`, `outerDetached`, `detachedOwners`). -/
structure Detachment where
  before : Nat := 0
  outer : List Nat := []
  owners : List Nat := []
  deriving Repr, BEq, Inhabited

def Detachment.of (ctx : EvalCtx) : Detachment :=
  { before := ctx.detachedBefore, outer := ctx.outerDetached, owners := ctx.detachedOwners }

/-- `ctx` with its detachment fields replaced by `d`; every other field is `ctx`'s. -/
def Detachment.install (d : Detachment) (ctx : EvalCtx) : EvalCtx :=
  { ctx with detachedBefore := d.before, outerDetached := d.outer, detachedOwners := d.owners }

/-- The two markers are disjoint from activation entries, which use address `id + 2`. -/
def servedAddress : Nat := 0

/-- The address of the first-sight frontier record. -/
def frontierAddress : Nat := 1

def entryText : String := "owner-establishment model: activation entry"
def entryMark : Error := .illegalInEval entryText

/-- Whether a record of the list is an activation ENTRY. -/
def isEntry (r : CellInputs) : Bool :=
  match r.refusal with
  | .illegalInEval message => message == entryText
  | _ => false
def servedMark : Error := .illegalInEval "owner-establishment model: served set"
def frontierMark : Error := .illegalInEval "owner-establishment model: first-sight frontier"

/-- The marker record of the served set `served`: a note through activation `a` on it is refused exactly when
    `a` is served (`CellRecords.lateRefused`: served, below the watermark, among the readers). An empty served
    set gives watermark `0`, so the live notes then write nothing. -/
def markerRecord (served : List Nat) : CellInputs :=
  { watermark := if served.isEmpty then 0 else served.foldl max 0 + 1, refusal := servedMark, readers := served }

def frontierRecord (frontier : Nat) : CellInputs :=
  { watermark := frontier, refusal := frontierMark }

/-- Replaces the record at `address`, which the model keeps among the first records of the list. -/
def replaceRecord (address : Nat) (record : CellInputs) : List (Nat × CellInputs) → List (Nat × CellInputs)
  | [] => [(address, record)]
  | (a, old) :: rest => if a == address then (a, record) :: rest else (a, old) :: replaceRecord address record rest

/-- The model's state at the start of a run: no served activation, no entry. -/
def initialState : EvalState :=
  { EvalState.empty with
    cellInputs := { records := [(servedAddress, markerRecord []), (frontierAddress, frontierRecord 0)] } }

/-- A context marked for the served-set check (`EvalCtx.inputRecord`). -/
def marked (ctx : EvalCtx) : EvalCtx := { ctx with inputRecord := some servedAddress }

/-- The recorded ENTRY of activation `id`: the detachment in force where its body was entered. -/
def entryOf? (s : EvalState) (id : Nat) : Option Detachment :=
  (cellInputsAt? (id + 2) s.cellInputs.records).bind fun r =>
    if isEntry r then some { before := r.watermark, outer := r.forwards, owners := r.readers } else none

def frontierOf (s : EvalState) : Nat :=
  ((cellInputsAt? frontierAddress s.cellInputs.records).map (·.watermark)).getD 0

def addEntry (id : Nat) (d : Detachment) (s : EvalState) : EvalState :=
  let entry : CellInputs := { watermark := d.before, refusal := entryMark, readers := d.owners, forwards := d.outer }
  let records := match s.cellInputs.records with
    | m :: f :: rest => m :: f :: (id + 2, entry) :: rest
    | other => (id + 2, entry) :: other
  { s with cellInputs := { s.cellInputs with records := records } }

def setFrontier (frontier : Nat) (s : EvalState) : EvalState :=
  { s with cellInputs := { s.cellInputs with
      records := replaceRecord frontierAddress (frontierRecord frontier) s.cellInputs.records } }

/-! ## The served set -/

/-- `ctx` with every activation of `served` detached as well: what a read in `ctx` may take while an
    evaluation that serves `served` demands it. -/
def augment (served : List Nat) (ctx : EvalCtx) : EvalCtx :=
  let missing := served.filter fun id => !ctx.isDetached id
  if missing.isEmpty then ctx
  else { ctx with
    detachedBefore := max ctx.detachedBefore (missing.foldl max 0 + 1),
    detachedOwners := missing ++ ctx.detachedOwners }

def servedNow : EvalM (List Nat) := do
  pure (← get).cellInputs.serving

def setServed (served : List Nat) : EvalM Unit :=
  modify fun s => { s with cellInputs :=
    { serving := served, records := replaceRecord servedAddress (markerRecord served) s.cellInputs.records } }

/-- `m` GOVERNED by the served set `served`: installed for `m` and restored when it completes, whatever its
    outcome. -/
def governWith {α : Type} (served : List Nat) (m : EvalM α) : EvalM α := do
  let outer ← servedNow
  if served == outer then m
  else do
    setServed served
    let outcome ← evalAttempt m
    setServed outer
    match outcome with
    | .ok value => pure value
    | .error err => throw err

def union (a b : List Nat) : List Nat := a ++ b.filter fun id => !a.contains id

/-! ## Clause 6(c): the read of a local-only binding -/

/-- The model's two statements of CLAUSE 6(c) of the rule (the report, §1.2), the refusal of a read of a
    LOCAL-ONLY binding (a property with a local exposure, an alias with such a property, an alias with no property
    of its own). -/
inductive Policy where
  /-- C1-c2 as approved: the read is refused when the binding's KEYING activation — the nearest activated level
      of its declaring chain, the activation that keys its entry or cell — is detached in the reading context or
      served by the governing evaluation. This is E-22's local-only read refusal (`localOnlyReadRefused`) with
      the served set added. -/
  | literal
  /-- C1-c2 with clause 6(c) widened to every activation the binding REQUIRES: the keying activation, the owners of
      the enclosing parameters its exposure names (`PropDef.requiredOwnerDepths`, else the nearest owner of each
      name), and — for an alias with no property of its own, which states no requirement — every activation of
      its declaring chain. -/
  | requiredOwners
  deriving Repr, BEq, Inhabited

/-- The activations of the levels that own the enclosing parameters a local-only binding `p`, declared at the
    head of `declaring`, requires: its owner positions counted from the declaring level when the tree carries
    them, else the nearest owner of each required name (the convention `admitMember?` reads). A conditional
    member, which states no requirement, requires none here. -/
def requiredActivations (p : PropDef) : Option ScopeCtx → List Nat
  | none => []
  | some scope =>
      match p.exposure with
      | .localCapturedAncestorParams required =>
          match p.requiredOwnerDepths with
          | some owners => owners.filterMap fun (_, depth) => (depth >>= scope.ancestor?) >>= ScopeCtx.activation
          | none => required.filterMap fun name => (requiredParameterOwner? scope name) >>= ScopeCtx.activation
      | _ => []

/-- The activations clause 6(c) checks for a read of a local-only binding declared under `chain`, with property
    `property` when it has one. -/
def checkedActivations (policy : Policy) (property : Option PropDef) (chain : Option ScopeCtx) : List Nat :=
  let keying := (nearestActivation? chain).toList
  match policy with
  | .literal => keying
  | .requiredOwners =>
      match property with
      | some p => union keying (requiredActivations p chain)
      | none => union keying (chainActivations chain)

/-- Whether a read through one of `ids` is refused: one of them is detached in the reading context or served
    by the governing evaluation. -/
def refusedThrough (ctx : EvalCtx) (served : List Nat) (ids : List Nat) : Bool :=
  ids.any fun id => ctx.isDetached id || served.contains id

/-! ## Entries: first sight -/

def advanceFrontier (s : EvalState) : Nat → Nat → Nat
  | 0, i => i
  | .succ n, i => if (entryOf? s i).isSome then advanceFrontier s n (i + 1) else i

/-- FIRST SIGHT. Every lexical activation is entered in some context and then evaluated in contexts derived
    from it; the first evaluator call whose context's lexical chain holds a new activation therefore sees the
    detachment that activation was entered under. That detachment, with the served set in force, is its ENTRY.
    The contexts a model arm derives (`establishmentContext`) record their own new activations themselves. -/
def noteFirstSight (ctx : EvalCtx) : EvalM Unit := do
  let s ← get
  let size := s.lexicalActivations.size
  let frontier := frontierOf s
  if size ≤ frontier then return ()
  let fresh := (chainActivations (siteScope? ctx)).filter fun id => frontier ≤ id && (entryOf? s id).isNone
  if fresh.isEmpty then return ()
  let d := Detachment.of (augment s.cellInputs.serving ctx)
  let s := fresh.foldl (fun acc id => addEntry id d acc) s
  set (setFrontier (advanceFrontier s (size - frontier) frontier) s)

/-- The context an evaluator call carries, when it carries one. -/
def callContext? : EvalCall → Option EvalCtx
  | .whileLoop _ ctx _ _ _ => some ctx
  | .aliasStepIsRuntime _ _ ctx _ => some ctx
  | .aliasValue _ ctx _ => some ctx
  | .resolveAliasChase _ _ _ ctx _ _ => some ctx
  | .resolveAliasTarget _ ctx => some ctx
  | .resolveAliasStructure _ ctx => some ctx
  | .resolveAliasValueTarget _ ctx => some ctx
  | .aliasOriginBinding? _ ctx => some ctx
  | .lookupLexicalProperty _ _ ctx => some ctx
  | .lookupLexicalValueProperty _ _ ctx => some ctx
  | .needPlanNormalizeCallee _ ctx => some ctx
  | .resolveAlg _ ctx => some ctx
  | .projectNeedWrittenAt _ _ caller => some caller
  | .projectParameterCallable _ ctx => some ctx
  | .projectNeedWritten _ caller => some caller
  | .projectNeedStructuralMember _ ctx => some ctx
  | .resolveCalleeAlg _ ctx => some ctx
  | .resolveDotReceiver? _ ctx => some ctx
  | .resolveDotReceiver _ ctx => some ctx
  | .algorithmIntrinsicRoute _ ctx => some ctx
  | .evalSuppliedAt _ _ ctx _ => some ctx
  | .algorithmOfValue _ _ ctx _ => some ctx
  | .referenceReceiverValue _ _ ctx _ => some ctx
  | .algorithmCalleeOf _ ctx _ => some ctx
  | .evalSuppliedCallCounted _ _ _ ctx _ _ => some ctx
  | .evalNeedUserSupply _ _ ctx _ => some ctx
  | .evalNeedFamilySupply _ _ ctx _ _ => some ctx
  | .runNeedStepSlots _ ctx _ _ _ => some ctx
  | .runNeedWhileRound _ ctx _ _ _ => some ctx
  | .evalAlgOutputSlots _ ctx _ => some ctx
  | .formOutputRow ctx _ _ => some ctx
  | .whileVerdictSlots _ ctx _ => some ctx
  | .evalAlgOutputPreparedCore _ ctx _ => some ctx
  | .evalOutputRowsPreparedCore _ ctx _ => some ctx
  | .evalAlgOutputCountedCore _ ctx _ => some ctx
  | .evalZeroArgumentDemandOutputCounted _ ctx _ => some ctx
  | .evalZeroArgPropertyAccessCounted _ _ _ _ ctx _ _ => some ctx
  | .evalConditionalCallbackCallCounted _ _ ctx _ _ => some ctx
  | .evalUserCallbackCallCounted _ _ ctx _ => some ctx
  | .evalResolvedCallbackCallCounted _ _ ctx _ _ => some ctx
  | .demandSequenceBuiltinCallItemValue _ ctx => some ctx
  | .bindSequenceBuiltinArguments _ _ _ ctx => some ctx
  | .evalReduceCounted _ _ _ ctx _ => some ctx
  | .evalFilterCounted _ _ _ ctx _ => some ctx
  | .evalMapCounted _ _ ctx _ => some ctx
  | .applyBuiltinCountedSequence _ _ _ ctx _ => some ctx
  | .applyBuiltinCounted _ _ ctx _ => some ctx
  | .evalExplicitSequenceValueItems _ ctx _ => some ctx
  | .evalExplicitSequenceValueRowSlots _ ctx _ => some ctx
  | .evalExplicitSequenceValueExprSlots _ ctx _ => some ctx
  | .evalUserCallCounted _ _ ctx _ => some ctx
  | .evalConditionalCallCounted _ _ ctx _ _ => some ctx
  | .evalResolvedCallCounted _ _ ctx _ _ _ => some ctx
  | .evalCallCountedExpr _ _ ctx _ => some ctx
  | .callLexicalWithReceiverCounted _ _ _ _ ctx _ => some ctx
  | .rejectDotStringIntrinsicArguments _ ctx _ => some ctx
  | .evalDotStringReceiverValue _ _ ctx _ => some ctx
  | .evalDotCallCounted _ _ _ _ ctx _ => some ctx
  | .rejectInvokeIntrinsicArguments _ ctx _ => some ctx
  | .evalSequenceSpreadOperandValue _ ctx _ => some ctx
  | .evalRunValue _ ctx _ => some ctx
  | .evalSequenceSpreadCounted _ ctx _ => some ctx
  | .evalSupplySpread _ ctx _ => some ctx
  | .evalListLiteralCounted _ ctx _ => some ctx
  | .evalSequenceConstructCounted _ ctx _ => some ctx
  | .evalUnaryCounted _ _ ctx _ => some ctx
  | .evalBinaryCounted _ _ _ ctx _ => some ctx
  | .evalComparisonCounted _ _ ctx _ => some ctx
  | .evalComparisonLinksCounted _ _ _ _ ctx _ => some ctx
  | .evalCounted _ ctx _ => some ctx
  | _ => none

/-! ## Owners -/

/-- The activation of the OWNING INVOCATION of a declaring chain: the nearest level an actual call activated
    (`ParameterActivation.ownsInvocation`). Its binding context is `propertyOwnerInvocation`. -/
def owningInvocationActivation? : Option ScopeCtx → Array ParameterActivation → Option Nat
  | none, _ => none
  | some (.mk parent _ _ _ _ _ activation _), activations =>
      match activation with
      | some id =>
          match activations[id]? with
          | some found => if found.ownsInvocation then some id else owningInvocationActivation? parent activations
          | none => owningInvocationActivation? parent activations
      | none => owningInvocationActivation? parent activations

/-- The invocation that minted binding context `bindingContext`: the activation an actual call recorded with it. -/
def mintingInvocation? (activations : Array ParameterActivation) (bindingContext : Nat) : Option Nat :=
  go activations.size
where
  go : Nat → Option Nat
    | 0 => none
    | .succ i =>
        match activations[i]? with
        | some found => if found.ownsInvocation && found.bindingContext == bindingContext then some i else go i
        | none => go i

/-- Where a binding's owner detachment comes from. -/
inductive OwnerSource where
  /-- The run: nothing detached. -/
  | run
  /-- The entry of an invocation's activation. -/
  | invocation (id : Nat)
  /-- A local-only binding whose binding context no invocation minted: its nearest activation's entry. -/
  | nearest (id : Nat)
  /-- A non-root binding context for which neither a minting invocation nor a declaring activation exists. -/
  | missing (bindingContext : Nat)
  deriving Repr, BEq

/-- THE OWNER of a binding declared under `chain`, exported or local-only. -/
def ownerOf (s : EvalState) (ctx : EvalCtx) (exported : Bool) (chain : Option ScopeCtx) : OwnerSource :=
  if exported then
    match owningInvocationActivation? chain s.lexicalActivations with
    | some id => .invocation id
    | none => .run
  else
    -- Follow the same fallback as propertyKeyBindingContext. This is the identity in the key,
    -- even when the declaring chain is unactivated and two demanders have different detachments.
    match (propertyOwnerBindingContext chain s).getD ctx.bindingContext with
    | 0 => .run
    | bindingContext =>
        match mintingInvocation? s.lexicalActivations bindingContext with
        | some id => .invocation id
        | none =>
            match nearestActivation? chain with
            | some id => .nearest id
            | none => .missing bindingContext

/-- The owner's entry detachment and retained inputs. An owner with no recorded entry is a gap of the model, reported loudly. -/
def ownerInputs (s : EvalState) (ctx : EvalCtx) (exported : Bool) (chain : Option ScopeCtx) :
    EvalM (Detachment × ParameterActivation) :=
  match ownerOf s ctx exported chain with
  | .run => pure ({}, { values := [] })
  | .missing bindingContext =>
      throw (.illegalInEval s!"owner-establishment model: no owner for binding context {bindingContext}")
  | .invocation id | .nearest id =>
      match entryOf? s id, s.lexicalActivations[id]? with
      | some d, some inputs => pure (d, inputs)
      | _, _ => throw (.illegalInEval s!"owner-establishment model: activation {id} has no recorded entry")

/-- THE ESTABLISHMENT CONTEXT of a binding declared under `chain`: the request's lexical wiring with the owner's
    binding context, need cells and detachment, and — for an exported binding — detached from the binding's own enclosing calls exactly as
    today (`EvalCtx.detach` at the number of activations recorded now). -/
def establishmentContext (ctx : EvalCtx) (owner : Detachment) (inputs : ParameterActivation) (exported : Bool) (chain : Option ScopeCtx)
    (activations : Nat) : EvalCtx :=
  let owned := owner.install { ctx with needEnv := inputs.needs, bindingContext := inputs.bindingContext,
                                        enteringInvocation := false }
  if exported then owned.detach activations (chainActivations chain) else owned

/-! ## Alias cells -/

/-- The refusal of a read of a LOCAL-ONLY alias cell (an alias with a local-only property, or with none) through
    an activation clause 6(c) checks (`checkedActivations`) that is detached in the reading context or served: the
    alias's own name and exposure, or the placeholders of an alias with no name (today's payload of the unnamed
    alias refusal), before anything is established or reused. -/
def aliasReadRefusal? (policy : Policy) (wired : Algorithm) (ctx : EvalCtx) (served : List Nat) : Option Error :=
  if aliasCellIsExported wired then none
  else
    let property := aliasOwnProperty? wired
    if refusedThrough ctx served (checkedActivations policy property wired.parent) then
      match property with
      | some p => some (Error.localOnlyProperty detachedReadDescription p.name p.exposure)
      | none => some (Error.localOnlyProperty detachedReadDescription "alias" .localConditional .unnamedAliasReuse)
    else none

def refuseAliasRead (policy : Policy) (wired : Algorithm) (ctx : EvalCtx) : EvalM Unit := do
  match aliasReadRefusal? policy wired ctx (← servedNow) with
  | some refusal => throw refusal
  | none => pure ()

/-- THE MODEL'S BINDING CELL (`aliasBindingCell` without R-1): a parameter row is the parameter's own cell; any
    other row is looked up under the unchanged key and, on a miss, ESTABLISHED: the alias's body entered in the
    owner's establishment context (`establishmentContext`) and its row supplied there, with no input record. -/
def modelAliasBindingCell (wired : Algorithm) (target : Expr) (ctx : EvalCtx) : EvalM Nat :=
  match target with
  | .param _ => supplyNeed target (ctx.push wired) []
  | _ => do
    let state ← get
    let key := aliasBindingCellKey wired ctx state
    match lookupAliasCell key state.aliasCells with
    | some address => pure address
    | none =>
      let exported := aliasCellIsExported wired
      let (owner, inputs) ← ownerInputs state ctx exported wired.parent
      let established := establishmentContext ctx owner inputs exported wired.parent state.lexicalActivations.size
      governWith established.servingOwners do
        let declaringCtx ← enterAlgorithmBody wired established []
        noteFirstSight declaringCtx
        let address ← supplyNeed target declaringCtx []
        modify fun s => { s with aliasCells := (key, address) :: s.aliasCells }
        pure address

/-- The served set that governs the computation of the binding cell at `cell`: its establishment context's
    detached owners. -/
def cellGovernance (cell : Nat) : EvalM (List Nat) := do
  let s ← get
  match (s.needs[cell]?).map NeedCell.suspension with
  | some (.expression _ caller _) => pure caller.servingOwners
  | some (.applied _ _ caller _ _) => pure caller.servingOwners
  | _ => pure s.cellInputs.serving

/-- A channel of a binding cell, governed by the binding. A parameter row's cell is no binding of its own: it
    keeps the demanding evaluation's served set. -/
def bindingChannel {α : Type} (target : Expr) (cell : Nat) (channel : EvalM α) : EvalM α :=
  match target with
  | .param _ => channel
  | _ => do governWith (← cellGovernance cell) channel

/-- The bare read of a runtime-target alias (`EvalBody.aliasValue`), with no reuse judgment. -/
def modelAliasValue (policy : Policy) (rec : EvalRec) (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult := do
  match wired with
  | .alias _ _ _ target _ _ =>
      match target with
      | .param _ => rec.evalCounted target (ctx.push wired) env
      | _ => do
          refuseAliasRead policy wired ctx
          let cell <- modelAliasBindingCell wired target ctx
          bindingChannel target cell (rec.demandNeedRecursive cell)
  | other => rec.evalZeroArgumentDemandOutputCounted other ctx env

/-- One runtime step of an alias chase (`runtimeAliasStepWith`), with no reuse judgment. -/
def modelRuntimeAliasStep (policy : Policy) (rec : EvalRec) (owner : Algorithm) (target : Expr) (ctx : EvalCtx) :
    EvalM RuntimeAliasStep := do
  match target with
  | .param _ => pure ()
  | _ => refuseAliasRead policy owner ctx
  let cell ← modelAliasBindingCell owner target ctx
  match ← bindingChannel target cell (rec.projectNeedCallable cell) with
  | none => pure .terminal
  | some identity => pure (.continue identity)

/-- `EvalBody.resolveAliasChase` with the model's runtime step. -/
def modelResolveAliasChase (policy : Policy) (rec : EvalRec) (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx)
    (visited : List AliasChaseKey) (last : Option (Algorithm × PropDef)) : EvalM AliasChaseEnd :=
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
            match <- modelRuntimeAliasStep policy rec a target ctx with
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

/-- `EvalBody.aliasOriginBinding?` over the model's binding cell. -/
def modelAliasOriginBinding? (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) : EvalM (Option (Algorithm × PropDef)) := do
  match <- evalAttempt (rec.resolveAliasValueTarget a ctx) with
  | .ok (.binding owner binding _ _) => pure (some (owner, binding))
  | .ok (.runtime alias _) =>
      match alias with
      | .alias _ _ _ target _ _ =>
          let cell <- modelAliasBindingCell alias target ctx
          match ((← get).needs[cell]?).map NeedCell.suspension with
          | some (.expression source caller _) =>
              match linkEdge? source with
              | some (receiver, _) =>
                  if <- rec.algorithmIntrinsicRoute receiver caller then
                    match <- evalAttempt (bindingChannel target cell
                        (NeedLink.decodeCallee rec.planRoute.classify rec.demandNeedRecursive cell)) with
                    | .ok callee => EvalBody.cellCalleeBinding? rec callee
                    | .error _ => pure none
                  else EvalBody.cellCalleeBinding? rec cell
              | none => EvalBody.cellCalleeBinding? rec cell
          | _ => EvalBody.cellCalleeBinding? rec cell
      | _ => pure none
  | _ => pure none

/-- `EvalBody.evalNeedUserSupplyOutput` with a value view's demand as a READ of its binding cell: refused when
    the alias is local-only on an activation detached here, otherwise governed by the binding. -/
def modelEvalNeedUserSupplyOutput (policy : Policy) (rec : EvalRec) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx)
    (env : ValEnv) : EvalM CountedResult := do
  let patterns := (Algorithm.parameterPatterns callee).map NeedPattern.ofParameter
  let some bindings <- withNestedMissingOutput (EvalBody.bindUserHead rec patterns cells) | throw Error.badArity
  if (Algorithm.output callee).isEmpty then throw (Error.missingOutput .own)
  let next <- needBindingContext ctx bindings
  if let some address ← valueViewCell? callee ctx then
    refuseAliasRead policy callee ctx
    return (← governWith (← cellGovernance address) (rec.demandNeedRecursive address))
  rec.evalAlgOutputCounted callee { next with enteringInvocation := true } (ValEnv.shadow env (Algorithm.params callee))

def modelEvalNeedUserSupply (policy : Policy) (rec : EvalRec) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) :
    EvalM CountedResult := do
  let result <- modelEvalNeedUserSupplyOutput policy rec callee cells ctx env
  pure (reCountValueBoundary result)

/-! ## Property entries -/

/-- `EvalBody.zeroArgPropertyCalculation` with the model's value-view demand. -/
def modelPropertyCalculation (policy : Policy) (rec : EvalRec) (request : ZeroArgPropertyRequest) (resolvedAlgorithm : Algorithm)
    (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult :=
  match request with
  | .read => EvalBody.evalPropertyDemandCounted rec resolvedAlgorithm ctx env
  | .invoke calleeName =>
      match resolvedAlgorithm with
      | .conditional _ _ _ _ =>
          match flatBinderUserEquivalent? resolvedAlgorithm with
          | some simple => rec.evalNeedUserSupply simple [] ctx env
          | none => rec.evalNeedFamilySupply resolvedAlgorithm [] ctx env calleeName
      | _ => modelEvalNeedUserSupplyOutput policy rec resolvedAlgorithm [] ctx env

/-- `EvalBody.zeroArgPropertyPublication`, unchanged but for the calculation: the same key, the same
    publication law (Q-37, CACHE-PUB-1). -/
def modelPropertyPublication (policy : Policy) (rec : EvalRec) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) (requestCtx : EvalCtx) (requestEnv : ValEnv) : EvalM CountedResult := do
  if isCacheableZeroArgPropertyAlgorithm resolvedAlgorithm then
    let state <- get
    let key := zeroArgPropertyCacheKey accessKind owner binding requestCtx requestEnv
      (propertyOwnerBindingContext resolvedAlgorithm.parent state)
      (propertyOwnerInvocation resolvedAlgorithm.parent state)
    match ZeroArgPropertyCache.lookup state.zeroArgPropertyCache key with
    | some cached =>
        match request with
        | .read => pure cached
        | .invoke _ => modelPropertyCalculation policy rec request resolvedAlgorithm ctx env
    | none =>
        if state.activeZeroArgProperties.contains key then
          modelPropertyCalculation policy rec request resolvedAlgorithm ctx env
        else
          let active := state.activeZeroArgProperties
          set { state with activeZeroArgProperties := key :: active }
          let outcome <- evalAttempt (modelPropertyCalculation policy rec request resolvedAlgorithm ctx env)
          let nextState <- get
          match outcome with
          | .ok counted =>
              set { nextState with
                activeZeroArgProperties := active,
                zeroArgPropertyCache := ZeroArgPropertyCache.insert nextState.zeroArgPropertyCache key counted }
              pure counted
          | .error err =>
              set { nextState with activeZeroArgProperties := active }
              throw err
  else
    modelPropertyCalculation policy rec request resolvedAlgorithm ctx env

/-- THE ZERO-ARGUMENT PROPERTY ACCESS under the model. A READ of a local-only binding through an activation
    clause 6(c) checks (`checkedActivations`: under `.literal` its keying activation, exactly `localOnlyReadRefused` and
    `noteLocalOnlyRead` today) that is detached here or served is refused before the cache is consulted, with
    today's payload. Every admitted READ — a hit, a miss, a
    re-entrant calculation — is calculated in the binding's ESTABLISHMENT context, governed by it. An explicit
    zero-supply INVOCATION is the reader's own call and keeps today's context: detached from the binding's
    enclosing calls for an exported binding, the reader's own for a local-only one. -/
def modelPropertyAccess (policy : Policy) (rec : EvalRec) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) : EvalM CountedResult := do
  let exported := binding.exposure.isExported
  match request with
  | .read =>
      if !exported then
        if refusedThrough ctx (← servedNow) (checkedActivations policy (some binding) resolvedAlgorithm.parent) then
          throw (Error.localOnlyProperty detachedReadDescription binding.name binding.exposure)
      let state ← get
      let (ownerD, inputs) ← ownerInputs state ctx exported resolvedAlgorithm.parent
      let established := establishmentContext ctx ownerD inputs exported resolvedAlgorithm.parent state.lexicalActivations.size
      governWith established.servingOwners
        (modelPropertyPublication policy rec accessKind owner binding resolvedAlgorithm established
          (if exported then [] else inputs.values) request ctx env)
  | .invoke _ =>
      if exported then do
        let state ← get
        let detached := ctx.detach state.lexicalActivations.size (chainActivations resolvedAlgorithm.parent)
        governWith (union state.cellInputs.serving detached.servingOwners)
          (modelPropertyPublication policy rec accessKind owner binding resolvedAlgorithm detached [] request ctx env)
      else
        modelPropertyPublication policy rec accessKind owner binding resolvedAlgorithm ctx env request ctx env

/-! ## The model evaluator -/

/-- THE MODEL STEP: first sight of every new activation, the five replaced arms, every other arm the live
    `evalStep`. -/
def dispatch (policy : Policy) (rec : EvalRec) : EvalRec := fun c =>
  (match callContext? c with
    | some ctx => noteFirstSight ctx
    | none => pure ()) >>= fun _ =>
  match c with
  | .aliasValue wired ctx env => modelAliasValue policy rec wired ctx env
  | .resolveAliasChase followCarriers projectRuntime a ctx visited last =>
      modelResolveAliasChase policy rec followCarriers projectRuntime a ctx visited last
  | .aliasOriginBinding? a ctx => modelAliasOriginBinding? rec a ctx
  | .evalNeedUserSupply callee cells ctx env => modelEvalNeedUserSupply policy rec callee cells ctx env
  | .evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request =>
      modelPropertyAccess policy rec accessKind owner binding resolvedAlgorithm ctx env request
  | other => evalStep rec other

/-- The shared evaluator's note primitive deduplicates reads within a step. Erase those dead writes at both
    boundaries so neither a nested call nor its caller can depend on read history, including on error. -/
def discardScratchReads (s : EvalState) : EvalState :=
  match s.cellInputs.records with
  | (key, marker) :: rest =>
      if key == servedAddress && !marker.reads.isEmpty then
        { s with cellInputs := { s.cellInputs with records := (key, { marker with reads := [] }) :: rest } }
      else s
  | [] => s

def ownerStep (policy : Policy) (rec : EvalRec) : EvalRec := fun c =>
  ⟨fun s =>
    let (result, next) := (dispatch policy rec c).runState (discardScratchReads s)
    (result, discardScratchReads next)⟩

/-- The model at fuel `n` (`evalFuel` over `ownerStep`). -/
def modelFuel (policy : Policy) : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | .succ n => fun c => (ownerStep policy (modelFuel policy n) c).normalizeIncomplete

/-- The model's fuel search (`searchFuel` over `modelFuel`). -/
def modelSearch (policy : Policy) (c : EvalCall) (s : EvalState) (fuel : Nat) :
    Option (Except Error c.Ret × EvalState) :=
  match (modelFuel policy fuel c).runState s with
  | (.error .fuelExhausted, _) => modelSearch policy c s (2 * fuel + 1)
  | r => some r
partial_fixpoint

/-- The model at one call (`evalUnbounded` over `modelSearch`). -/
def modelOp (policy : Policy) (c : EvalCall) : EvalM c.Ret :=
  ⟨fun s => (modelSearch policy c s initialFuel).getD (.error .fuelExhausted, s)⟩

/-- `runResultM` over the model: the same admission prefix, root wiring and run boundary, every context
    marked for the served-set check. -/
def modelRunResultM (policy : Policy) (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  withAdmittedProgram e fun e => do
    let ctx := marked { callStack := [preludeAlg] }
    match e with
    | .algorithmExpr a =>
        let wired := wireToCaller ctx a
        if Algorithm.acceptsZeroSuppliedArguments wired then
          exportRunValue (<- modelOp policy (.evalRunValue e ctx []))
        else
          missingRootInputsWith (fun root => modelOp policy (.evalAlgOutputCountedCore root ctx [])) wired rootRows
    | _ => exportRunValue (<- modelOp policy (.evalRunValue e ctx []))

/-- The counted run of the differential corpora (`runCountedM` of `CoreTests/HostParentDifferential.lean`) over
    the model. -/
def modelRunCountedM (policy : Policy) (e : Expr) (rootRows : RootRowInputs := []) : EvalM CountedResult :=
  withAdmittedProgram e fun e => do
    let ctx := marked { callStack := [preludeAlg] }
    let counted <- match e with
      | .algorithmExpr a =>
          let wired := wireToCaller ctx a
          if Algorithm.acceptsZeroSuppliedArguments wired then
            modelOp policy (.evalZeroArgumentDemandOutputCounted wired ctx [])
          else
            missingRootInputsWith (fun root => modelOp policy (.evalAlgOutputCountedCore root ctx [])) wired rootRows
      | _ => modelOp policy (.evalCounted e ctx [])
    let value <- materializeVia (fun a => modelOp policy (.demandNeedRecursive a)) counted.fst
    let _ <- exportRunValue value
    pure (value, counted.snd)

/-- One model run from the model's initial state: its outcome and final state. -/
def modelRunWithState (policy : Policy) (e : Expr) (rootRows : RootRowInputs := []) : Except Error Result × EvalState :=
  (modelRunResultM policy e rootRows).runState initialState

def modelRunCountedWithState (policy : Policy) (e : Expr) (rootRows : RootRowInputs := []) :
    Except Error CountedResult × EvalState :=
  (modelRunCountedM policy e rootRows).runState initialState

/-! ## Retention observations -/

/-- The activation entries a final state holds. -/
def entryCount (s : EvalState) : Nat :=
  (s.cellInputs.records.filter fun (_, r) => isEntry r).length

/-- The total size of the recorded entries: the detached activations each names (`owners` and `outer`). -/
def entryOwnerCount (s : EvalState) : Nat :=
  s.cellInputs.records.foldl (fun n (_, r) => if isEntry r then n + r.readers.length + r.forwards.length else n) 0

/-- What a run retains for the rule: lexical activations, owner entries and their total size, alias binding cells,
    property entries, and — for the live evaluator — the R-1 input records with their recorded reads, readers and
    forwards. -/
structure Retention where
  activations : Nat
  entries : Nat
  entryOwners : Nat
  aliasCells : Nat
  propertyEntries : Nat
  r1Records : Nat
  r1Reads : Nat
  deriving Repr, BEq

def modelRetention (s : EvalState) : Retention :=
  let unexpected := s.cellInputs.records.filter fun (k, r) =>
    k != servedAddress && k != frontierAddress && !isEntry r
  let markerReads := ((cellInputsAt? servedAddress s.cellInputs.records).map (·.reads.length)).getD 0
  { activations := s.lexicalActivations.size, entries := entryCount s, entryOwners := entryOwnerCount s,
    aliasCells := s.aliasCells.length, propertyEntries := s.zeroArgPropertyCache.length, r1Records := unexpected.length,
    r1Reads := unexpected.foldl (fun n (_, r) => n + r.reads.length + r.readers.length + r.forwards.length) markerReads }

def liveRetention (s : EvalState) : Retention :=
  { activations := s.lexicalActivations.size, entries := 0, entryOwners := 0, aliasCells := s.aliasCells.length,
    propertyEntries := s.zeroArgPropertyCache.length, r1Records := s.cellInputs.records.length,
    r1Reads := s.cellInputs.records.foldl (fun n (_, r) => n + r.reads.length + r.readers.length + r.forwards.length) 0 }

end KatLang.OwnerEstablishmentModel
