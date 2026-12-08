import KatLangArityLaws.ParentPropertyOwnerKey
import KatLangArityLaws.PropertyInvocationLaws
import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorCacheLaws KatLang.PropertyInvocationLaws
open KatLang.ParentPropertyOwnerKey

/-!
# The declaring owner through the zero-argument property access (December 2026)

`ParentPropertyOwnerKey.lean` proved that the zero-argument property cache key reads none of the owner's
parameters. This module carries that fact through the evaluator bodies that receive an owner, up to the
production evaluator, and through the selection of a static alias's terminal owner.

WHAT THE KEY OBSERVES OF THE OWNER. `zeroArgPropertyCacheKey` reads its owner through three fields
(`OwnerKeyFields`): `propertyKeyOwner` (the identity slot and the parameter-free `cacheScopeShape`) and
the host and component marks of the owner's chain. Two keys that are equal at ANY inputs give the three
equalities, and the three give equal keys at EVERY other input (`ownerKeyFields_of_key`, `key_congr`).
Owners that differ only in their parameter patterns have the same fields (`ownerKeyFields_params`): a
direct read's owner, the declaring algorithm with its written patterns, and the rebuilt owner of an
ancestor read, with normal patterns of the level's names. So do the rebuilt owner and the owner of the
`parent-lookup-owner-parameters` scratch mutation (`ownerKeyFields_paramless`).

WHAT MUST STAY FIXED. `EvalBody.zeroArgPropertyPublication` reads its owner only to form the key. The
key's two other state-dependent inputs come from the RESOLVED algorithm `a` and the entry state `s`: the
owner binding context `propertyOwnerBindingContext a.parent s` and the owning invocation
`propertyOwnerInvocation a.parent s`, both read from the activation array alone (`keyAt_activations`).
The pointwise theorems below fix the access kind, binding, resolved algorithm, context, environment and
request, and assume key equality only at the binding context and owning invocation of the entry state
(`PropertyInvocationLaws.keyAt … s`). Both inputs are observed: two binding contexts separate the keys
of a local-only binding, and two owning invocations those of an exported one
(`key_observes_owner_binding_context`, `key_observes_owning_invocation`). A parent-chain selection wires
its resolved algorithm `r.alg` under the declaring level whatever its owner is, so replacing the owner
leaves both inputs as they were.

RESULTS (kernel theorems about the definitions of `lean/KatLang.lean`).
1. Publication: the same outcome and the same exit state, so the same cache lookup, owner mark,
   calculation, insertion and result (`publication_runState_congr`).
2. The access, on both exposure branches: an exported request runs detached inside `servingDetached`,
   which changes the input records only; a local-only one has its refusal check and its input note
   (`access_runState_congr`).
3. Production: the same equality for `evalZeroArgPropertyAccessCounted`, with no completion premise
   (`production_access_runState_congr`, through `EvaluatorCore.production_eq_step_or_entry`).
4. For owners with the same key fields these are equalities of computations (`publication_owner_congr`,
   `access_owner_congr`, `production_access_owner_congr`). `RespectsOwnerKeys` holds for every
   `evalStep rec`, for every fuel and for production (`respects_step`, `respects_fuel`,
   `respects_production`). Every parent-chain selection's access is the access under the paramless
   owner of the level the walk found (`lookup_owner_access`).
5. A static alias's terminal owner. A bare name absent from the alias's scope and declared once at the
   selected parent level selects exactly the parent-chain binding (`static_name_step_selects_parent_owner`).
   On a fresh static hop the VALUE chase passes that selection's owner and binding into its
   continuation (`value_chase_parent_step`). Production classifies a bare name as static
   (`production_name_step_is_static`). When the VALUE chase ends at that binding and the reference-only
   chase completes, production uses it to construct the VALUE terminal (`production_value_terminal_of_chases`).
   The origin lookup projects the same owner and binding (`alias_origin_of_terminal_binding`). A member path
   discards its head's selection (`member_path_discards_head`): its terminal owner is the receiver of its
   last member, which the scratch mutation does not change. The terminal's other readers ignore the owner
   (`terminal_owner_blind`). Its three owner readers, the bare read `EvalBody.terminalAccess`, the
   structural read through `AliasTerminal.ownerOr` and the zero-supply invocation of the origin that
   `EvalBody.aliasOriginBinding?` returns, are the same computation under the paramless owner at every
   answer that respects owner keys (`static_alias_terminal_owner`).

CONTROLS. The owner records differ, and so do the alias terminals that carry them
(`ParentPropertyOwnerKey.mutant_owner_differs`, `parent_terminal_records_differ`; the guard
`parent_lookup_owner_is_declaring_level` in `scripts/LeanMutationWitnesses.lean` observes the returned
owner's parameters). The lookup wrapper `Algorithm.forOpens level` of the `parent-lookup-owner-wrapper`
catalog entry changes fields the key reads: one scope level more, with no properties and no identity
slot. For a host-identified level its host marks differ (`wrapper_key_separates_host`). The guards of § 9
run production on one chain whose property is `tick()`. Under the rebuilt and the paramless owner a read
writes one key, and a second read under the other owner returns the published value and leaves one entry.
Under the wrapper the second read misses, runs `tick()` again and writes a second entry. A direct read
from the declaring algorithm and the static alias `A = P` share the rebuilt owner's entry in the same way.

NOT CLAIMED. Equivalence of whole program evaluations under the scratch mutation. The mutation is a
different model definition, and the evaluator carries the owner record inside `ResolvedProperty`,
`AliasChaseEnd` and `AliasTerminal` values. That no reader other than those above inspects it is a
source reading (`docs/design/lean-model-mutation-campaign-2026-12.md`, section 20), not a theorem. Nothing
about C#.
-/

namespace KatLang.ParentPropertyOwnerAccess

/-! ## 1. The owner fields the key observes -/

/-- The three components of `zeroArgPropertyCacheKey` that read the owner. -/
structure OwnerKeyFields (owner owner' : Algorithm) : Prop where
  ownerText : propertyKeyOwner owner.asScopeCtx = propertyKeyOwner owner'.asScopeCtx
  hosts : hostMarks 0 owner.asScopeCtx.hostChain = hostMarks 0 owner'.asScopeCtx.hostChain
  components :
    hostMarks 0 owner.asScopeCtx.componentChain = hostMarks 0 owner'.asScopeCtx.componentChain

/-- Owners with the same key fields give the same key at every other input. -/
theorem key_congr {owner owner' : Algorithm} (h : OwnerKeyFields owner owner')
    (k : ZeroArgPropertyAccessKind) (b : PropDef) (ctx : EvalCtx) (env : ValEnv) (obc oi : Option Nat) :
    zeroArgPropertyCacheKey k owner b ctx env obc oi = zeroArgPropertyCacheKey k owner' b ctx env obc oi := by
  simp only [zeroArgPropertyCacheKey, h.ownerText, h.hosts, h.components]

/-- One pair of equal keys, whatever their other inputs, gives the owners' key fields. -/
theorem ownerKeyFields_of_key {owner owner' : Algorithm} {k k' : ZeroArgPropertyAccessKind} {b b' : PropDef}
    {ctx ctx' : EvalCtx} {env env' : ValEnv} {obc obc' oi oi' : Option Nat}
    (h : zeroArgPropertyCacheKey k owner b ctx env obc oi = zeroArgPropertyCacheKey k' owner' b' ctx' env' obc' oi') :
    OwnerKeyFields owner owner' :=
  ⟨congrArg ZeroArgPropertyCacheKey.owner h, congrArg ZeroArgPropertyCacheKey.hostOwners h,
    congrArg ZeroArgPropertyCacheKey.componentOwners h⟩

/-- Owners that differ only in their parameter patterns have the same key fields. -/
theorem ownerKeyFields_params (parent : Option ScopeCtx) (pp pp' : List ParameterPattern) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (id : Option PropertyIdentity) :
    OwnerKeyFields (.mk parent pp opens props output id) (.mk parent pp' opens props output id) :=
  ownerKeyFields_of_key (zeroArgPropertyCacheKey_params_irrelevant .lexical parent pp pp' opens props output id
    (privateProp "P" (alg [] [] [] [])) EvalCtx.empty [] none none)

/-- The rebuilt owner and the scratch mutation's paramless owner have the same key fields. -/
theorem ownerKeyFields_paramless (parent : Option ScopeCtx) (params : List Ident) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (id : Option PropertyIdentity) :
    OwnerKeyFields (.mk parent (Algorithm.normalParameters params) opens props output id)
      (.mk parent [] opens props output id) :=
  ownerKeyFields_of_key (mutant_owner_same_key .lexical parent params opens props output id
    (privateProp "P" (alg [] [] [] [])) EvalCtx.empty [] none none)

/-! ## 2. The publication law -/

/-- Two owners whose keys agree at the entry state's owner binding context and owning invocation give
    the same publication run from that state: outcome, cache, owner set and every other field. -/
theorem publication_runState_congr (rec : EvalRec) (k : ZeroArgPropertyAccessKind) (owner owner' : Algorithm)
    (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest)
    (s : EvalState) (hkey : keyAt k owner binding a ctx env s = keyAt k owner' binding a ctx env s) :
    (EvalBody.zeroArgPropertyPublication rec k owner binding a ctx env request).runState s =
      (EvalBody.zeroArgPropertyPublication rec k owner' binding a ctx env request).runState s := by
  simp only [keyAt] at hkey
  unfold EvalBody.zeroArgPropertyPublication
  split
  · simp only [EvalM.bind_runState, get_runState]
    rw [hkey]
  · rfl

/-! ## 3. The access -/

/-- The owner-context search reads the activation array and nothing else of a state. -/
theorem ownerBindingContext_activations : ∀ (chain : Option ScopeCtx) {s t : EvalState},
    s.lexicalActivations = t.lexicalActivations →
    propertyOwnerBindingContext chain s = propertyOwnerBindingContext chain t
  | none, _, _, _ => by simp only [propertyOwnerBindingContext]
  | some (.mk parent _ _ _ _ _ activation _), s, t, h => by
      have ih := ownerBindingContext_activations parent h
      simp only [propertyOwnerBindingContext, h, ih]

/-- The key a request computes reads the activation array and nothing else of a state. -/
theorem keyAt_activations (k : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef)
    (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) {s t : EvalState}
    (h : s.lexicalActivations = t.lexicalActivations) :
    keyAt k owner binding a ctx env s = keyAt k owner binding a ctx env t := by
  simp only [keyAt, propertyOwnerInvocation, ownerBindingContext_activations a.parent h, h]

/-- An exported binding's key reads neither the access context nor the environment. -/
theorem keyAt_exported (k : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef)
    (hexp : binding.exposure.isExported = true) (a : Algorithm) (ctx ctx' : EvalCtx) (env env' : ValEnv)
    (s : EvalState) :
    keyAt k owner binding a ctx env s = keyAt k owner binding a ctx' env' s := by
  simp only [keyAt, zeroArgPropertyCacheKey, propertyKeyBindingContext, hexp, Bool.true_or, ite_true]

theorem evalAttempt_runState_congr {α : Type} {m m' : EvalM α} {s : EvalState}
    (h : m.runState s = m'.runState s) : (evalAttempt m).runState s = (evalAttempt m').runState s := by
  simp only [evalAttempt, h]

/-- `servingDetached` changes the input records only: two evaluations that agree at every state with
    the entry state's activation array agree under it. -/
theorem servingDetached_runState_congr {α : Type} (owners : List Nat) {m m' : EvalM α} (s : EvalState)
    (h : ∀ t : EvalState, t.lexicalActivations = s.lexicalActivations → m.runState t = m'.runState t) :
    (servingDetached owners m).runState s = (servingDetached owners m').runState s := by
  unfold servingDetached
  simp only [EvalM.bind_runState, get_runState, cellInputsStep_run]
  have hatt : ∀ t : EvalState, t.lexicalActivations = s.lexicalActivations →
      (evalAttempt m).runState t = (evalAttempt m').runState t :=
    fun t ht => evalAttempt_runState_congr (h t ht)
  rw [hatt]
  rfl

/-- A local-only read's input note keeps the activation array. -/
theorem noteLocalOnlyRead_activations (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (s : EvalState) :
    ((noteLocalOnlyRead binding a ctx).runState s).2.lexicalActivations = s.lexicalActivations := by
  unfold noteLocalOnlyRead
  split
  · unfold noteCellInput
    split
    · rfl
    · rw [cellInputsStep_run]
      split <;> rfl
  · rfl

/-- **THE ACCESS.** Two owners whose keys agree at the entry state's owner binding context and owning
    invocation give the same access run from that state, for every request and exposure. -/
theorem access_runState_congr (rec : EvalRec) (k : ZeroArgPropertyAccessKind) (owner owner' : Algorithm)
    (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest)
    (s : EvalState) (hkey : keyAt k owner binding a ctx env s = keyAt k owner' binding a ctx env s) :
    (EvalBody.evalZeroArgPropertyAccessCounted rec k owner binding a ctx env request).runState s =
      (EvalBody.evalZeroArgPropertyAccessCounted rec k owner' binding a ctx env request).runState s := by
  unfold EvalBody.evalZeroArgPropertyAccessCounted
  split
  · next hexp =>
    simp only [EvalM.bind_runState, get_runState]
    apply servingDetached_runState_congr
    intro t ht
    apply publication_runState_congr
    rw [keyAt_activations k owner binding a _ _ ht, keyAt_activations k owner' binding a _ _ ht,
      keyAt_exported k owner binding hexp a _ ctx _ env, keyAt_exported k owner' binding hexp a _ ctx _ env]
    exact hkey
  · split
    · rfl
    · split
      · simp only [EvalM.bind_runState]
        split
        · next u t' hrun =>
          apply publication_runState_congr
          have ht : s.lexicalActivations = t'.lexicalActivations := by
            have := noteLocalOnlyRead_activations binding a ctx s
            rw [hrun] at this
            exact this.symm
          rw [keyAt_activations k owner binding a ctx env ht.symm,
            keyAt_activations k owner' binding a ctx env ht.symm]
          exact hkey
        · rfl
      · exact publication_runState_congr rec k owner owner' binding a ctx env request s hkey

/-! ## 4. Production -/

/-- The same at the production evaluator, from every state, with no completion premise. -/
theorem production_access_runState_congr (k : ZeroArgPropertyAccessKind) (owner owner' : Algorithm)
    (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest)
    (s : EvalState) (hkey : keyAt k owner binding a ctx env s = keyAt k owner' binding a ctx env s) :
    (evalZeroArgPropertyAccessCounted k owner binding a ctx env request).runState s =
      (evalZeroArgPropertyAccessCounted k owner' binding a ctx env request).runState s := by
  have hstep := access_runState_congr evalUnbounded k owner owner' binding a ctx env request s hkey
  show (evalUnbounded (.evalZeroArgPropertyAccessCounted k owner binding a ctx env request)).runState s =
    (evalUnbounded (.evalZeroArgPropertyAccessCounted k owner' binding a ctx env request)).runState s
  rw [production_eq_step_or_entry, production_eq_step_or_entry]
  exact congrArg (fun r => if r.1.isIncomplete then (Except.error Error.fuelExhausted, s) else r) hstep

/-! ## 5. Owners with the same key fields -/

theorem publication_owner_congr (rec : EvalRec) (k : ZeroArgPropertyAccessKind) {owner owner' : Algorithm}
    (h : OwnerKeyFields owner owner') (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) :
    EvalBody.zeroArgPropertyPublication rec k owner binding a ctx env request =
      EvalBody.zeroArgPropertyPublication rec k owner' binding a ctx env request :=
  EvalM.ext fun s => publication_runState_congr rec k owner owner' binding a ctx env request s
    (key_congr h _ _ _ _ _ _)

theorem access_owner_congr (rec : EvalRec) (k : ZeroArgPropertyAccessKind) {owner owner' : Algorithm}
    (h : OwnerKeyFields owner owner') (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) :
    EvalBody.evalZeroArgPropertyAccessCounted rec k owner binding a ctx env request =
      EvalBody.evalZeroArgPropertyAccessCounted rec k owner' binding a ctx env request :=
  EvalM.ext fun s => access_runState_congr rec k owner owner' binding a ctx env request s
    (key_congr h _ _ _ _ _ _)

theorem production_access_owner_congr (k : ZeroArgPropertyAccessKind) {owner owner' : Algorithm}
    (h : OwnerKeyFields owner owner') (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) :
    evalZeroArgPropertyAccessCounted k owner binding a ctx env request =
      evalZeroArgPropertyAccessCounted k owner' binding a ctx env request :=
  EvalM.ext fun s => production_access_runState_congr k owner owner' binding a ctx env request s
    (key_congr h _ _ _ _ _ _)

/-- An evaluator answer whose property access is one computation for two owners with the same key
    fields. A body that calls the access through its answer `rec` (a terminal read, a structural read, an
    origin's invocation) inherits the equality only from such an answer. -/
def RespectsOwnerKeys (rec : EvalRec) : Prop :=
  ∀ (k : ZeroArgPropertyAccessKind) (owner owner' : Algorithm) (binding : PropDef) (a : Algorithm)
    (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest), OwnerKeyFields owner owner' →
    rec.evalZeroArgPropertyAccessCounted k owner binding a ctx env request =
      rec.evalZeroArgPropertyAccessCounted k owner' binding a ctx env request

theorem respects_step (rec : EvalRec) : RespectsOwnerKeys (evalStep rec) :=
  fun k _ _ binding a ctx env request h => access_owner_congr rec k h binding a ctx env request

theorem respects_fuel : ∀ n, RespectsOwnerKeys (evalFuel n)
  | 0 => fun _ _ _ _ _ _ _ _ _ => rfl
  | Nat.succ n => fun k owner owner' binding a ctx env request h => by
      show EvalM.normalizeIncomplete
          (evalStep (evalFuel n) (.evalZeroArgPropertyAccessCounted k owner binding a ctx env request)) =
        EvalM.normalizeIncomplete
          (evalStep (evalFuel n) (.evalZeroArgPropertyAccessCounted k owner' binding a ctx env request))
      exact congrArg EvalM.normalizeIncomplete
        (respects_step (evalFuel n) k owner owner' binding a ctx env request h)

theorem respects_production : RespectsOwnerKeys evalUnbounded :=
  fun k _ _ binding a ctx env request h => production_access_owner_congr k h binding a ctx env request

/-! ## 6. The parent-chain selection -/

/-- A parent-chain selection: the declaring level and declaration, the binding and wired member derived
    from them, no open route, and an owner with the paramless owner's key fields. -/
theorem lookup_owner_fields {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : lookupInParentsStructuralProperty sc name = some r) :
    ∃ level prop, parentProperty? sc name = some (level, prop) ∧ r.binding = prop ∧
      r.alg = Algorithm.withParent (some level) prop.alg ∧ r.openAccess = none ∧
      OwnerKeyFields r.owner (paramlessOwner level) := by
  obtain ⟨level, prop, hfound, rfl⟩ :=
    (ParentPropertyLookup.lookupInParentsStructuralProperty_eq_some_iff sc name r).1 h
  refine ⟨level, prop, hfound, rfl, rfl, rfl, ?_⟩
  cases level with
  | mk parent ps opens props output branches act id =>
    exact ownerKeyFields_paramless parent ps opens props output id

/-- Every parent-chain selection's access, at every evaluator answer and at production, is the access
    under the paramless owner of the level the walk found. -/
theorem lookup_owner_access {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : lookupInParentsStructuralProperty sc name = some r) :
    ∃ level prop, parentProperty? sc name = some (level, prop) ∧
      (∀ (rec : EvalRec) k ctx env request,
        EvalBody.evalZeroArgPropertyAccessCounted rec k r.owner r.binding r.alg ctx env request =
          EvalBody.evalZeroArgPropertyAccessCounted rec k (paramlessOwner level) r.binding r.alg ctx env request) ∧
      (∀ k ctx env request,
        evalZeroArgPropertyAccessCounted k r.owner r.binding r.alg ctx env request =
          evalZeroArgPropertyAccessCounted k (paramlessOwner level) r.binding r.alg ctx env request) := by
  obtain ⟨level, prop, hfound, _, _, _, hfields⟩ := lookup_owner_fields h
  exact ⟨level, prop, hfound, fun rec k ctx env request => access_owner_congr rec k hfields _ _ ctx env request,
    fun k ctx env request => production_access_owner_congr k hfields _ _ ctx env request⟩

/-! ## 7. A static alias's terminal owner -/

/-- A name absent from the current scope and declared once at the selected parent level gives that
    parent-chain selection. A structural selection has no open route to note. -/
theorem lexical_parent_selection {a : Algorithm} {name : Ident} {sc : ScopeCtx} {r : ResolvedProperty}
    (ctx : EvalCtx) (hown : Algorithm.lookupPropDefAny? a name = none) (hparent : Algorithm.parent a = some sc)
    (hfound : lookupInParentsStructuralProperty sc name = some r) (hdup : parentPropertyDuplicate? sc name = none) :
    lookupLexicalPropertyNoted a name ctx = pure r := by
  obtain ⟨_, _, _, _, _, hopen, _⟩ := lookup_owner_fields hfound
  have hraw : lookupLexicalPropertyRaw a name ctx = pure r := by
    unfold lookupLexicalPropertyRaw
    simp only [hown, hparent, hfound, hdup]
  apply EvalM.ext
  intro s
  unfold lookupLexicalPropertyNoted
  rw [hraw]
  simp only [EvalM.bind_runState, pure_runState]
  unfold noteOpenAccess
  rw [hopen]
  rfl

/-- A static path that is a bare name selects what the lexical lookup selects. -/
theorem staticPathSelect_name (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm)) (owner : Algorithm)
    (name : Ident) (stepCtx : EvalCtx) :
    staticPathSelectWith structureOf owner (.resolve name) stepCtx = lookupLexicalPropertyNoted owner name stepCtx := by
  apply EvalM.ext
  intro s
  unfold staticPathSelectWith
  simp only [Expr.staticAliasPath?, EvalM.bind_runState]
  rcases (lookupLexicalPropertyNoted owner name stepCtx).runState s with ⟨_ | r, t⟩ <;> rfl

/-- An alias step whose target is a bare name selected through the parent chain selects exactly that
    selection: the chase's last binding is its rebuilt owner and binding. -/
theorem static_name_step_selects_parent_owner (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    {step : Algorithm} {name : Ident} {sc : ScopeCtx} {r : ResolvedProperty} (ctx : EvalCtx)
    (hown : Algorithm.lookupPropDefAny? step name = none) (hparent : Algorithm.parent step = some sc)
    (hfound : lookupInParentsStructuralProperty sc name = some r) (hdup : parentPropertyDuplicate? sc name = none) :
    resolveAliasStepWith structureOf step (.resolve name) ctx = pure r := by
  unfold resolveAliasStepWith
  rw [staticPathSelect_name]
  exact lexical_parent_selection _ hown hparent hfound hdup

/-- A bare name is a static step in production, independently of the structure it selects. -/
theorem production_name_step_is_static (a : Algorithm) (name : Ident) (ctx : EvalCtx)
    (visited : List AliasChaseKey) :
    EvalRec.aliasStepIsRuntime evalUnbounded a (.resolve name) ctx visited = pure false := by
  apply EvalM.ext
  intro s
  show (evalUnbounded (.aliasStepIsRuntime a (.resolve name) ctx visited)).runState s = _
  rw [production_eq_step_or_entry]
  rfl

/-- In the VALUE chase, a fresh bare-name step classified as static passes the parent selection's
    actual owner and binding to the next chase. The step replaces any preceding binding. -/
theorem value_chase_parent_step (rec : EvalRec) {parent : Option ScopeCtx} {opens : List Expr}
    {props : List PropDef} {name : Ident} {id : Option PropertyIdentity} {reference : Bool}
    {sc : ScopeCtx} {r : ResolvedProperty} (ctx : EvalCtx) (visited : List AliasChaseKey)
    (last : Option (Algorithm × PropDef))
    (hown : Algorithm.lookupPropDefAny? (.alias parent opens props (.resolve name) id reference) name = none)
    (hparent : parent = some sc) (hfound : lookupInParentsStructuralProperty sc name = some r)
    (hdup : parentPropertyDuplicate? sc name = none) :
    let a := Algorithm.alias parent opens props (.resolve name) id reference
    visited.contains (aliasChaseKey a) = false →
    rec.aliasStepIsRuntime a (.resolve name) ctx [] = pure false →
    EvalBody.resolveAliasChase rec true false a ctx visited last =
      rec.resolveAliasChase true false r.alg ctx (aliasChaseKey a :: visited) (some (r.owner, r.binding)) := by
  dsimp only
  intro hfresh hstatic
  have hstep (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm)) :=
    static_name_step_selects_parent_owner structureOf ctx hown hparent hfound hdup
  apply EvalM.ext
  intro s
  simp only [EvalBody.resolveAliasChase, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
    hfresh, aliasStructureContext, ite_true, hstatic, EvalM.bind_runState, pure_runState, hstep]

/-- A completed production VALUE chase transfers its final static binding to the terminal. The
    reference-only chase supplies just the flag saying whether the read crossed a carrier. -/
theorem production_value_terminal_of_chases (a : Algorithm) (ctx : EvalCtx) (s t u : EvalState)
    (target owner : Algorithm) (binding : PropDef) (static : AliasChaseEnd)
    (hvalue : (resolveAliasChase true false a ctx [] none).runState s =
      (.ok (.identity target (some (owner, binding))), t))
    (hstatic : (resolveAliasChase false false a ctx [] none).runState t = (.ok static, u)) :
    (resolveAliasValueTarget a ctx).runState s = (.ok (.binding owner binding target static.isCarrier), u) := by
  unfold resolveAliasValueTarget
  rw [production_eq_step_or_entry]
  have hbody : (EvalBody.resolveAliasValueTarget evalUnbounded a ctx).runState s =
      (.ok (.binding owner binding target static.isCarrier), u) := by
    change (EvalRec.resolveAliasChase evalUnbounded true false a ctx [] none).runState s = _ at hvalue
    change (EvalRec.resolveAliasChase evalUnbounded false false a ctx [] none).runState t = _ at hstatic
    unfold EvalBody.resolveAliasValueTarget
    simp only [EvalM.bind_runState, hvalue, hstatic, pure_runState]
  change (if ((EvalBody.resolveAliasValueTarget evalUnbounded a ctx).runState s).1.isIncomplete
    then (.error .fuelExhausted, s) else (EvalBody.resolveAliasValueTarget evalUnbounded a ctx).runState s) = _
  rw [hbody]
  rfl

/-- The origin lookup for a zero-supply invocation projects the very same terminal owner and binding. -/
theorem alias_origin_of_terminal_binding (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (s t : EvalState)
    (owner : Algorithm) (binding : PropDef) (target : Algorithm) (nested : Bool)
    (hterminal : (rec.resolveAliasValueTarget a ctx).runState s =
      (.ok (.binding owner binding target nested), t)) :
    (EvalBody.aliasOriginBinding? rec a ctx).runState s = (.ok (some (owner, binding)), t) := by
  unfold EvalBody.aliasOriginBinding?
  simp only [EvalM.bind_runState, evalAttempt_runState_of_complete _ _ _ _ hterminal rfl, pure_runState]

/-- A member path discards the selection of its head: what it returns is selected from a receiver. -/
theorem member_path_discards_head (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (stepCtx : EvalCtx) (notStatic : Error) (value : Algorithm) (last : Option ResolvedProperty)
    (receiverName : String) (member : Ident) (rest : List Ident) :
    aliasStepNavigateWith structureOf stepCtx notStatic value last receiverName (member :: rest) =
      aliasStepNavigateWith structureOf stepCtx notStatic value none receiverName (member :: rest) := by
  simp only [aliasStepNavigateWith]

/-- The readers of a VALUE terminal other than the access ignore its owner. -/
theorem terminal_owner_blind (owner owner' : Algorithm) (b : PropDef) (a : Algorithm) (n : Bool) (p : PropDef)
    (name : Ident) (e : Expr) :
    (AliasTerminal.binding owner b a n).alg = (AliasTerminal.binding owner' b a n).alg ∧
    (AliasTerminal.binding owner b a n).nested = (AliasTerminal.binding owner' b a n).nested ∧
    (AliasTerminal.binding owner b a n).bindingOr p = (AliasTerminal.binding owner' b a n).bindingOr p ∧
    (AliasTerminal.binding owner b a n).readNameOr name = (AliasTerminal.binding owner' b a n).readNameOr name ∧
    (AliasTerminal.binding owner b a n).transparentParameterRow? =
      (AliasTerminal.binding owner' b a n).transparentParameterRow? ∧
    (AliasTerminal.binding owner b a n).demandError? e = (AliasTerminal.binding owner' b a n).demandError? e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The bare read at a terminal binding. -/
theorem terminalAccess_owner_congr (rec : EvalRec) (hrec : RespectsOwnerKeys rec) {owner owner' : Algorithm}
    (h : OwnerKeyFields owner owner') (b : PropDef) (a : Algorithm) (n : Bool) (ctx : EvalCtx) (env : ValEnv) :
    EvalBody.terminalAccess rec (.binding owner b a n) ctx env =
      EvalBody.terminalAccess rec (.binding owner' b a n) ctx env := by
  unfold EvalBody.terminalAccess
  simp only
  rw [hrec .lexical owner owner' b a ctx env .read h]
  rfl

/-- The structural read keyed by a terminal binding (`EvalBody.evalDotCallCounted`). -/
theorem structural_terminal_read_owner_congr (rec : EvalRec) (hrec : RespectsOwnerKeys rec)
    {owner owner' : Algorithm} (h : OwnerKeyFields owner owner') (b : PropDef) (a : Algorithm) (n : Bool)
    (targetAlg : Algorithm) (p : PropDef) (accessed : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    rec.evalZeroArgPropertyAccessCounted .structural ((AliasTerminal.binding owner b a n).ownerOr targetAlg)
        ((AliasTerminal.binding owner b a n).bindingOr p) accessed ctx env =
      rec.evalZeroArgPropertyAccessCounted .structural ((AliasTerminal.binding owner' b a n).ownerOr targetAlg)
        ((AliasTerminal.binding owner' b a n).bindingOr p) accessed ctx env :=
  hrec .structural owner owner' b accessed ctx env .read h

/-- **THE STATIC ALIAS'S TERMINAL OWNER.** A step whose target is a bare name selected through the parent
    chain selects that selection, and each reader of the terminal owner it supplies (the bare read, the
    structural read, the zero-supply invocation of the origin) is the same computation under the
    paramless owner of the level the walk found, at every answer that respects owner keys. -/
theorem static_alias_terminal_owner (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    {step : Algorithm} {name : Ident} {sc : ScopeCtx} {r : ResolvedProperty} (ctx : EvalCtx)
    (hown : Algorithm.lookupPropDefAny? step name = none) (hparent : Algorithm.parent step = some sc)
    (hfound : lookupInParentsStructuralProperty sc name = some r) (hdup : parentPropertyDuplicate? sc name = none) :
    resolveAliasStepWith structureOf step (.resolve name) ctx = pure r ∧
    ∃ level prop, parentProperty? sc name = some (level, prop) ∧
      ∀ rec : EvalRec, RespectsOwnerKeys rec →
        (∀ a n ctx' env, EvalBody.terminalAccess rec (.binding r.owner r.binding a n) ctx' env =
          EvalBody.terminalAccess rec (.binding (paramlessOwner level) r.binding a n) ctx' env) ∧
        (∀ a n targetAlg p accessed ctx' env,
          rec.evalZeroArgPropertyAccessCounted .structural ((AliasTerminal.binding r.owner r.binding a n).ownerOr targetAlg)
              ((AliasTerminal.binding r.owner r.binding a n).bindingOr p) accessed ctx' env =
            rec.evalZeroArgPropertyAccessCounted .structural
              ((AliasTerminal.binding (paramlessOwner level) r.binding a n).ownerOr targetAlg)
              ((AliasTerminal.binding (paramlessOwner level) r.binding a n).bindingOr p) accessed ctx' env) ∧
        (∀ callee ctx' env calleeName,
          rec.evalZeroArgPropertyAccessCounted .lexical r.owner r.binding callee ctx' env (.invoke calleeName) =
            rec.evalZeroArgPropertyAccessCounted .lexical (paramlessOwner level) r.binding callee ctx' env
              (.invoke calleeName)) := by
  refine ⟨static_name_step_selects_parent_owner structureOf ctx hown hparent hfound hdup, ?_⟩
  obtain ⟨level, prop, hlevel, _, _, _, hfields⟩ := lookup_owner_fields hfound
  exact ⟨level, prop, hlevel, fun rec hrec =>
    ⟨fun a n ctx' env => terminalAccess_owner_congr rec hrec hfields r.binding a n ctx' env,
     fun a n targetAlg p accessed ctx' env =>
       structural_terminal_read_owner_congr rec hrec hfields r.binding a n targetAlg p accessed ctx' env,
     fun callee ctx' env calleeName => hrec .lexical _ _ r.binding callee ctx' env (.invoke calleeName) hfields⟩⟩

/-! ## 8. Controls -/

/-- Terminals that carry different owners are different records. -/
theorem terminal_records_differ {owner owner' : Algorithm} (hne : owner ≠ owner') (b : PropDef) (a : Algorithm)
    (n : Bool) : AliasTerminal.binding owner b a n ≠ AliasTerminal.binding owner' b a n :=
  fun heq => hne (AliasTerminal.binding.inj heq).1

/-- For a level with a parameter, the terminal with the rebuilt owner and the one with the paramless
    owner are different records. -/
theorem parent_terminal_records_differ (parent : Option ScopeCtx) (p : Ident) (ps : List Ident) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (branches : List CondBranch) (act : Option Nat)
    (id : Option PropertyIdentity) (b : PropDef) (a : Algorithm) (n : Bool) :
    AliasTerminal.binding (.mk parent (Algorithm.normalParameters (p :: ps)) opens props output id) b a n ≠
      AliasTerminal.binding (paramlessOwner (.mk parent (p :: ps) opens props output branches act id)) b a n :=
  terminal_records_differ (mutant_owner_differs parent p ps opens props output id) b a n

/-- A local-only binding's key observes the owner binding context. -/
theorem key_observes_owner_binding_context (k : ZeroArgPropertyAccessKind) (owner : Algorithm) {b : PropDef}
    (hlocal : b.exposure.isExported = false) (ctx : EvalCtx) (env : ValEnv) {n m : Nat} (hnm : n ≠ m)
    (oi oi' : Option Nat) :
    zeroArgPropertyCacheKey k owner b ctx env (some n) oi ≠ zeroArgPropertyCacheKey k owner b ctx env (some m) oi' := by
  intro h
  have hk := congrArg ZeroArgPropertyCacheKey.bindingContext h
  simp only [zeroArgPropertyCacheKey, propertyKeyBindingContext, hlocal] at hk
  simp at hk
  exact hnm hk

/-- An exported binding's key observes the owning invocation. -/
theorem key_observes_owning_invocation (k : ZeroArgPropertyAccessKind) (owner : Algorithm) {b : PropDef}
    (hexp : b.exposure.isExported = true) (ctx : EvalCtx) (env : ValEnv) (obc obc' : Option Nat) {n m : Nat}
    (hnm : n ≠ m) :
    zeroArgPropertyCacheKey k owner b ctx env obc (some n) ≠ zeroArgPropertyCacheKey k owner b ctx env obc' (some m) := by
  intro h
  have hk := congrArg ZeroArgPropertyCacheKey.bindingContext h
  simp only [zeroArgPropertyCacheKey, propertyKeyBindingContext, hexp] at hk
  simp at hk
  exact hnm hk

/-- The lookup wrapper of a host-identified level and the rebuilt owner have different keys: the wrapper
    puts the level's host mark one level deeper. -/
theorem wrapper_key_separates_host (k : ZeroArgPropertyAccessKind) (parent : Option ScopeCtx) (ps : List Ident)
    (opens : List Expr) (props : List PropDef) (output : List Expr) (branches : List CondBranch) (act : Option Nat)
    (n : Nat) (b : PropDef) (ctx : EvalCtx) (env : ValEnv) (obc oi : Option Nat) :
    zeroArgPropertyCacheKey k (Algorithm.forOpens (.mk parent ps opens props output branches act (some (.host n))))
        b ctx env obc oi ≠
      zeroArgPropertyCacheKey k (.mk parent (Algorithm.normalParameters ps) opens props output (some (.host n)))
        b ctx env obc oi := by
  intro h
  have hk := congrArg ZeroArgPropertyCacheKey.hostOwners h
  simp only [zeroArgPropertyCacheKey] at hk
  rw [ScopeCtx.hostChain.eq_def, ScopeCtx.hostChain.eq_def] at hk
  simp [Algorithm.forOpens, Algorithm.asScopeCtx, Algorithm.declarationId, Algorithm.parent,
    PropertyIdentity.hostToken?, hostMarks] at hk
  rw [ScopeCtx.hostChain.eq_def] at hk
  simp [PropertyIdentity.hostToken?, hostMarks] at hk

/-! ## 9. Executable cases -/

namespace Cases

/-- `tick()`: a re-run reads a new value, a cache hit the published one. -/
def body : Algorithm := alg [] [] [] [.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) []]

/-- The declaring level: a parameter `x`, the one property `p`, syntax identity 200. -/
def declaring (p : PropDef) : ScopeCtx := .mk none ["x"] [] [p] [] [] none (some (.syntax 200))

/-- A level under it that declares nothing, so `P` is a parent-chain selection. -/
def reading (p : PropDef) : ScopeCtx := .mk (some (declaring p)) [] [] [] [] [] none (some (.syntax 300))

def localP : PropDef := privateLocalProp "P" (.localCapturedAncestorParams []) body
def exportedP : PropDef := privateProp "P" body

def selected? (p : PropDef) : Option ResolvedProperty := lookupInParentsStructuralProperty (reading p) "P"

def rebuilt : PropDef → ResolvedProperty → Algorithm := fun _ r => r.owner
def paramless : PropDef → ResolvedProperty → Algorithm := fun p _ => paramlessOwner (declaring p)
def wrapper : PropDef → ResolvedProperty → Algorithm := fun p _ => Algorithm.forOpens (declaring p)

/-- A production read of the selection under an owner, from the empty state: its printed outcome and
    the keys of the cache it leaves. -/
def readUnder (p : PropDef) (owner : PropDef → ResolvedProperty → Algorithm) :
    Option (String × List ZeroArgPropertyCacheKey) :=
  (selected? p).map fun r =>
    let run := (evalZeroArgPropertyAccessCounted .lexical (owner p r) r.binding r.alg EvalCtx.empty []).runState {}
    (reprStr run.1, run.2.zeroArgPropertyCache.map Prod.fst)

/-- A read under `writer`, then a read under `reader` from its exit state: both printed outcomes and the
    number of entries the cache then holds. -/
def readAfter (p : PropDef) (writer reader : PropDef → ResolvedProperty → Algorithm) : Option (String × Nat) :=
  (selected? p).map fun r =>
    let first := (evalZeroArgPropertyAccessCounted .lexical (writer p r) r.binding r.alg EvalCtx.empty []).runState {}
    let second :=
      (evalZeroArgPropertyAccessCounted .lexical (reader p r) r.binding r.alg EvalCtx.empty []).runState first.2
    (reprStr first.1 ++ " then " ++ reprStr second.1, second.2.zeroArgPropertyCache.length)

/-- The declaring algorithm itself, its parameter written as a collector: the owner of a DIRECT read of
    its property from its own body (`lookupLexicalPropertyRaw`). Its scope is `declaring p`. -/
def declaringAlg (p : PropDef) : Algorithm :=
  .mk none [.capture { name := "x", kind := .collecting }] [] [p] [] (some (.syntax 200))

/-- A direct read from the declaring algorithm, then the ancestor read under `reader`: the second read's
    printed outcome and the number of cache entries. -/
def directThenRead (p : PropDef) (reader : PropDef → ResolvedProperty → Algorithm) : Option (String × Nat) :=
  match ((lookupLexicalPropertyRaw (declaringAlg p) "P" EvalCtx.empty).runState {}).1, selected? p with
  | .ok direct, some r =>
      let first :=
        (evalZeroArgPropertyAccessCounted .lexical direct.owner direct.binding direct.alg EvalCtx.empty []).runState {}
      let second :=
        (evalZeroArgPropertyAccessCounted .lexical (reader p r) r.binding r.alg EvalCtx.empty []).runState first.2
      some (reprStr second.1, second.2.zeroArgPropertyCache.length)
  | _, _ => none

/-- A transparent reference `A = P` declared in the reading level. -/
def aliasA (p : PropDef) : Algorithm := .alias (some (reading p)) [] [] (.resolve "P")

def terminal? (p : PropDef) : Option AliasTerminal :=
  match ((resolveAliasValueTarget (aliasA p) EvalCtx.empty).runState {}).1 with
  | .ok t => some t
  | .error _ => none

def terminalOwner? : Option AliasTerminal → Option Algorithm
  | some (.binding o _ _ _) => some o
  | _ => none

def withOwner (o : Algorithm) : AliasTerminal → AliasTerminal
  | .binding _ b a n => .binding o b a n
  | t => t

/-- A production terminal read from the empty state: its printed outcome and the cache keys. -/
def terminalRead (t : AliasTerminal) : String × List ZeroArgPropertyCacheKey :=
  let run := (EvalBody.terminalAccess evalUnbounded t EvalCtx.empty []).runState {}
  (reprStr run.1, run.2.zeroArgPropertyCache.map Prod.fst)

/-- The terminal read, then a direct read of its binding under `owner` from its exit state: the second
    read's printed outcome and the number of cache entries. -/
def terminalThenRead (t : AliasTerminal) (owner : Algorithm) : Option (String × Nat) :=
  match t with
  | .binding _ b a _ =>
      let first := (EvalBody.terminalAccess evalUnbounded t EvalCtx.empty []).runState {}
      let second := (evalZeroArgPropertyAccessCounted .lexical owner b a EvalCtx.empty []).runState first.2
      some (reprStr second.1, second.2.zeroArgPropertyCache.length)
  | _ => none

def tickOne : String := "Except.ok (KatLang.Result.atom 1, 1)"
def tickTwo : String := "Except.ok (KatLang.Result.atom 2, 1)"

/- The two owner records differ: the rebuilt owner carries the level's parameter `x`, the paramless one
   none, and their scopes print differently. -/
#guard (selected? localP).any fun r =>
  Algorithm.params (rebuilt localP r) == ["x"] && Algorithm.params (paramless localP r) == [] &&
  reprStr (rebuilt localP r).asScopeCtx != reprStr (paramless localP r).asScopeCtx

/- One read, one write: the same outcome and the same cache keys under both owners, for a local-only and
   an exported binding. -/
#guard readUnder localP rebuilt == readUnder localP paramless
#guard readUnder exportedP rebuilt == readUnder exportedP paramless
#guard (readUnder localP rebuilt).any fun (out, keys) => out == tickOne && keys.length == 1

/- A read under one owner reuses the entry the other published: the second `tick()` never runs. -/
#guard readAfter localP rebuilt paramless == some (tickOne ++ " then " ++ tickOne, 1)
#guard readAfter localP paramless rebuilt == some (tickOne ++ " then " ++ tickOne, 1)
#guard readAfter exportedP rebuilt paramless == some (tickOne ++ " then " ++ tickOne, 1)

/- DISTINGUISHING CONTROL: the lookup wrapper `Algorithm.forOpens level` (the `parent-lookup-owner-wrapper`
   mutation) changes fields the key reads. Its read has the same outcome under another key, and after the
   rebuilt owner's publication it misses, runs `tick()` again and writes a second entry. -/
#guard readUnder localP wrapper != readUnder localP rebuilt &&
  (readUnder localP wrapper).map (·.1) == (readUnder localP rebuilt).map (·.1)
#guard readAfter localP rebuilt wrapper == some (tickOne ++ " then " ++ tickTwo, 2)
#guard readAfter exportedP rebuilt wrapper == some (tickOne ++ " then " ++ tickTwo, 2)

/- A direct read and an ancestor read share one entry although their owners' patterns differ (a collector
   against a normal pattern); under the wrapper the ancestor read misses. -/
#guard (selected? localP).any fun r =>
  !(Algorithm.parameterPatterns (declaringAlg localP) == Algorithm.parameterPatterns r.owner) &&
  reprStr (declaringAlg localP).asScopeCtx == reprStr (declaring localP)
#guard directThenRead localP rebuilt == some (tickOne, 1)
#guard directThenRead localP paramless == some (tickOne, 1)
#guard directThenRead localP wrapper == some (tickTwo, 2)

/- The static alias `A = P`: its terminal owner is the lookup's rebuilt owner, parameter included. -/
#guard (terminalOwner? (terminal? localP)).map Algorithm.params == some ["x"] &&
  reprStr (terminalOwner? (terminal? localP)) == reprStr ((selected? localP).map (·.owner))

/- The terminal records differ; their reads agree with the paramless owner and not with the wrapper. -/
#guard (terminal? localP).any fun t =>
  reprStr t != reprStr (withOwner (paramlessOwner (declaring localP)) t) &&
  terminalRead t == terminalRead (withOwner (paramlessOwner (declaring localP)) t) &&
  terminalRead t != terminalRead (withOwner (Algorithm.forOpens (declaring localP)) t)

/- After the alias read, a direct read under the paramless owner hits its entry; under the wrapper it
   misses. -/
#guard (terminal? localP).bind (terminalThenRead · (paramlessOwner (declaring localP))) == some (tickOne, 1)
#guard (terminal? localP).bind (terminalThenRead · (Algorithm.forOpens (declaring localP))) == some (tickTwo, 2)

end Cases

/-! ## 10. Axioms -/

/-- info: 'KatLang.ParentPropertyOwnerAccess.access_runState_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms access_runState_congr

/-- info: 'KatLang.ParentPropertyOwnerAccess.production_access_runState_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_access_runState_congr

/-- info: 'KatLang.ParentPropertyOwnerAccess.lookup_owner_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lookup_owner_access

/-- info: 'KatLang.ParentPropertyOwnerAccess.static_alias_terminal_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms static_alias_terminal_owner

/-- info: 'KatLang.ParentPropertyOwnerAccess.value_chase_parent_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_chase_parent_step

/-- info: 'KatLang.ParentPropertyOwnerAccess.production_value_terminal_of_chases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_value_terminal_of_chases

end KatLang.ParentPropertyOwnerAccess
