import KatLangArityLaws.AlgorithmProjection
import KatLangArityLaws.CallableIdentityProvenance
import KatLangArityLaws.InnerPropertyLifetime
import KatLangArityLaws.OwnerContextStability
import KatLangArityLaws.TotalLeaves

open KatLang KatLang.CallPlan KatLang.AlgorithmProjectionLaws

/-! R7 checkpoint: alias recursion goes through the total `EvalBody`/`evalFuel` core and its
production fuel search, and the installation this header describes is a body equation of that core
(`EvaluatorInstallation.alias_chase_installs`, `alias_value_installs`).
`EvaluatorCore.production_unfolds` covers completed operations. `AliasKind.lean` proves
declaration-kind agreement and both owner searches at reached public binding sites, and
`AliasReaders.lean` proves full-key agreement and value-view demand for a later reader with the
same structural scope and lifetime. Arbitrary-state search validity, arbitrary rewiring and
end-to-end alias refinement remain open. (M4★, ALIAS-UNIFY-1,
October 2026, retired D4's first-observation claims and FWD-02's runtime eligibility gate; the
whole-algorithm transport laws are `WholeAlgorithmTransport.lean`. ALIAS-CELL-LIFETIME, November
2026, replaced the activation-keyed cell by the property-lifetime key `aliasBindingCellKey`.) -/

/-!
# META-S3-2: runtime-target callable aliases (October 2026)

A RUNTIME-TARGET ALIAS (FWD-02; owner decisions D1 = yes, D2 = Option A, D3 = fresh invocation; L-RUN,
M4★) is an `Algorithm.alias` whose row is a RUNTIME ROW (`Expr.isRuntimeAliasRow`): a parameter
reference, an argumentless `.Algorithm` link, or an argumentless parameter-rooted member path. Its
STRUCTURE and its INVOCATION target are the identity its ONE binding cell projects, at ANY arity (no
eligibility gate); a cell that projects NO identity makes it a VALUE VIEW
(`Algorithm.aliasPropertyView`): no members, no CALLABLE, a zero-supply invocation returns the binding
cell's VALUE (`valueViewCell?`) and a non-empty supply is the binder's cardinality failure. Its bare
read is the binding cell's VALUE (`aliasValue`). The authoritative definitions are in `lean/KatLang.lean`:

* `aliasBindingCell` — the binding cell, supplied in the alias's own declaring context through the one
  supplier (`supplyNeed`) and recorded in `EvalState.aliasCells` under `aliasBindingCellKey`: the
  alias's declaration, the structure of its declaring scope chain (`aliasBindingCellScopeKey`) and the
  binding-context component a property-style read of the alias's own property would carry
  (`aliasCellBindingContext` = `propertyKeyBindingContext`, the function `zeroArgPropertyCacheKey`
  uses) — PROPERTY LIFETIME (ALIAS-CELL-LIFETIME, owner decision 2026-11-15). An INLINE CARRIER is no
  property, so the place it is written in decides (`aliasCellIsExported`, owner decision 2026-12-17);
* `runtimeAliasStepWith` — one runtime step of the chase over a CALLABLE capability;
* `Algorithm.aliasPropertyView` and `valueViewCell?` — the value view and the cell its invocation reads.

The evaluator core installs them: `resolveAliasChase` takes the runtime step as
`runtimeAliasStepWith projectNeedCallable` when `aliasStepIsRuntime` holds; the VALUE chase stops at the
runtime alias, whose bare read `aliasValue` demands the SAME binding cell. That installation is a theorem
(`EvaluatorInstallation.alias_chase_installs`, `alias_value_installs`), and executable guards run whole
programs through it (`RuntimeAliasGuards.lean`, the `runtime-alias-*` LanguageSpec cases, and
`CoreTests/AliasForwarding`).

Proved here, over the total definitions:

* the binding cell is CANONICAL PER KEY (`aliasBindingCellKey`): a recorded key is read
  (`aliasBindingCell_recorded`), and once a use established or read a cell, EVERY use whose key is that
  key — the same wiring again (`aliasBindingCell_canonical`, on a declaring chain whose searches are
  valid) or another wiring, context or route (`aliasBindingCell_shared`) — returns the same cell and
  changes nothing: the bare VALUE and every CALLABLE projection alike. Its establishment is INERT
  (`aliasBindingCell_inert`: every existing cell keeps its suspension, VALUE state, CALLABLE state and
  plan supply), and a PARAMETER row is that parameter's own cell, allocating nothing
  (`aliasBindingCell_parameter_transport`, NEED-01);
* THE KEY HAS ITS PROPERTY'S LIFETIME, with the alias's exposure as an INPUT (the front end's
  classification, read from the alias's own property, `aliasOwnProperty?`; nothing here concerns how
  it is inferred): its binding-context component is the property cache key's own
  (`aliasCellBindingContext_is_the_property_key_component`); two uses whose declaring chains have the
  same owner binding context and the same structural scope have ONE key
  (`aliasBindingCellKey_agree`, read/structural agreement; at a property-style read of the owner,
  `aliasBindingCellKey_read_entry`: the alias wired under the read-entered head scope and under the
  owner's unactivated scope), hence one cell (`aliasBindingCell_agree`); an EXPORTED alias's key is
  the structural scope key and the OWNING INVOCATION of its declaring chain, in every access context
  (`aliasBindingCellKey_exported`; the inner-property lifetime rule, November 2026): one key per
  owning invocation (`aliasBindingCellKey_exported_same_invocation`), two keys for two owning
  invocations that print differently (`aliasBindingCellKey_exported_calls_differ`) and one run-scoped
  key where no actual call entered the chain (`aliasBindingCellKey_exported_run_scoped`); the key has
  five fields (`AliasBindingCellKey`: host and component marks, declaration, kind, opaque remainder; ledger E-36,
  `aliasBindingCellKey_fields`), reads a state only through its activations
  (`aliasBindingCellKey_activations`), and its scope key reads no
  activation at any depth (`aliasBindingCellScopeKey_declaration`,
  `aliasBindingCellScopeKey_withActivation`); the key is stable under every activation-prefix
  extension of a valid chain (`aliasBindingCellKey_stable`);
* AN INLINE CARRIER'S PLACE DECIDES ITS LIFETIME (owner decision 2026-12-17). Where no actual call owns
  the place, every use has the ONE run-scoped key, in any two contexts and states
  (`aliasBindingCellKey_inline_run_scoped`), hence one cell (`aliasBindingCell_inline_run_shared`).
  Where an actual call owns it, the key names the declaring binding context of that call and never the
  reader's (`aliasBindingCellKey_inline_call_owned`, `aliasBindingCellKey_inline_call_owned_reader_free`).
  A property-less transparent reference keeps a local-only alias's lifetime (`aliasCellIsExported_reference`).
  A loaded module's root carrier at the prelude has one cell across all readers of the declaration
  (`aliasCellIsExported_module_root`, `aliasBindingCell_module_root_shared`);
* A call-owned carrier's row enters with empty tiers and its declaring binding context, regardless of
  exposure or reader (`call_owned_carrier_row`). A local-only carrier with a declaring activation
  uses that context for both key and row even without a call (`local_carrier_key_and_row`).
  Every exported cell ignores its reader's tiers (`exported_row_ignores_reader_tiers`) and mints a
  fresh context outside the call-owned carrier case (`exported_row_context`);
* one runtime step keeps FAILURE apart from ABSENCE: a projection failure propagates with its error
  (`runtimeAliasStep_failure_propagates`), as does a failure to establish the cell
  (`runtimeAliasStep_cell_failure_propagates`), absence ends the chase as the value view
  (`runtimeAliasStep_absence_is_terminal`) and a supplied identity is passed on unchanged, whatever its
  arity (`runtimeAliasStep_identity`);
* the value view is never the unresolved alias again — no alias-to-self redispatch
  (`aliasPropertyView_is_the_open_body`, `aliasPropertyView_is_no_alias`), it takes no supply
  (`aliasPropertyView_takes_no_supply`), and its zero-supply invocation reads EXACTLY the alias's binding
  cell when records of one declaration agree on its kind (`valueView_reads_the_binding_cell`,
  `valueViewCell_reads_only`). For arbitrary input tables these local lemmas take `KindAgrees`.
  `AliasKind.lean` proves it for prepared aliases throughout admitted public runs from empty
  (`public_prepared_entries`, `prepared_kind`, `chase_binding`). The projecting runtime branch
  with no callable reads the recorded cell after a successful non-parameter binding
  (`chase_valueView`). The prepared entry gives both searches at the lookup
  (`public_chase_lookup`). For a different reader see `chase_later_reader`
  in `AliasReaders.lean`;
* a runtime reference is its own (empty) open namespace (`runtime_reference_opens_itself`);
* the row classification (`runtime_rows`, `static_name_is_no_runtime_row`).

NOT claimed here (open statements about whole evaluations with executable guards, or C#-only): that a
call through the alias is the identity's FRESH call with exactly the written
new supply (D3) and that a chain or cycle behaves as the guards show — properties of whole chases on
reachable bindings, beyond the one-step equation above; the C# front end's Option A
classification and Q-75 inference (front-end facts, FORMAL-02: no theorem here concerns inference);
C# concurrency, first-wins establishment, the CALLABLE single flight, Guard B, run pre-marking,
asynchronous resolution and cancellation (C#-only, `RuntimeCallableAliasMechanismTests`); that the C#
cell store (`ZeroArgPropertyCacheKey.ForAliasBindingCell`, the identity-partitioned
`EvaluationBudget.AliasBindingCells`) realizes this key — the C# differential
(`RuntimeAliasCellLifetimeTests`, the spec cases); that a reachable production state gives the
premises of the agreement laws (which chain `scopeInContext` selects is guard-pinned, ledger E-12);
and anything about re-entrancy beyond the cell's own `demandCycle` (a property's Q-37 re-entrant read
is deliberately not an alias's).
-/

namespace KatLang.RuntimeAliasLaws

/-! ## The runtime rows -/

theorem runtime_rows (x : Ident) (receiver fallback : Expr) (member : Ident) :
    (Expr.param x).isRuntimeAliasRow = true
      ∧ (Expr.dotMember receiver "Algorithm" fallback none).isRuntimeAliasRow = true
      ∧ (Expr.dotMember (.param x) member fallback none).isRuntimeAliasRow = true := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [Expr.isRuntimeAliasRow, Expr.isParamHeaded]

/-- A static name is never a runtime row: a chain link takes the ordinary static step. -/
theorem static_name_is_no_runtime_row (n : Ident) : (Expr.resolve n).isRuntimeAliasRow = false := rfl

/-! ## The binding cell -/

/-- A non-parameter row's binding cell is its RECORDED cell (`aliasBindingCellRecorded`). -/
theorem aliasBindingCell_nonparameter (wired : Algorithm) (target : Expr) (ctx : EvalCtx)
    (hnp : ∀ n, target ≠ .param n) :
    aliasBindingCell wired target ctx = aliasBindingCellRecorded wired target ctx := by
  cases target <;> first | exact absurd rfl (hnp _) | rfl

/-! ### The key (ALIAS-CELL-LIFETIME: property lifetime) -/

/-- The structural owner used by the cell key is the property cache's own owner component,
    including its declaration even for distinct owners that share their property list. -/
theorem propertyKeyOwner_is_the_property_cache_owner (owner : Algorithm)
    (property : PropDef) (ctx : EvalCtx) (env : ValEnv) (obc : Option Nat) :
    (zeroArgPropertyCacheKey owner property ctx env obc).owner = propertyKeyOwner owner.asScopeCtx := rfl

/-- The fields of a use's key: the marks of its declaring chain, and the scope's printed remainder that
    the printed binding context closes. (This law and the three after it came from the retired comparison
    with the former textual key on 2026-12-13.) -/
theorem aliasBindingCellKey_fields (wired : Algorithm) (ctx : EvalCtx) (state : EvalState) :
    aliasBindingCellKey wired ctx state =
      { hostMarks := hostMarks 0 (ScopeCtx.hostChainOf wired.parent)
        componentMarks := hostMarks 0 (ScopeCtx.componentChainOf wired.parent)
        declaration := wired.declarationId
        carrier := wired.isForwardingCarrier
        remainder := (aliasBindingCellScopeKey wired).remainder ++ "@"
          ++ reprStr (aliasCellBindingContext wired ctx state) } := rfl

/-- The owner-context search reads the activation array and nothing else of a state. -/
theorem propertyOwnerBindingContext_activations : ∀ (chain : Option ScopeCtx) {s t : EvalState},
    s.lexicalActivations = t.lexicalActivations →
    propertyOwnerBindingContext chain s = propertyOwnerBindingContext chain t
  | none, _, _, _ => by simp only [propertyOwnerBindingContext]
  | some (.mk parent _ _ _ _ _ activation _), s, t, h => by
      have ih := propertyOwnerBindingContext_activations parent h
      simp only [propertyOwnerBindingContext, h, ih]

/-- The binding-context component of a cell key reads the activation array and nothing else of a state:
    no alias table, cache, heap or counter. -/
theorem aliasCellBindingContext_activations (wired : Algorithm) (ctx : EvalCtx) {s t : EvalState}
    (h : s.lexicalActivations = t.lexicalActivations) :
    aliasCellBindingContext wired ctx s = aliasCellBindingContext wired ctx t := by
  simp only [aliasCellBindingContext, aliasCellIsExported, propertyOwnerInvocation,
    propertyOwnerBindingContext_activations wired.parent h, h]

/-- So does the whole key. -/
theorem aliasBindingCellKey_activations (wired : Algorithm) (ctx : EvalCtx) {s t : EvalState}
    (h : s.lexicalActivations = t.lexicalActivations) :
    aliasBindingCellKey wired ctx s = aliasBindingCellKey wired ctx t := by
  simp only [aliasBindingCellKey, aliasCellBindingContext_activations wired ctx h]

/-- The key reads the state ONLY through the two searches of the declaring chain — the owner
    context (`propertyOwnerBindingContext`) and the owning invocation (`propertyOwnerInvocation`):
    no activation index, no cell, no cache entry. -/
theorem aliasBindingCellKey_of_owner_context (wired : Algorithm) (ctx : EvalCtx) (s t : EvalState)
    (h : propertyOwnerBindingContext wired.parent t = propertyOwnerBindingContext wired.parent s)
    (hi : propertyOwnerInvocation wired.parent t = propertyOwnerInvocation wired.parent s) :
    aliasBindingCellKey wired ctx t = aliasBindingCellKey wired ctx s := by
  simp only [aliasBindingCellKey, aliasCellBindingContext, aliasCellIsExported, h, hi]

/-- **The key is stable on a valid chain**: every activation-prefix extension of a state in which
    the declaring chain's two searches are valid (`OwnerSearchValid`, `InvocationSearchValid`: no
    dangling level a search could later select) computes the same key. Production only appends
    activations (`OwnerContextStability.activations_kept`). -/
theorem aliasBindingCellKey_stable (wired : Algorithm) (ctx : EvalCtx) {s t : EvalState}
    (hp : KatLang.OwnerContextStability.ActivationPrefix s t)
    (hv : KatLang.OwnerContextStability.OwnerSearchValid wired.parent s)
    (hi : KatLang.InnerPropertyLifetime.InvocationSearchValid wired.parent s) :
    aliasBindingCellKey wired ctx t = aliasBindingCellKey wired ctx s :=
  aliasBindingCellKey_of_owner_context wired ctx s t (KatLang.OwnerContextStability.owner_context_stable hp hv)
    (KatLang.InnerPropertyLifetime.ownerInvocation_stable hp hi)

/-- **The binding-context component IS the property key's.** For an alias that is a property of its
    declaring scope, the context component of its cell key is the `bindingContext` field of the
    zero-argument cache key of that property (`zeroArgPropertyCacheKey`), read with the declaring
    chain's owner context and owning invocation: the two lifetimes come from one function and
    cannot drift. -/
theorem aliasCellBindingContext_is_the_property_key_component (wired : Algorithm) (property : PropDef)
    (hown : aliasOwnProperty? wired = some property) (owner : Algorithm)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    aliasCellBindingContext wired ctx s =
      (zeroArgPropertyCacheKey owner property ctx env (propertyOwnerBindingContext wired.parent s)
        (propertyOwnerInvocation wired.parent s)).bindingContext := by
  unfold aliasCellBindingContext aliasCellIsExported
  rw [hown]
  rfl

/-- **(b) An exported cell's key carries its OWNING INVOCATION and nothing else of the use**: the
    structural scope key (`aliasBindingCellScopeKey`) and the owning invocation of its declaring
    chain (`propertyOwnerInvocation`; `none` where no actual call entered the chain), whatever the
    access context (the inner-property lifetime rule, November 2026). -/
theorem aliasBindingCellKey_exported (wired : Algorithm) (ctx : EvalCtx) (s : EvalState)
    (hexp : aliasCellIsExported wired s = true) :
    aliasBindingCellKey wired ctx s =
      (aliasBindingCellScopeKey wired).withContext (propertyOwnerInvocation wired.parent s) := by
  unfold aliasBindingCellKey aliasCellBindingContext propertyKeyBindingContext
  rw [hexp]
  rfl

/-- **(b) One exported cell per declaration, structural declaring scope and OWNING INVOCATION**: two
    exported wirings with one structural scope key whose declaring chains have the same owning
    invocation have one cell key in ANY two contexts — a read of the owner, a callback, a helper, an
    open and a structural path inside one call of the owner alike. Two calls of the owner have two
    owning invocations, and their keys differ wherever the two printed invocations differ
    (`aliasBindingCellKey_exported_calls_differ`). -/
theorem aliasBindingCellKey_exported_same_invocation (wired wired' : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (hexp : aliasCellIsExported wired s = true) (hexp' : aliasCellIsExported wired' s' = true)
    (hscope : aliasBindingCellScopeKey wired = aliasBindingCellScopeKey wired')
    (hinv : propertyOwnerInvocation wired.parent s = propertyOwnerInvocation wired'.parent s') :
    aliasBindingCellKey wired ctx s = aliasBindingCellKey wired' ctx' s' := by
  rw [aliasBindingCellKey_exported wired ctx s hexp, aliasBindingCellKey_exported wired' ctx' s' hexp', hscope, hinv]

/-- **(b) The run-scoped cell.** Where no actual call entered either declaring chain — a root or
    module alias, a member reached from outside its owner's call — two exported wirings with one
    structural scope key have ONE key, in any two contexts and states: the one outside cell of a run. -/
theorem aliasBindingCellKey_exported_run_scoped (wired wired' : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (hexp : aliasCellIsExported wired s = true) (hexp' : aliasCellIsExported wired' s' = true)
    (hscope : aliasBindingCellScopeKey wired = aliasBindingCellScopeKey wired')
    (hnone : propertyOwnerInvocation wired.parent s = none)
    (hnone' : propertyOwnerInvocation wired'.parent s' = none) :
    aliasBindingCellKey wired ctx s = aliasBindingCellKey wired' ctx' s' :=
  aliasBindingCellKey_exported_same_invocation wired wired' ctx ctx' s s' hexp hexp' hscope (hnone.trans hnone'.symm)

/-- **(b) Two printed owning invocations, two exported cells.** Two exported wirings with one structural
    scope key whose owning invocations PRINT differently have two cell keys, in any two contexts and
    states: the printed invocation closes the remainder, which the other fields cannot absorb. That two
    distinct invocations print differently is a property of the printer, the boundary of ledger E-18.13;
    `RuntimeAliasGuards` executes it for two calls of one owner. -/
theorem aliasBindingCellKey_exported_calls_differ (wired wired' : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (hexp : aliasCellIsExported wired s = true) (hexp' : aliasCellIsExported wired' s' = true)
    (hscope : aliasBindingCellScopeKey wired = aliasBindingCellScopeKey wired')
    (hinv : reprStr (propertyOwnerInvocation wired.parent s) ≠ reprStr (propertyOwnerInvocation wired'.parent s')) :
    aliasBindingCellKey wired ctx s ≠ aliasBindingCellKey wired' ctx' s' := by
  rw [aliasBindingCellKey_exported wired ctx s hexp, aliasBindingCellKey_exported wired' ctx' s' hexp', hscope]
  intro h
  apply hinv
  have hl := congrArg String.toList (congrArg AliasBindingCellKey.remainder h)
  simp only [AliasBindingCellKey.withContext, String.toList_append, List.append_assoc] at hl
  exact String.toList_inj.mp (List.append_cancel_left (List.append_cancel_left hl))

/-- The binding-context component of an exported cell's key IS the owning invocation. -/
theorem aliasCellBindingContext_exported (wired : Algorithm) (ctx : EvalCtx) (s : EvalState)
    (hexp : aliasCellIsExported wired s = true) :
    aliasCellBindingContext wired ctx s = propertyOwnerInvocation wired.parent s :=
  KatLang.InnerPropertyLifetime.aliasCell_exported_follows_the_owning_invocation wired ctx s hexp

/-! ### Inline carriers: the place decides (owner decision 2026-12-17) -/

/-- A structural forwarding carrier written inline, excluding properties and module roots. -/
structure InlineCarrier (wired : Algorithm) : Prop where
  structural : wired.isForwardingCarrier = true
  no_property : aliasOwnProperty? wired = none
  no_module : wired.isModuleRoot = false

/-- An inline carrier's cell is an exported one exactly where no actual call owns its place. -/
theorem aliasCellIsExported_inline (wired : Algorithm) (s : EvalState) (hc : InlineCarrier wired) :
    aliasCellIsExported wired s = (propertyOwnerInvocation wired.parent s).isNone := by
  unfold aliasCellIsExported
  rw [hc.no_property, hc.structural]
  rfl

/-- A host's property-less transparent reference keeps its declaring binding context. -/
theorem aliasCellIsExported_reference (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (row : Expr) (id : Option PropertyIdentity) (s : EvalState)
    (hown : aliasOwnProperty? (.alias p op pr row id true) = none) :
    aliasCellIsExported (.alias p op pr row id true) s = false := by
  unfold aliasCellIsExported
  rw [hown]
  simp [Algorithm.isForwardingCarrier]

/-- The module carrier as wired by `Algorithm.withParent` at the public run's prelude.
    No holder declares it there and no invocation owns that level. Its row therefore enters
    as an exported calculation, independently of the reader (FWD-04, 2026-12-18). -/
theorem aliasCellIsExported_module_root (op : List Expr) (pr : List PropDef) (row : Expr)
    (id : Nat) (s : EvalState) :
    aliasCellIsExported (.alias (some preludeAlg.asScopeCtx) op pr row (some (.module id)) false) s = true :=
  rfl

/-- **The run owns an inline carrier that no call owns.** Two uses of a carrier — two wirings of one
    written occurrence (one structural scope key), in any two contexts and any two states — whose
    declaring chains no actual call owns have ONE key: whoever reads it, through whichever route and in
    whichever order. Its context component is the run's. -/
theorem aliasBindingCellKey_inline_run_scoped (wired wired' : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (hc : InlineCarrier wired) (hc' : InlineCarrier wired')
    (hscope : aliasBindingCellScopeKey wired = aliasBindingCellScopeKey wired')
    (hnone : propertyOwnerInvocation wired.parent s = none)
    (hnone' : propertyOwnerInvocation wired'.parent s' = none) :
    aliasBindingCellKey wired ctx s = aliasBindingCellKey wired' ctx' s'
      ∧ aliasCellBindingContext wired ctx s = none := by
  have hexp : aliasCellIsExported wired s = true := by rw [aliasCellIsExported_inline wired s hc, hnone]; rfl
  have hexp' : aliasCellIsExported wired' s' = true := by rw [aliasCellIsExported_inline wired' s' hc', hnone']; rfl
  exact ⟨aliasBindingCellKey_exported_run_scoped wired wired' ctx ctx' s s' hexp hexp' hscope hnone hnone',
    (aliasCellBindingContext_exported wired ctx s hexp).trans hnone⟩

/-- **A call owns the inline carriers written in it.** Where an actual call owns the carrier's place, the
    key names the declaring binding context, which that chain always has
    (`InnerPropertyLifetime.owner_context_of_invocation`). -/
theorem aliasBindingCellKey_inline_call_owned (wired : Algorithm) (ctx : EvalCtx) (s : EvalState) {n : Nat}
    (hc : InlineCarrier wired) (hcall : propertyOwnerInvocation wired.parent s = some n) :
    ∃ m, propertyOwnerBindingContext wired.parent s = some m
      ∧ aliasBindingCellKey wired ctx s = (aliasBindingCellScopeKey wired).withContext (some m) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
    (KatLang.InnerPropertyLifetime.owner_context_of_invocation wired.parent s hcall)
  have hlocal : aliasCellIsExported wired s = false := by rw [aliasCellIsExported_inline wired s hc, hcall]; rfl
  refine ⟨m, hm, ?_⟩
  unfold aliasBindingCellKey
  rw [KatLang.InnerPropertyLifetime.aliasCell_local_only_unchanged wired ctx s hlocal, hm]
  rfl

/-- So the reader takes no part there either: one owning call gives one key in any two access contexts. -/
theorem aliasBindingCellKey_inline_call_owned_reader_free (wired : Algorithm) (ctx ctx' : EvalCtx) (s : EvalState)
    {n : Nat} (hc : InlineCarrier wired) (hcall : propertyOwnerInvocation wired.parent s = some n) :
    aliasBindingCellKey wired ctx s = aliasBindingCellKey wired ctx' s := by
  obtain ⟨m, hm, hkey⟩ := aliasBindingCellKey_inline_call_owned wired ctx s hc hcall
  obtain ⟨m', hm', hkey'⟩ := aliasBindingCellKey_inline_call_owned wired ctx' s hc hcall
  rw [hkey, hkey', Option.some.inj (hm.symm.trans hm')]

/-- `ScopeCtx.declaration` (the chain without its activations, at every depth) keeps host provenance. -/
theorem hostChain_declaration : ∀ scope : ScopeCtx, scope.declaration.hostChain = scope.hostChain
  | .mk none _ _ _ _ _ _ _ => rfl
  | .mk (some p) ps op pr out br act id => by
      have ih := hostChain_declaration p
      simp only [ScopeCtx.declaration, ScopeCtx.hostChain, ih]

/-- `ScopeCtx.declaration` keeps component provenance. -/
theorem componentChain_declaration : ∀ scope : ScopeCtx, scope.declaration.componentChain = scope.componentChain
  | .mk none _ _ _ _ _ _ _ => rfl
  | .mk (some p) ps op pr out br act id => by
      have ih := componentChain_declaration p
      simp only [ScopeCtx.declaration, ScopeCtx.componentChain, ih]

/-- `cacheScopeShape` reads no activation, at any depth. -/
theorem cacheScopeShape_declaration : ∀ scope : ScopeCtx, cacheScopeShape scope.declaration = cacheScopeShape scope
  | .mk none ps op pr out br act id => by
      rw [show (ScopeCtx.mk none ps op pr out br act id).declaration = .mk none ps op pr out br none id from rfl,
        KatLang.TotalLeaves.cacheScopeShape_equation (.mk none ps op pr out br none id),
        KatLang.TotalLeaves.cacheScopeShape_equation (.mk none ps op pr out br act id)]
  | .mk (some p) ps op pr out br act id => by
      have ih := cacheScopeShape_declaration p
      rw [show (ScopeCtx.mk (some p) ps op pr out br act id).declaration
            = .mk (some p.declaration) ps op pr out br none id from rfl,
        KatLang.TotalLeaves.cacheScopeShape_equation (.mk (some p.declaration) ps op pr out br none id),
        KatLang.TotalLeaves.cacheScopeShape_equation (.mk (some p) ps op pr out br act id)]
      simp only [Option.map_some, ih]

/-- **(b) The structural scope key reads no activation, at any depth**: an alias wired under a scope
    chain and under that chain with every activation erased (`ScopeCtx.declaration`) has one scope
    key. With `aliasBindingCellKey_exported`: an exported cell's key has no activation
    component at all. -/
theorem aliasBindingCellScopeKey_declaration (scope : ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) :
    aliasBindingCellScopeKey (.alias (some scope.declaration) op pr target id reference) =
      aliasBindingCellScopeKey (.alias (some scope) op pr target id reference) := by
  have hown : aliasOwnProperty? (.alias (some scope.declaration) op pr target id reference) =
      aliasOwnProperty? (.alias (some scope) op pr target id reference) := by
    cases scope with
    | mk parent ps sop spr out br act sid =>
      cases parent <;> cases id <;>
        simp only [aliasOwnProperty?, Algorithm.parent, Algorithm.declarationId, ScopeCtx.declaration]
  simp only [aliasBindingCellScopeKey, aliasBindingCellScopeOwnerKey, hown,
    Algorithm.parent, Algorithm.declarationId, Algorithm.isForwardingCarrier, ScopeCtx.hostChainOf,
    ScopeCtx.componentChainOf, Option.map_some, hostChain_declaration, componentChain_declaration,
    propertyKeyOwner, cacheScopeShape_declaration,
    show scope.declaration.declarationId = scope.declarationId from by
      cases scope with
      | mk parent ps sop spr out br act sid => cases parent <;> rfl]

/-- The declaring level's own activation is invisible to the scope key: the head scope a body entry
    activates and the unactivated level a structural path or an `open` rebuilds are one scope. -/
theorem aliasBindingCellScopeKey_withActivation (scope : ScopeCtx) (v : Nat) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) :
    aliasBindingCellScopeKey (.alias (some (scope.withActivation v)) op pr target id reference) =
      aliasBindingCellScopeKey (.alias (some scope) op pr target id reference) := by
  rw [← aliasBindingCellScopeKey_declaration (scope.withActivation v),
    ← aliasBindingCellScopeKey_declaration scope,
    KatLang.CallableIdentityProvenance.declaration_withActivation]

/-- The alias's own property — hence its exposure — is read from the declaring level's property list
    and declaration identities only: the level's activation is invisible to it. -/
theorem aliasOwnProperty_withActivation (scope : ScopeCtx) (v : Nat) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) :
    aliasOwnProperty? (.alias (some (scope.withActivation v)) op pr target id reference) =
      aliasOwnProperty? (.alias (some scope) op pr target id reference) := by
  cases scope with
  | mk p ps sop spr out br act sid =>
    cases id <;>
      simp only [aliasOwnProperty?, Algorithm.parent, Algorithm.declarationId, ScopeCtx.withActivation]

/-- So an activation of the declaring level changes whether the cell is an exported one only by changing
    the owning invocation of the chain, which an inline carrier reads. -/
theorem aliasCellIsExported_withActivation (scope : ScopeCtx) (v : Nat) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) (s : EvalState)
    (hinv : propertyOwnerInvocation (some (scope.withActivation v)) s = propertyOwnerInvocation (some scope) s) :
    aliasCellIsExported (.alias (some (scope.withActivation v)) op pr target id reference) s =
      aliasCellIsExported (.alias (some scope) op pr target id reference) s := by
  unfold aliasCellIsExported
  rw [aliasOwnProperty_withActivation]
  split
  · rfl
  · show (_ && (propertyOwnerInvocation (some (scope.withActivation v)) s).isNone) =
      (_ && (propertyOwnerInvocation (some scope) s).isNone)
    rw [hinv]
    rfl

/-- **(a) Read/structural agreement.** Two uses of an alias — two wirings, in two contexts — whose
    declaring chains have the same structural scope (`aliasBindingCellScopeKey`), the same cell kind
    (`aliasCellIsExported`: for a property alias, the same exposure),
    the same owner binding context (`propertyOwnerBindingContext`) and the same owning invocation
    (`propertyOwnerInvocation`) have ONE cell key. On a chain
    with an activated level the two access contexts are irrelevant; on an unactivated chain they must
    agree (the property cache's own fallback). -/
theorem aliasBindingCellKey_agree (wired wired' : Algorithm) (ctx ctx' : EvalCtx) (s : EvalState)
    (hscope : aliasBindingCellScopeKey wired = aliasBindingCellScopeKey wired')
    (hexp : aliasCellIsExported wired s = aliasCellIsExported wired' s)
    (hctx : propertyOwnerBindingContext wired.parent s = propertyOwnerBindingContext wired'.parent s)
    (hinv : propertyOwnerInvocation wired.parent s = propertyOwnerInvocation wired'.parent s)
    (hfound : (propertyOwnerBindingContext wired.parent s).isSome = true ∨ ctx.bindingContext = ctx'.bindingContext) :
    aliasBindingCellKey wired ctx s = aliasBindingCellKey wired' ctx' s := by
  unfold aliasBindingCellKey aliasCellBindingContext propertyKeyBindingContext
  rw [hscope, hexp, ← hctx, ← hinv]
  cases aliasCellIsExported wired' s with
  | true => rfl
  | false =>
    rcases hfound with hsome | hsame
    · cases hown : propertyOwnerBindingContext wired.parent s with
      | none => rw [hown] at hsome; cases hsome
      | some n => rfl
    · rw [hsame]

/-- **(a), at a property-style read (CACHE-OWNER-D1, COLLECT-CACHE-1).** After a read-owned entry of
    the owner `a` (`enterPropertyOwnerBody` with the inherited context, on a declaring chain that
    retains a context `m`), a member alias of `a` wired under the ENTERED head scope and the same
    alias wired under `a`'s UNACTIVATED scope — a structural `B.A`, an opened `A`, a lexical read in a
    body entered without a record — have ONE cell key, in any two access contexts. The read's fresh
    activation neither splits the cell (the former defect: a cell per minted activation) nor merges
    two declaring contexts. -/
theorem aliasBindingCellKey_read_entry (a : Algorithm) (boundCtx ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    {m : Nat} (hrec : KatLang.WhileRoundProduction.recordsActivation a = true)
    (hr : KatLang.OwnerContextStability.RetainedAt a.parent s m)
    (op : List Expr) (pr : List PropDef) (target : Expr) (id : Option PropertyIdentity) (reference : Bool)
    (use use' : EvalCtx) :
    aliasBindingCellKey (.alias (some (KatLang.OwnerContextStability.enteredScope a s)) op pr target id reference) use
        (KatLang.WhileRoundProduction.enteredState a
          { boundCtx with bindingContext := KatLang.PropertyOwnerContext.inheritedContext a ctx s,
                          enteringInvocation := false } env s) =
      aliasBindingCellKey (.alias (some a.asScopeCtx) op pr target id reference) use'
        (KatLang.WhileRoundProduction.enteredState a
          { boundCtx with bindingContext := KatLang.PropertyOwnerContext.inheritedContext a ctx s,
                          enteringInvocation := false } env s) := by
  have hsite := KatLang.OwnerContextStability.property_entry_retains_declaring_context a boundCtx ctx env s hr
  simp only [KatLang.OwnerContextStability.enteredSite,
    KatLang.WhileRoundProduction.entryRecords_of_records _ hrec, ite_true] at hsite
  have hinv := KatLang.InnerPropertyLifetime.read_entry_invocations_agree a boundCtx ctx env s hrec
    a.params a.opens a.props a.output a.branches a.declarationId
  apply aliasBindingCellKey_agree
  · exact aliasBindingCellScopeKey_withActivation a.asScopeCtx _ op pr target id reference
  · exact aliasCellIsExported_withActivation a.asScopeCtx _ op pr target id reference _ hinv
  · exact KatLang.OwnerContextStability.read_entry_levels_agree a boundCtx ctx env s hrec hr
      a.params a.opens a.props a.output a.branches a.declarationId
  · exact hinv
  · left
    show (propertyOwnerBindingContext (some (KatLang.OwnerContextStability.enteredScope a s)) _).isSome = true
    rw [hsite.context]
    rfl

/-! ### The recorded cell -/

/-- A recorded binding cell is read: nothing is supplied, allocated, entered or written. -/
theorem aliasBindingCell_recorded (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s : EvalState)
    (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : lookupAliasCell (aliasBindingCellKey wired ctx s) s.aliasCells = some a) :
    (aliasBindingCell wired target ctx).runState s = (.ok a, s) := by
  rw [aliasBindingCell_nonparameter wired target ctx hnp]
  simp only [aliasBindingCellRecorded, bind_run, get_run, h]
  rfl

/-- Entering an alias body succeeds and never touches the cell heap or the binding-cell record; it
    only appends to the activation array. -/
theorem enterAlgorithmBody_keeps_cells (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    ∃ c t, (enterAlgorithmBody a ctx env).runState s = (.ok c, t)
      ∧ t.needs = s.needs ∧ t.aliasCells = s.aliasCells
      ∧ KatLang.OwnerContextStability.ActivationPrefix s t := by
  unfold enterAlgorithmBody recordParameterActivation
  split
  · exact ⟨_, _, rfl, rfl, rfl, KatLang.OwnerContextStability.ActivationPrefix.refl s⟩
  · exact ⟨_, _, rfl, rfl, rfl, KatLang.OwnerContextStability.ActivationPrefix.push s _⟩

/-- So does a property-style body entry, which is that entry with another binding context. -/
theorem enterPropertyOwnerBody_keeps_cells (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (n : Nat) (s : EvalState) :
    ∃ c t, (enterPropertyOwnerBody a ctx env n).runState s = (.ok c, t)
      ∧ c.needEnv = ctx.needEnv ∧ c.bindingContext = ctx.bindingContext
      ∧ t.needs = s.needs ∧ t.aliasCells = s.aliasCells
      ∧ KatLang.OwnerContextStability.ActivationPrefix s t := by
  obtain ⟨c, t, he, hneeds, hcells, hprefix⟩ :=
    enterAlgorithmBody_keeps_cells a { ctx with bindingContext := n, enteringInvocation := false } env s
  rw [KatLang.PropertyOwnerContext.enterPropertyOwnerBody_run]
  rw [KatLang.WhileRoundProduction.enter_run] at he
  cases he
  refine ⟨_, _, rfl, ?_, ?_, hneeds, hcells, hprefix⟩ <;>
    (unfold KatLang.WhileRoundProduction.enteredCtx; split <;> rfl)

/-- What the entry of an ordinary body keeps of its context. -/
theorem enterAlgorithmBody_keeps_tiers {a : Algorithm} {ctx c : EvalCtx} {env : ValEnv} {s t : EvalState}
    (h : (enterAlgorithmBody a ctx env).runState s = (.ok c, t)) :
    c.needEnv = ctx.needEnv ∧ c.bindingContext = ctx.bindingContext := by
  rw [KatLang.WhileRoundProduction.enter_run] at h
  cases h
  constructor <;> (unfold KatLang.WhileRoundProduction.enteredCtx; split <;> rfl)

/-- **The row entry itself**, beyond the key theorem. For either spelling the non-call entry records
    exactly the identity a structural read finds on the declaring chain. Its wired lexical parent is
    unchanged. Varying the reader's need tier or binding context cannot change this computation. -/
theorem call_owned_carrier_row (wired : Algorithm) (ctx : EvalCtx) (s : EvalState) {n : Nat}
    (hc : wired.isForwardingCarrier = true) (hcall : propertyOwnerInvocation wired.parent s = some n) :
    ∃ m, propertyOwnerBindingContext wired.parent s = some m ∧
      ∀ needs context, enterAliasCellRow wired { ctx with needEnv := needs, bindingContext := context } s =
        enterAlgorithmBody wired { ctx with needEnv := [], bindingContext := m, enteringInvocation := false } [] := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
    (KatLang.InnerPropertyLifetime.owner_context_of_invocation wired.parent s hcall)
  refine ⟨m, hm, fun needs context => ?_⟩
  have ho : carrierRowContext? wired s = some m := by
    simp [carrierRowContext?, hc, hcall, hm]
  unfold enterAliasCellRow
  rw [ho]

/-- A local-only carrier with a declaring activation uses its identity twice. The cell key
    selects that binding and a miss supplies the row there, even when only a property read
    activated the chain. This needs no invocation premise and says nothing about a chain
    without a binding context. -/
theorem local_carrier_key_and_row (wired : Algorithm) (ctx : EvalCtx) (s : EvalState) {m : Nat}
    (hc : wired.isForwardingCarrier = true) (hlocal : aliasCellIsExported wired s = false)
    (hm : propertyOwnerBindingContext wired.parent s = some m) :
    aliasBindingCellKey wired ctx s = (aliasBindingCellScopeKey wired).withContext (some m) ∧
    enterAliasCellRow wired ctx s =
      enterAlgorithmBody wired { ctx with needEnv := [], bindingContext := m, enteringInvocation := false } [] := by
  constructor
  · unfold aliasBindingCellKey
    rw [KatLang.InnerPropertyLifetime.aliasCell_local_only_unchanged wired ctx s hlocal, hm]
    rfl
  · have ho : carrierRowContext? wired s = some m := by
      simp [carrierRowContext?, hc, hlocal, hm]
    unfold enterAliasCellRow
    rw [ho]

/-- **An exported cell's row inherits nothing from its first reader.** Uses that differ only in the need
    tier and the binding context they bring start THE SAME row: the same computation, from every state.
    What remains of the using context is its call stack, its head scope and the recorded activations,
    through which an exported calculation reads what it lexically reaches (PROP-08). -/
theorem exported_row_ignores_reader_tiers (wired : Algorithm) (ctx : EvalCtx) (needs : NeedEnv) (context : Nat)
    (state : EvalState) (h : aliasCellIsExported wired state = true) :
    enterAliasCellRow wired { ctx with needEnv := needs, bindingContext := context } state =
      enterAliasCellRow wired ctx state := by
  unfold enterAliasCellRow
  simp only [h, ite_true]
  split <;> rfl

/-- The entry of a row succeeds and never touches the cell heap or the binding-cell record: it mints at
    most one binding context and appends at most one activation. An exported cell has no inherited
    need cells and uses the carrier's declaring context when a call owns it, a fresh one otherwise. -/
theorem enterAliasCellRow_runs (wired : Algorithm) (ctx : EvalCtx) (s : EvalState) :
    ∃ c t, (enterAliasCellRow wired ctx s).runState s = (.ok c, t)
      ∧ (aliasCellIsExported wired s = true → c.needEnv = [] ∧
          c.bindingContext = (carrierRowContext? wired s).getD s.nextBindingContext)
      ∧ t.needs = s.needs ∧ t.aliasCells = s.aliasCells
      ∧ KatLang.OwnerContextStability.ActivationPrefix s t := by
  unfold enterAliasCellRow
  cases ho : carrierRowContext? wired s
  case some owner =>
    obtain ⟨c, t, he, hneeds, hcells, hprefix⟩ := enterAlgorithmBody_keeps_cells wired
      { ctx with needEnv := [], bindingContext := owner, enteringInvocation := false } [] s
    exact ⟨c, t, he, fun _ => enterAlgorithmBody_keeps_tiers he, hneeds, hcells, hprefix⟩
  dsimp only [Option.getD]
  split
  · rename_i hexp
    let rowCtx : EvalCtx := { ctx with needEnv := [], bindingContext := s.nextBindingContext }
    let rowState : EvalState := { s with nextBindingContext := s.nextBindingContext + 1 }
    have hrow : (ctx.enterExportedCalculation).runState s = (.ok rowCtx, rowState) := rfl
    have hkept : KatLang.OwnerContextStability.ActivationPrefix s rowState :=
      KatLang.OwnerContextStability.ActivationPrefix.of_eq rfl
    rw [bind_run, hrow]
    dsimp only
    split
    · obtain ⟨c, t, he, hneeds, hcells, hprefix⟩ := enterAlgorithmBody_keeps_cells wired rowCtx [] rowState
      exact ⟨c, t, he, fun _ => enterAlgorithmBody_keeps_tiers he, hneeds, hcells, hkept.trans hprefix⟩
    · obtain ⟨c, t, he, htier, hcontext, hneeds, hcells, hprefix⟩ :=
        enterPropertyOwnerBody_keeps_cells wired rowCtx [] _ rowState
      exact ⟨c, t, he, fun _ => ⟨htier, hcontext⟩, hneeds, hcells, hkept.trans hprefix⟩
  · rename_i hlocal
    obtain ⟨c, t, he, hneeds, hcells, hprefix⟩ := enterAlgorithmBody_keeps_cells wired ctx [] s
    exact ⟨c, t, he, fun h => absurd h hlocal, hneeds, hcells, hprefix⟩

/-- Exported cell rows inherit no reader input. A call-owned carrier already has a context. -/
theorem exported_row_context (wired : Algorithm) (ctx : EvalCtx) (s : EvalState)
    (h : aliasCellIsExported wired s = true) :
    ∃ c t, (enterAliasCellRow wired ctx s).runState s = (.ok c, t)
      ∧ c.needEnv = [] ∧ c.bindingContext =
        (if wired.isForwardingCarrier && (propertyOwnerInvocation wired.parent s).isSome then
          propertyOwnerBindingContext wired.parent s else none).getD s.nextBindingContext := by
  obtain ⟨c, t, he, htiers, _⟩ := enterAliasCellRow_runs wired ctx s
  refine ⟨c, t, he, ?_⟩
  simpa [carrierRowContext?, h] using htiers h

/-- The first use of a non-parameter row's binding cell: the row entered (`enterAliasCellRow`), supplied
    in the entered context, and the cell recorded under the alias's key (read in the state the use
    started from). -/
theorem aliasBindingCell_establishes (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s : EvalState)
    (hnp : ∀ n, target ≠ .param n)
    (hl : lookupAliasCell (aliasBindingCellKey wired ctx s) s.aliasCells = none) :
    ∃ c u, (enterAliasCellRow wired ctx s).runState s = (.ok c, u)
      ∧ u.needs = s.needs ∧ u.aliasCells = s.aliasCells
      ∧ KatLang.OwnerContextStability.ActivationPrefix s u
      ∧ (aliasBindingCell wired target ctx).runState s =
          (.ok u.needs.size, { u with
            needs := u.needs.push { suspension := .expression target c [] },
            aliasCells := (aliasBindingCellKey wired ctx s, u.needs.size) :: u.aliasCells }) := by
  obtain ⟨c, u, he, _, hneeds, hcells, hprefix⟩ := enterAliasCellRow_runs wired ctx s
  refine ⟨c, u, he, hneeds, hcells, hprefix, ?_⟩
  rw [aliasBindingCell_nonparameter wired target ctx hnp]
  simp only [aliasBindingCellRecorded, bind_run, get_run, hl, he,
    KatLang.NeedControl.Allocation.supply_nonparameter target c [] u hnp, modify_run]
  rfl

/-- **One cell per key.** Whatever cell a successful use of a runtime alias's binding cell returns,
    ANY use whose key in the resulting state is that use's key — another wiring of the alias, another
    context, another route — returns the SAME cell from the resulting state and changes nothing. With
    `aliasBindingCellKey_agree` this is the read/structural agreement of cells; with
    `aliasBindingCellKey_exported_same_invocation`, the one exported cell of an owning invocation. -/
theorem aliasBindingCell_shared (wired wired' : Algorithm) (target : Expr) (ctx ctx' : EvalCtx)
    (s t : EvalState) (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : (aliasBindingCell wired target ctx).runState s = (.ok a, t))
    (hkey : aliasBindingCellKey wired' ctx' t = aliasBindingCellKey wired ctx s) :
    (aliasBindingCell wired' target ctx').runState t = (.ok a, t) := by
  cases hl : lookupAliasCell (aliasBindingCellKey wired ctx s) s.aliasCells with
  | some a0 =>
    rw [aliasBindingCell_recorded wired target ctx s a0 hnp hl] at h
    cases h
    exact aliasBindingCell_recorded wired' target ctx' s _ hnp (hkey ▸ hl)
  | none =>
    obtain ⟨c, u, _, _, _, _, hrun⟩ := aliasBindingCell_establishes wired target ctx s hnp hl
    rw [hrun] at h
    cases h
    apply aliasBindingCell_recorded wired' target ctx' _ _ hnp
    rw [hkey]
    simp [lookupAliasCell]

/-- A successful use of a binding cell only appends to the activation array. -/
theorem aliasBindingCell_run_extends (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s t : EvalState)
    (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : (aliasBindingCell wired target ctx).runState s = (.ok a, t)) :
    KatLang.OwnerContextStability.ActivationPrefix s t := by
  cases hl : lookupAliasCell (aliasBindingCellKey wired ctx s) s.aliasCells with
  | some a0 =>
    rw [aliasBindingCell_recorded wired target ctx s a0 hnp hl] at h
    cases h
    exact KatLang.OwnerContextStability.ActivationPrefix.refl s
  | none =>
    obtain ⟨c, u, _, _, _, hprefix, hrun⟩ := aliasBindingCell_establishes wired target ctx s hnp hl
    rw [hrun] at h
    cases h
    exact hprefix.trans (KatLang.OwnerContextStability.ActivationPrefix.of_eq rfl)

/-- **Canonical binding cell.** Whatever cell the first successful use of a runtime alias's binding
    cell returns, using it again from the resulting state — for the bare VALUE or for any CALLABLE
    projection — returns the SAME cell and changes nothing: one binding cell per key
    (`aliasBindingCellKey`: the declaration, the structural declaring scope and the property-lifetime
    binding context — never an activation index). The premises are the validity of the declaring
    chain's two searches at the first use (`OwnerSearchValid`, `InvocationSearchValid`; a synthetic
    dangling level is the one thing an append could re-key,
    `OwnerContextStability.dangling_reference_breaks_stability`). A parameter row
    is its parameter's own cell instead (`aliasBindingCell_parameter_transport`). -/
theorem aliasBindingCell_canonical (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s t : EvalState)
    (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (hv : KatLang.OwnerContextStability.OwnerSearchValid wired.parent s)
    (hi : KatLang.InnerPropertyLifetime.InvocationSearchValid wired.parent s)
    (h : (aliasBindingCell wired target ctx).runState s = (.ok a, t)) :
    (aliasBindingCell wired target ctx).runState t = (.ok a, t) :=
  aliasBindingCell_shared wired wired target ctx ctx s t a hnp h
    (aliasBindingCellKey_stable wired ctx (aliasBindingCell_run_extends wired target ctx s t a hnp h) hv hi)

/-- An exported alias needs only its owning-invocation search: its key reads nothing else of the state. -/
theorem aliasBindingCell_canonical_exported (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s t : EvalState)
    (a : Nat) (hnp : ∀ n, target ≠ .param n) (hexp : aliasCellIsExported wired s = true)
    (hi : KatLang.InnerPropertyLifetime.InvocationSearchValid wired.parent s)
    (h : (aliasBindingCell wired target ctx).runState s = (.ok a, t)) :
    (aliasBindingCell wired target ctx).runState t = (.ok a, t) := by
  have hinv : propertyOwnerInvocation wired.parent t = propertyOwnerInvocation wired.parent s :=
    KatLang.InnerPropertyLifetime.ownerInvocation_stable (aliasBindingCell_run_extends wired target ctx s t a hnp h) hi
  have hexp' : aliasCellIsExported wired t = true := by
    rw [← hexp]
    simp only [aliasCellIsExported, hinv]
  exact aliasBindingCell_shared wired wired target ctx ctx s t a hnp h
    (aliasBindingCellKey_exported_same_invocation wired wired ctx ctx t s hexp' hexp rfl hinv)

/-- Every reader of this loaded declaration at the prelude gets the established address without
    changing the state. The non-parameter premise excludes direct parameter transport (NEED-01). -/
theorem aliasBindingCell_module_root_shared (op : List Expr) (pr : List PropDef) (row : Expr)
    (id : Nat) (ctx ctx' : EvalCtx) (s t : EvalState) (a : Nat) (hnp : ∀ n, row ≠ .param n)
    (h : (aliasBindingCell (.alias (some preludeAlg.asScopeCtx) op pr row (some (.module id)) false)
      row ctx).runState s = (.ok a, t)) :
    (aliasBindingCell (.alias (some preludeAlg.asScopeCtx) op pr row (some (.module id)) false)
      row ctx').runState t = (.ok a, t) :=
  aliasBindingCell_shared _ _ row ctx ctx' s t a hnp h
    (aliasBindingCellKey_exported_run_scoped _ _ ctx' ctx t s
      (aliasCellIsExported_module_root op pr row id t)
      (aliasCellIsExported_module_root op pr row id s) rfl rfl rfl)

/-- **One cell per run for an inline carrier that no call owns** (owner decision 2026-12-17). After one
    use established or read the cell, EVERY use of that written occurrence — another wiring, reader,
    context or route — whose declaring chain no call owns reads the SAME cell from the resulting state and
    changes nothing, so the value, every callable projection and the publication origin share one receiver. -/
theorem aliasBindingCell_inline_run_shared (wired wired' : Algorithm) (target : Expr) (ctx ctx' : EvalCtx)
    (s t : EvalState) (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : (aliasBindingCell wired target ctx).runState s = (.ok a, t))
    (hc : InlineCarrier wired) (hc' : InlineCarrier wired')
    (hscope : aliasBindingCellScopeKey wired' = aliasBindingCellScopeKey wired)
    (hnone : propertyOwnerInvocation wired.parent s = none)
    (hnone' : propertyOwnerInvocation wired'.parent t = none) :
    (aliasBindingCell wired' target ctx').runState t = (.ok a, t) :=
  aliasBindingCell_shared wired wired' target ctx ctx' s t a hnp h
    (aliasBindingCellKey_inline_run_scoped wired' wired ctx' ctx t s hc' hc hscope hnone' hnone).1

/-- **(a) Read/structural agreement of CELLS.** After one use established or read the cell, a second
    use — another wiring, another context — whose declaring chain has, in the resulting state, the
    same structural scope, cell kind, owner binding context and owning invocation as the first use's
    key was computed from, reads the SAME cell and writes nothing. The first key's stability from `s` to `t` is
    `aliasBindingCellKey_stable` on a valid chain. -/
theorem aliasBindingCell_agree (wired wired' : Algorithm) (target : Expr) (ctx ctx' : EvalCtx)
    (s t : EvalState) (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : (aliasBindingCell wired target ctx).runState s = (.ok a, t))
    (hstable : aliasBindingCellKey wired ctx t = aliasBindingCellKey wired ctx s)
    (hscope : aliasBindingCellScopeKey wired' = aliasBindingCellScopeKey wired)
    (hexp : aliasCellIsExported wired' t = aliasCellIsExported wired t)
    (hctx : propertyOwnerBindingContext wired'.parent t = propertyOwnerBindingContext wired.parent t)
    (hinv : propertyOwnerInvocation wired'.parent t = propertyOwnerInvocation wired.parent t)
    (hfound : (propertyOwnerBindingContext wired'.parent t).isSome = true ∨ ctx'.bindingContext = ctx.bindingContext) :
    (aliasBindingCell wired' target ctx').runState t = (.ok a, t) :=
  aliasBindingCell_shared wired wired' target ctx ctx' s t a hnp h
    ((aliasBindingCellKey_agree wired' wired ctx' ctx t hscope hexp hctx hinv hfound).trans hstable)

/-- **Inert establishment.** Establishing (or reading) a binding cell evaluates, prepares, projects
    and demands nothing: every existing cell keeps its suspension, VALUE state, CALLABLE state and plan
    supply, whatever the row. -/
theorem aliasBindingCell_inert (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s : EvalState) :
    HeapCore s.needs ((aliasBindingCell wired target ctx).runState s).2.needs := by
  by_cases hp : ∃ n, target = .param n
  · obtain ⟨n, rfl⟩ := hp
    show HeapCore s.needs ((supplyNeed (.param n) (ctx.push wired) []).runState s).2.needs
    rcases hs : (supplyNeed (.param n) (ctx.push wired) []).runState s with ⟨o, t⟩
    cases o with
    | ok r => exact (supply_heap_core _ _ _ s r t hs).1
    | error e =>
      -- A parameter row fails only as the refusal of an UNAVAILABLE parameter, in the entry state.
      rcases supply_shape (.param n) (ctx.push wired) [] s with ⟨e', he⟩ | ⟨r, t', hr, _⟩
      · rw [he] at hs
        cases hs
        exact HeapCore.refl _
      · rw [hr] at hs
        cases hs
    | incomplete =>
      -- A parameter row always completes.
      rcases supply_shape (.param n) (ctx.push wired) [] s with ⟨e', he⟩ | ⟨r, t', hr, _⟩
      · rw [he] at hs; cases hs
      · rw [hr] at hs; cases hs
  · have hnp : ∀ n, target ≠ .param n := fun n h => hp ⟨n, h⟩
    cases hl : lookupAliasCell (aliasBindingCellKey wired ctx s) s.aliasCells with
    | some a0 =>
      rw [aliasBindingCell_recorded wired target ctx s a0 hnp hl]
      exact HeapCore.refl _
    | none =>
      obtain ⟨c, u, _, hneeds, _, _, hrun⟩ := aliasBindingCell_establishes wired target ctx s hnp hl
      rw [hrun]
      show HeapCore s.needs (u.needs.push _)
      rw [hneeds]
      exact HeapCore.push _ _

/-- **Parameter transport (NEED-01).** The binding cell of an alias whose row is a PARAMETER bound to a
    supplied cell `p` IS `p` — the parameter's own cell, never a replacement: nothing is allocated,
    entered or recorded, so the alias's VALUE and CALLABLE are that parameter's own channels. -/
theorem aliasBindingCell_parameter_transport (wired : Algorithm) (name : Ident) (ctx : EvalCtx)
    (s : EvalState) (activation : Option ParameterActivation) (p : Nat)
    (hact : (capturedParameterActivation? name (ctx.push wired)).runState s = (.ok activation, s))
    (hfind : lookupAssoc name (activation.map ParameterActivation.needs |>.getD (ctx.push wired).needEnv) = some p) :
    (aliasBindingCell wired (.param name) ctx).runState s = (.ok p, s) := by
  simp only [aliasBindingCell]
  exact KatLang.NeedControl.Allocation.supply_param_transports name (ctx.push wired) [] s s activation p hact hfind

/-! ## One runtime step: failure is never absence -/

theorem runtimeAliasStep_cell_failure_propagates (project : Nat → EvalM (Option Algorithm)) (owner : Algorithm)
    (target : Expr) (ctx : EvalCtx) (s u : EvalState) (e : Error)
    (hcell : (aliasBindingCell owner target ctx).runState s = (.error e, u)) :
    (runtimeAliasStepWith project owner target ctx).runState s = (.error e, u) := by
  simp only [runtimeAliasStepWith, bind_run, hcell]

/-- **Failure propagates.** A projection FAILURE of the binding cell — whatever its kind — is the
    step's failure, with the same error: never the alias's ordinary property, never absence, never a
    retry. No reader is judged (owner decision of 2026-12-12, option B): the projection runs from the
    state the cell's use left, and its state is the step's. -/
theorem runtimeAliasStep_failure_propagates (project : Nat → EvalM (Option Algorithm)) (owner : Algorithm)
    (target : Expr) (ctx : EvalCtx) (s u t : EvalState) (a : Nat) (e : Error)
    (hcell : (aliasBindingCell owner target ctx).runState s = (.ok a, u))
    (hfail : (project a).runState u = (.error e, t)) :
    (runtimeAliasStepWith project owner target ctx).runState s = (.error e, t) := by
  simp only [runtimeAliasStepWith, bind_run, hcell, hfail]

/-- **Absence ends the chase.** A binding cell that projects NO callable identity makes the alias a
    VALUE VIEW (`terminal`), never a failure and never another chase step. -/
theorem runtimeAliasStep_absence_is_terminal (project : Nat → EvalM (Option Algorithm)) (owner : Algorithm)
    (target : Expr) (ctx : EvalCtx) (s u t : EvalState) (a : Nat)
    (hcell : (aliasBindingCell owner target ctx).runState s = (.ok a, u))
    (hnone : (project a).runState u = (.ok none, t)) :
    (runtimeAliasStepWith project owner target ctx).runState s = (.ok .terminal, t) := by
  simp only [runtimeAliasStepWith, bind_run, hcell, hnone]
  rfl

/-- A supplied identity is passed on unchanged: the chase continues with exactly it. -/
theorem runtimeAliasStep_identity (project : Nat → EvalM (Option Algorithm)) (owner : Algorithm)
    (target : Expr) (ctx : EvalCtx) (s u t : EvalState) (a : Nat) (identity : Algorithm)
    (hcell : (aliasBindingCell owner target ctx).runState s = (.ok a, u))
    (hsome : (project a).runState u = (.ok (some identity), t)) :
    (runtimeAliasStepWith project owner target ctx).runState s = (.ok (.continue identity), t) := by
  simp only [runtimeAliasStepWith, bind_run, hcell, hsome]
  rfl

/-! ## The value view (L-RUN, M4★) -/

/-- The value view is exactly the open body the alias was elaborated from: the same declaration,
    scope, opens and declarations, no parameter, the alias's row as its one output. -/
theorem aliasPropertyView_is_the_open_body (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) :
    (Algorithm.alias p op pr target id reference).aliasPropertyView = .mk p [] op pr [target] id := rfl

/-- **No alias-to-self redispatch.** The value view is never an alias, so no consumer can normalize the
    same unresolved alias again. -/
theorem aliasPropertyView_is_no_alias (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) (q : Option ScopeCtx)
    (op' : List Expr) (pr' : List PropDef) (target' : Expr) (id' : Option PropertyIdentity) (r' : Bool) :
    (Algorithm.alias p op pr target id reference).aliasPropertyView ≠ .alias q op' pr' target' id' r' := by
  simp [Algorithm.aliasPropertyView]

/-- The value view takes no supply: a non-empty supply is the binder's own cardinality failure, and a
    zero-supply invocation binds nothing. -/
theorem aliasPropertyView_takes_no_supply (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) :
    (Algorithm.alias p op pr target id reference).aliasPropertyView.parameterPatterns = [] := rfl

/-- The part of the one declaration rule the view needs. The kind is fixed across all wirings,
    scopes and binding contexts of this declaration. The empty initial table satisfies it. -/
def KindAgrees (a : Algorithm) (cells : List (AliasBindingCellKey × Nat)) : Prop :=
  ∀ entry ∈ cells, entry.1.declaration = a.declarationId → entry.1.carrier = a.isForwardingCarrier

/-- Recording a binding under the alias's own key preserves its kind agreement. -/
theorem KindAgrees.record {a : Algorithm} {cells : List (AliasBindingCellKey × Nat)}
    (h : KindAgrees a cells) (ctx : EvalCtx) (s : EvalState) (addr : Nat) :
    KindAgrees a ((aliasBindingCellKey a ctx s, addr) :: cells) := by
  intro entry he
  rcases List.mem_cons.mp he with rfl | hm
  · exact fun _ => rfl
  · exact h entry hm

/-- A record under the queried key establishes the declaration's kind even when records for
    other declarations or different contexts of this declaration precede it. -/
theorem recordedCarrier_of_lookup {a : Algorithm} {cells : List (AliasBindingCellKey × Nat)}
    (ctx : EvalCtx) (s : EvalState) (addr : Nat) (hk : KindAgrees a cells)
    (hl : lookupAliasCell (aliasBindingCellKey a ctx s) cells = some addr) :
    recordedCarrier? a.declarationId cells = some a.isForwardingCarrier := by
  induction cells with
  | nil => cases hl
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    rw [recordedCarrier?]
    split
    · rename_i he
      exact congrArg some (hk (key, value) List.mem_cons_self he)
    · rename_i he
      have ne : aliasBindingCellKey a ctx s ≠ key := fun eq =>
        he (congrArg AliasBindingCellKey.declaration eq.symm)
      simp only [lookupAliasCell, ne, ↓reduceIte] at hl
      exact ih (fun e hm => hk e (List.mem_cons_of_mem _ hm)) hl

/-- The ordinary one-row view of either kind recovers the same key and reads exactly the
    address recorded there. Nothing is written and no receiver is evaluated. -/
theorem valueViewCell_reads_only (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) (ctx : EvalCtx) (s : EvalState)
    (addr : Nat) (hk : KindAgrees (.alias p op pr target id reference) s.aliasCells)
    (hl : lookupAliasCell (aliasBindingCellKey (.alias p op pr target id reference) ctx s) s.aliasCells = some addr) :
    (valueViewCell? (Algorithm.alias p op pr target id reference).aliasPropertyView ctx).runState s
      = (.ok (some addr), s) := by
  have hc : recordedCarrier? id s.aliasCells = some (!reference) := recordedCarrier_of_lookup ctx s addr hk hl
  simp only [Algorithm.aliasPropertyView, valueViewCell?, bind_run, get_run, hc, Option.bind_some,
    Bool.not_not, hl]
  rfl

/-- **The view reads the original binding cell.** A successful non-parameter projection's cell
    lookup or establishment suffices. The two owner searches must be valid at that use, as for
    `aliasBindingCell_canonical`. No hypothesis assumes the view has found the address. -/
theorem valueView_reads_the_binding_cell (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) (ctx : EvalCtx) (s t : EvalState)
    (addr : Nat) (hnp : ∀ n, target ≠ .param n)
    (hv : KatLang.OwnerContextStability.OwnerSearchValid p s)
    (hi : KatLang.InnerPropertyLifetime.InvocationSearchValid p s)
    (hk : KindAgrees (.alias p op pr target id reference) s.aliasCells)
    (h : (aliasBindingCell (.alias p op pr target id reference) target ctx).runState s = (.ok addr, t)) :
    (valueViewCell? (Algorithm.alias p op pr target id reference).aliasPropertyView ctx).runState t
      = (.ok (some addr), t) := by
  let a := Algorithm.alias p op pr target id reference
  have stable := aliasBindingCellKey_stable a ctx (aliasBindingCell_run_extends a target ctx s t addr hnp h) hv hi
  cases hl : lookupAliasCell (aliasBindingCellKey a ctx s) s.aliasCells with
  | some old =>
    rw [aliasBindingCell_recorded a target ctx s old hnp hl] at h
    cases h
    exact valueViewCell_reads_only p op pr target id reference ctx s _ hk hl
  | none =>
    obtain ⟨c, u, _, _, hcells, _, hrun⟩ := aliasBindingCell_establishes a target ctx s hnp hl
    rw [hrun] at h
    cases h
    apply valueViewCell_reads_only
    · exact (show KindAgrees a u.aliasCells from hcells.symm ▸ hk).record ctx s _
    · rw [stable]
      simp [lookupAliasCell]

/-- The actual zero-supply body demands that address after minting its empty binding context.
    There is no invocation of the ordinary body's rows. -/
theorem valueView_zero_supply (rec : EvalRec) (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) (addr : Nat) (hk : KindAgrees (.alias p op pr target id reference) s.aliasCells)
    (hl : lookupAliasCell (aliasBindingCellKey (.alias p op pr target id reference) ctx s) s.aliasCells = some addr) :
    (EvalBody.evalNeedUserSupplyOutput rec
      (Algorithm.alias p op pr target id reference).aliasPropertyView [] ctx env).runState s =
    (rec.demandNeedRecursive addr).runState { s with nextBindingContext := s.nextBindingContext + 1 } := by
  let t := { s with nextBindingContext := s.nextBindingContext + 1 }
  have view := valueViewCell_reads_only p op pr target id reference ctx t addr hk (by
    rw [aliasBindingCellKey_activations _ ctx (s := t) (t := s) rfl]
    exact hl)
  have head : (withNestedMissingOutput (EvalBody.bindUserHead rec [] [])).runState s = (.ok (some []), s) := rfl
  have mint : (needBindingContext ctx []).runState s =
      (.ok { ctx with bindingContext := s.nextBindingContext,
                      needEnv := [] ++ ctx.needEnv.filter (fun entry => !([] : List Ident).contains entry.fst) }, t) := rfl
  unfold EvalBody.evalNeedUserSupplyOutput
  simp only [aliasPropertyView_takes_no_supply, List.map_nil, bind_run, head,
    show (Algorithm.alias p op pr target id reference).aliasPropertyView.output.isEmpty = false from rfl,
    Bool.false_eq_true, ↓reduceIte, mint, view]
  rfl

/-- **A runtime reference is its own open namespace (OD-C).** A transparent reference whose row is a
    parameter has no static path: `openStructure` returns it unchanged — its own, empty, namespace; nothing
    is opened dynamically. -/
theorem runtime_reference_opens_itself (fuel : Nat) (ctx : EvalCtx) (p : Option ScopeCtx) (op : List Expr)
    (pr : List PropDef) (x : Ident) (id : Option PropertyIdentity) (s : EvalState) :
    (openStructure (fuel + 1) ctx (.alias p op pr (.param x) id true)).runState s
      = (.ok (.alias p op pr (.param x) id true), s) := by
  simp only [openStructure, Expr.staticAliasPath?]
  rfl

end KatLang.RuntimeAliasLaws
