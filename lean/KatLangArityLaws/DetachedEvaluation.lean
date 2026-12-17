import KatLang
import KatLangArityLaws.MemberAdmission

open KatLang

/-!
# Lexical-only reads, accessibility and the zero-argument access

EXPOSURE IS STATIC (owner decision 2026-12-12, option B with B1 (ii)). It decides who may read a member
(`memberAccessible?`) and how long its value lives (`zeroArgPropertyCacheKey`). An exported calculation inherits nothing
from its reader: `EvalBody.evalZeroArgPropertyAccessCounted` runs every request of an exported binding in
`EvalCtx.enterExportedCalculation` (no inherited need cell, a binding context of its own) with no values. The decision
replaces EXPORTED-DETACHED (November 2026), the returned-callables rule (2026-11-27), Option K (2026-12-06) and the
reuse judgment of retained cells (ledger row R-1). The laws of detachment that stood here are retired with the rule and
listed in the ledger (§ Retired frozen claims, 2026-12-13). The bookkeeping that stayed inert after the decision — the
watermark and detached owners of `EvalCtx`, and the input records of retained cells with their notes — was removed from
the model on 2026-12-13, and with it the laws here that stated or assumed it (the watermark test, the notes of a
local-only read). No Lean-checked replacement is written (owner decision of 2026-12-08): the executable model and the
replay are the evidence.

What stays proved here, over the production definitions of `KatLang.lean`:

* § 1 **Captured reads are lexical-only.** The classifier's outcomes (`captured_own_of_head`,
  `captured_own_without_owner`, `captured_activation`, `captured_unavailable_static`, and its inverse
  `captured_activation_inv`); the lookup of an unavailable parameter — one whose lexical owner has no activation — is
  the `unknownName` REFUSAL in the state it started from (`unavailable_lookup_refused`), and so is every executed
  operation on the written occurrence: its VALUE read (`detached_param_read_refused`, with the static-owner case
  `static_owner_read_refused`; `unavailable_context_refused`), its direct TRANSPORT as a supplied computation
  (`unavailable_transport_refused` — nothing is allocated), its CALLABLE projection (`unavailable_projection_refused`),
  the lookup of its cell (`unavailable_cell_lookup_refused`, `unavailable_cell_test_refused`), a spread of it
  (`unavailable_spread_refused`) and a parameter-row alias's binding cell (`unavailable_alias_row_refused`). An `own`
  name reads the context's tiers (`own_reads_the_context`, `own_transport_uses_the_context`: the host/free-parameter
  lookup), and an available one is read through its activation (`activation_reads_the_record`) and transports its
  existing cell without allocating, demanding or changing the state (`available_transport_is_lazy`).
  **`captured_read_is_lexical`**: whenever a level of the head's lexical chain binds the name, the outcome of the
  read's lookup is a function of that chain and the state — the same refusal, or the same tiers — and the context's
  own need tier, binding context and value environment take no part.
* § 2 **Accessibility.** An exported member is accessible everywhere (`exported_member_accessible`).
* § 3 **The zero-argument access.** A local-only request is the publication law in its own context and values
  (`local_only_access_is_attached`, `local_only_invocation_is_attached`).
  **`exported_request_ignores_reader_tiers`**: two readers that differ only in their need tier and value environment
  issue THE SAME request of an exported binding.

NOT claimed here (ledger row E-22): a whole-evaluator non-interference theorem — that an exported request's outcome
does not depend on its reader. Its entry replaces the reader's binding context by definition
(`EvalCtx.bindParameters`); nothing here states more. Nor is the front end's classification itself modelled:
exposure stays an input. C# mirrors the rule (`Evaluator.EnterExportedCalculation`, `Evaluator.CapturedParameterActivation`,
`Evaluator.IsAccessibleFrom`); `DetachedExportedEvaluationTests` and the host-built `HostParentDifferential` guards run
both sides.
-/

namespace KatLang.DetachedEvaluation

theorem bind_run {α β : Type} (m : EvalM α) (f : α → EvalM β) (s : EvalState) :
    (m >>= f).runState s =
      (match m.runState s with
       | (.ok a, next) => (f a).runState next
       | (.error e, next) => (.error e, next)
       | (.incomplete, next) => (.incomplete, next)) :=
  EvalM.bind_runState m f s

theorem get_run (s : EvalState) : (get : EvalM EvalState).runState s = (.ok s, s) := rfl
theorem pure_run {α : Type} (a : α) (s : EvalState) : (pure a : EvalM α).runState s = (.ok a, s) := rfl
theorem throw_run {α : Type} (e : Error) (s : EvalState) :
    (throw e : EvalM α).runState s = (.error e, s) := rfl

/-! ## 1. Captured reads are lexical-only -/

/-- The head binds the name itself: the read uses the context's own tiers. -/
theorem captured_own_of_head (name : Ident) (ctx : EvalCtx) (site : Algorithm) (scope : ScopeCtx)
    (hhead : ctx.head? = some site) (hscope : siteScope? ctx = some scope)
    (hown : site.params.contains name = true) :
    capturedParameter name ctx = .own := by
  simp only [capturedParameter, hhead, hscope, hown, ite_true]

/-- No level of the head's lexical chain binds the name: the read uses the context's own tiers. -/
theorem captured_own_without_owner (name : Ident) (ctx : EvalCtx) (site : Algorithm) (scope : ScopeCtx)
    (hhead : ctx.head? = some site) (hscope : siteScope? ctx = some scope)
    (hnot : site.params.contains name = false)
    (hnone : (scope.parent >>= fun parent => requiredParameterOwner? parent name) = none) :
    capturedParameter name ctx = .own := by
  simp only [capturedParameter, hhead, hscope, hnot, hnone]
  rfl

/-- The lexical owner is activated: the read uses its activation. -/
theorem captured_activation (name : Ident) (ctx : EvalCtx) (site : Algorithm) (scope owner : ScopeCtx)
    (id : Nat)
    (hhead : ctx.head? = some site) (hscope : siteScope? ctx = some scope)
    (hnot : site.params.contains name = false)
    (hown : (scope.parent >>= fun parent => requiredParameterOwner? parent name) = some owner)
    (hid : owner.activation = some id) :
    capturedParameter name ctx = .activation id := by
  simp only [capturedParameter, hhead, hscope, hnot, hown, hid]
  rfl

/-- The lexical owner is STATIC (no activation): the name is unbound at the site. -/
theorem captured_unavailable_static (name : Ident) (ctx : EvalCtx) (site : Algorithm) (scope owner : ScopeCtx)
    (hhead : ctx.head? = some site) (hscope : siteScope? ctx = some scope)
    (hnot : site.params.contains name = false)
    (hown : (scope.parent >>= fun parent => requiredParameterOwner? parent name) = some owner)
    (hid : owner.activation = none) :
    capturedParameter name ctx = .unavailable := by
  simp only [capturedParameter, hhead, hscope, hnot, hown, hid]
  rfl

/-- THE INVERSE of `captured_activation`: a read that uses an activation has a lexical owner — the
    nearest level of the site scope's parent chain binding the name — that carries exactly that
    activation; and the head does not bind the name itself. -/
theorem captured_activation_inv (name : Ident) (ctx : EvalCtx) (id : Nat)
    (h : capturedParameter name ctx = .activation id) :
    ∃ site scope parent owner, ctx.head? = some site ∧ siteScope? ctx = some scope
      ∧ site.params.contains name = false ∧ scope.parent = some parent
      ∧ requiredParameterOwner? parent name = some owner ∧ owner.activation = some id := by
  unfold capturedParameter at h
  cases hh : ctx.head? with
  | none => rw [hh] at h; cases h
  | some site =>
    cases hs : siteScope? ctx with
    | none => rw [hh, hs] at h; cases h
    | some scope =>
      rw [hh, hs] at h
      dsimp only at h
      cases hp : site.params.contains name with
      | true => rw [hp] at h; cases h
      | false =>
        rw [hp] at h
        cases hpar : scope.parent with
        | none => rw [hpar] at h; cases h
        | some parent =>
          rw [hpar] at h
          cases ho : requiredParameterOwner? parent name with
          | none =>
            have : (some parent >>= fun parent => requiredParameterOwner? parent name) = none := ho
            simp only [Bool.false_eq_true, ite_false, this] at h
            cases h
          | some owner =>
            have hbind : (some parent >>= fun parent => requiredParameterOwner? parent name) = some owner := ho
            simp only [Bool.false_eq_true, ite_false, hbind] at h
            cases ha : owner.activation with
            | none => rw [ha] at h; cases h
            | some i =>
              rw [ha] at h
              simp only [CapturedParameter.activation.injEq] at h
              subst h
              exact ⟨site, scope, parent, owner, rfl, rfl, hp, hpar, ho, ha⟩

/-- **The lookup of an unavailable parameter is REFUSED**: `unknownName`, in the state the lookup
    started from. No state is read and none changes. -/
theorem unavailable_lookup_refused (name : Ident) (ctx : EvalCtx) (s : EvalState)
    (h : capturedParameter name ctx = .unavailable) :
    (capturedParameterActivation? name ctx).runState s = (.error (Error.unknownName name), s) := by
  simp only [capturedParameterActivation?, h]
  rfl

/-- An `own` read uses no activation. -/
theorem own_reads_the_context (name : Ident) (ctx : EvalCtx) (s : EvalState)
    (h : capturedParameter name ctx = .own) :
    (capturedParameterActivation? name ctx).runState s = (.ok none, s) := by
  simp only [capturedParameterActivation?, h]
  rfl

/-- An `activation` read uses the recorded activation, read from the state, and changes no state. -/
theorem activation_reads_the_record (name : Ident) (ctx : EvalCtx) (s : EvalState) (id : Nat)
    (h : capturedParameter name ctx = .activation id) :
    (capturedParameterActivation? name ctx).runState s = (.ok s.lexicalActivations[id]?, s) := by
  simp only [capturedParameterActivation?, h, bind_run, get_run, pure_run]

/-- An unavailable parameter has NO read context: the refusal, before any tier is consulted. -/
theorem unavailable_context_refused (name : Ident) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (h : capturedParameter name ctx = .unavailable) :
    (parameterContext name ctx env).runState s = (.error (Error.unknownName name), s) := by
  simp only [parameterContext, bind_run, unavailable_lookup_refused name ctx s h]

/-- **`detached_param_read_refused`.** The VALUE read of a parameter that is unavailable at the
    site — its lexical owner has no activation — is `unknownName`, in the
    state the read started from: nothing is demanded, evaluated or written, and the context's own
    tiers are never consulted, whatever they bind under that name. -/
theorem detached_param_read_refused (rec : EvalRec) (name : Ident) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) (h : capturedParameter name ctx = .unavailable) :
    (EvalBody.evalCounted rec (.param name) ctx env).runState s = (.error (Error.unknownName name), s) := by
  show ((do
      let (ctx, env) <- parameterContext name ctx env
      if let some address := lookupAssoc name ctx.needEnv then
        return <- rec.demandNeedRecursive address
      match env.lookup name with
      | some v => pure (v, Result.valueCount v)
      | none => .error (Error.unknownName name)) : EvalM CountedResult).runState s = _
  simp only [bind_run, unavailable_context_refused name ctx env s h]

/-- The static case: a read through an owner that no call of it activated is `unknownName` — it is
    no longer answered by a dynamically live caller's binding of the same name. -/
theorem static_owner_read_refused (rec : EvalRec) (name : Ident) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) (site : Algorithm) (scope owner : ScopeCtx)
    (hhead : ctx.head? = some site) (hscope : siteScope? ctx = some scope)
    (hnot : site.params.contains name = false)
    (hown : (scope.parent >>= fun parent => requiredParameterOwner? parent name) = some owner)
    (hid : owner.activation = none) :
    (EvalBody.evalCounted rec (.param name) ctx env).runState s = (.error (Error.unknownName name), s) :=
  detached_param_read_refused rec name ctx env s
    (captured_unavailable_static name ctx site scope owner hhead hscope hnot hown hid)

/-- **The TRANSPORT of an unavailable parameter is refused.** Supplying the written parameter
    directly — as an argument, a callee, a link receiver or an alias row, each through the ONE
    supplier — is `unknownName` in the state the supply started from: NOTHING is allocated, and the
    refusal does not wait for a demand, so a receiver that ignores the argument (`Ignore(y)`) is
    refused all the same. (A supplied computation that merely CONTAINS the parameter, `F(y + 1)`,
    stays a suspended cell: `supply_nonparameter`.) -/
theorem unavailable_transport_refused (name : Ident) (caller : EvalCtx) (values : ValEnv) (s : EvalState)
    (h : capturedParameter name caller = .unavailable) :
    (supplyNeed (.param name) caller values).runState s = (.error (Error.unknownName name), s) := by
  simp only [supplyNeed, bind_run, unavailable_lookup_refused name caller s h]

/-- **The CALLABLE projection of an unavailable parameter is refused**: `unknownName`, never the
    absence a usable valueless binding reports and never a caller's callable. The projector is
    never run. So invoking such a parameter (`y(5)`) reports the unavailable NAME, not a missing
    callable capability. -/
theorem unavailable_projection_refused (project : Nat → EvalM (Option Algorithm)) (name : Ident)
    (ctx : EvalCtx) (s : EvalState) (h : capturedParameter name ctx = .unavailable) :
    (projectParameterWith project name ctx).runState s = (.error (Error.unknownName name), s) := by
  simp only [projectParameterWith, bind_run, unavailable_lookup_refused name ctx s h]

/-- The lookup of the cell an unavailable parameter would hold is refused (the written-callee
    origin, a parameter-row alias's own cell). -/
theorem unavailable_cell_lookup_refused (name : Ident) (caller : EvalCtx) (s : EvalState)
    (h : capturedParameter name caller = .unavailable) :
    (parameterNeedAddress? name caller).runState s = (.error (Error.unknownName name), s) := by
  simp only [parameterNeedAddress?, bind_run, unavailable_lookup_refused name caller s h]

/-- The supplied-cell test of an unavailable parameter receiver is refused (the `string` intrinsic's
    receiver read). -/
theorem unavailable_cell_test_refused (name : Ident) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (h : capturedParameter name ctx = .unavailable) :
    (hasSuppliedParameterCell (.param name) ctx env).runState s = (.error (Error.unknownName name), s) := by
  simp only [hasSuppliedParameterCell, bind_run, unavailable_context_refused name ctx env s h]

/-- A spread of an unavailable parameter is refused where its known slice is looked up. -/
theorem unavailable_spread_refused (name : Ident) (caller : EvalCtx) (s : EvalState)
    (h : capturedParameter name caller = .unavailable) :
    (spreadCollectorSlice? (.param name) caller).runState s = (.error (Error.unknownName name), s) := by
  simp only [spreadCollectorSlice?, bind_run, unavailable_cell_lookup_refused name caller s h]

/-- A PARAMETER-ROW alias whose row is unavailable in the alias's own head context has no binding
    cell: establishing it is the transport refusal, and nothing is recorded. -/
theorem unavailable_alias_row_refused (wired : Algorithm) (name : Ident) (ctx : EvalCtx) (s : EvalState)
    (h : capturedParameter name (ctx.push wired) = .unavailable) :
    (aliasBindingCell wired (.param name) ctx).runState s = (.error (Error.unknownName name), s) :=
  unavailable_transport_refused name (ctx.push wired) [] s h

/-- AN ABSENT LEXICAL OWNER KEEPS THE CONTEXT LOOKUP: an `own` parameter — the head's own, or one no
    level of its lexical chain binds (a builtin wrapper's argument, a host-built free parameter) —
    is supplied from the context's own need tier: its cell when the tier binds it. -/
theorem own_transport_uses_the_context (name : Ident) (caller : EvalCtx) (values : ValEnv) (s : EvalState)
    (address : Nat) (h : capturedParameter name caller = .own)
    (hbound : lookupAssoc name caller.needEnv = some address) :
    (supplyNeed (.param name) caller values).runState s = (.ok address, s) := by
  have hc : (capturedParameterActivation? name caller).runState s = (.ok none, s) := by
    simp only [capturedParameterActivation?, h]
    rfl
  simp only [supplyNeed, bind_run, hc, Option.map_none, Option.getD_none, hbound]
  rfl

/-- AVAILABLE CELLS TRANSPORT LAZILY: a parameter whose lexical owner is activated and binds it is
    supplied as that activation's existing cell — nothing is allocated, demanded or projected, and the
    state does not change. -/
theorem available_transport_is_lazy (name : Ident) (caller : EvalCtx) (values : ValEnv) (s : EvalState)
    (id address : Nat) (activation : ParameterActivation)
    (h : capturedParameter name caller = .activation id)
    (hrecord : s.lexicalActivations[id]? = some activation)
    (hbound : lookupAssoc name activation.needs = some address) :
    (supplyNeed (.param name) caller values).runState s = (.ok address, s) := by
  have hc := activation_reads_the_record name caller s id h
  rw [hrecord] at hc
  simp only [supplyNeed, bind_run, hc, Option.map_some, Option.getD_some, hbound]
  rfl

/-- The classifier reads the context's call stack and head scope only. -/
theorem capturedParameter_ignores_tiers (name : Ident) (ctx : EvalCtx) (needs : NeedEnv) (binding : Nat) :
    capturedParameter name { ctx with needEnv := needs, bindingContext := binding } = capturedParameter name ctx :=
  rfl

/-- **`captured_read_is_lexical`.** Whenever a level of the head's lexical chain binds the name
    (and the head does not bind it itself), the outcome of its read's lookup (`parameterContext`)
    is a function of that chain and the state: the reading context's OWN need tier, binding context and
    value environment take no part. Two readers that differ only in those are BOTH refused with
    `unknownName` — the owner has no activation — or obtain the SAME tiers, the owner activation's, and
    leave the state as it was. This is the statement the E-18 premise `ParamRowOwned` (`NavigationContract`)
    asked of a parameter-row alias, now a property of every captured read: an owner that is not activated
    yields the refusal (`captured_unavailable_static`) instead of the chasing context's binding. -/
theorem captured_read_is_lexical (name : Ident) (ctx : EvalCtx) (env env' : ValEnv) (needs' : NeedEnv)
    (binding' : Nat) (s : EvalState) (site : Algorithm) (scope owner : ScopeCtx)
    (hhead : ctx.head? = some site) (hscope : siteScope? ctx = some scope)
    (hnot : site.params.contains name = false)
    (hown : (scope.parent >>= fun parent => requiredParameterOwner? parent name) = some owner)
    (hvalid : ∀ id, owner.activation = some id → id < s.lexicalActivations.size) :
    ((parameterContext name ctx env).runState s = (.error (Error.unknownName name), s)
      ∧ (parameterContext name { ctx with needEnv := needs', bindingContext := binding' } env').runState s =
          (.error (Error.unknownName name), s))
    ∨ ∃ tier values t,
      (parameterContext name ctx env).runState s = (.ok ({ ctx with needEnv := tier }, values), t)
      ∧ (parameterContext name { ctx with needEnv := needs', bindingContext := binding' } env').runState s =
          (.ok ({ ctx with needEnv := tier, bindingContext := binding' }, values), t) := by
  cases hid : owner.activation with
  | none =>
    have hu := captured_unavailable_static name ctx site scope owner hhead hscope hnot hown hid
    refine .inl ⟨unavailable_context_refused name ctx env s hu, ?_⟩
    exact unavailable_context_refused name _ env' s (by rw [capturedParameter_ignores_tiers]; exact hu)
  | some id =>
    have ha := captured_activation name ctx site scope owner id hhead hscope hnot hown hid
    have ha' : capturedParameter name { ctx with needEnv := needs', bindingContext := binding' } = .activation id := by
      rw [capturedParameter_ignores_tiers]; exact ha
    have hlt := hvalid id hid
    have hget : s.lexicalActivations[id]? = some s.lexicalActivations[id] := by
      simp [hlt]
    refine .inr ⟨s.lexicalActivations[id].needs, s.lexicalActivations[id].values, s, ?_, ?_⟩
    · simp only [parameterContext, bind_run, activation_reads_the_record name ctx s id ha, hget]
      rfl
    · simp only [parameterContext, bind_run, activation_reads_the_record name _ s id ha', hget]
      rfl

/-! ## 2. Accessibility -/

/-- An exported member is accessible everywhere: it requires no input. -/
theorem exported_member_accessible (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    (h : p.exposure = .exported) : memberAccessible? ctx container p = true := by
  simp [memberAccessible?, KatLang.MemberAdmission.admit_exported ctx container p h]

/-! ## 3. The zero-argument access -/

/-- A local-only request is the publication law in its own context and values: no read of it is refused up front,
    and nothing is noted (the input records of retained cells, ledger R-1, were removed on 2026-12-13). -/
theorem local_only_access_is_attached (rec : EvalRec) (accessKind : ZeroArgPropertyAccessKind)
    (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest)
    (hlocal : binding.exposure.isExported = false) :
    EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm ctx env request =
      EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env request := by
  simp only [EvalBody.evalZeroArgPropertyAccessCounted, hlocal, Bool.false_eq_true, ite_false]

/-- An explicit invocation of a local-only binding is its own fresh calculation. -/
theorem local_only_invocation_is_attached (rec : EvalRec) (accessKind : ZeroArgPropertyAccessKind)
    (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (calleeName : String) (hlocal : binding.exposure.isExported = false) :
    EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm ctx env (.invoke calleeName) =
      EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env (.invoke calleeName) :=
  local_only_access_is_attached rec accessKind owner binding resolvedAlgorithm ctx env (.invoke calleeName) hlocal

/-- **`exported_request_ignores_reader_tiers`.** Two readers that differ only in their inherited
    need tier and value environment issue THE SAME request of an exported binding: the same
    program, hence the same outcome, state, charges and publication from every state. The
    dynamic-scoping channel — a caller's bindings reaching an exported body through the inherited
    tiers — is closed by construction: the request enters `EvalCtx.enterExportedCalculation` with no values.
    (A whole-evaluator statement that the outcome does not depend on the reader is not claimed: ledger row E-22.) -/
theorem exported_request_ignores_reader_tiers (rec : EvalRec) (accessKind : ZeroArgPropertyAccessKind)
    (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx)
    (env env' : ValEnv) (needs' : NeedEnv) (request : ZeroArgPropertyRequest)
    (h : binding.exposure.isExported = true) :
    EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm
        { ctx with needEnv := needs' } env' request =
      EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm ctx env request := by
  simp only [EvalBody.evalZeroArgPropertyAccessCounted, h, ite_true] <;> rfl

end KatLang.DetachedEvaluation
