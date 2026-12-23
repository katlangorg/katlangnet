import KatLangArityLaws.AliasKind

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.AdmittedSet
open KatLang.AliasPreparation KatLang.HeapInsertionCellsBorn KatLang.HeapInsertionProbeSettles
open KatLang.MemberStability KatLang.OwnerContextStability KatLang.InnerPropertyLifetime
open KatLang.PlanConservativity (ok_of_bind)

/-!
# E-20. A later reader of a returned alias view

Invert a completed chase, including static hops and successful projections of
intermediate identities. Its value view came from a particular binding operation
and an absent callable. The declaration lookup recovers the kind only. The
second lookup must still use the right structural scope and lifetime.
-/

namespace KatLang.RuntimeAliasLaws

variable {e : Expr} {id : Option PropertyIdentity} {r : Bool} {s t : EvalState}
    {p q : Option ScopeCtx} {op : List Expr} {pr : List PropDef} {target : Expr}
    {ctx reader : EvalCtx} {addr : Nat} {follow project : Bool}
    {visited : List AliasChaseKey} {last : Option (Algorithm × PropDef)} {start : Algorithm}

/-! ## Recover the terminal operation from the result alone -/

/-- A completed step can use the lower fuel answers restricted to prepared
    requests. The birth contract's dialogue theorem guarantees every request
    actually made is in that domain. Thus inversion of a recursive success
    supplies both its precondition and a strictly smaller fuel witness. -/
private theorem prepared_step {c : EvalCall} {x : c.Ret} {n : Nat}
    (hp : (preparedContract e).Pre c s)
    (hr : (evalFuel (n + 1) c).runState s = (.ok x, t)) :
    ∃ rec : EvalRec, (evalStep rec c).runState s = (.ok x, t) ∧
      ∀ (call : EvalCall) (before : EvalState) (y : call.Ret) (after : EvalState),
        (rec call).runState before = (.ok y, after) →
        (preparedContract e).Pre call before ∧
        (evalFuel n call).runState before = (.ok y, after) ∧
        (evalUnbounded call).runState before = (.ok y, after) := by
  classical
  let P := (preparedContract e).Pre
  let rec' : EvalRec := fun call => ⟨fun st =>
    if P call st then (evalFuel n call).runState st else (.incomplete, st)⟩
  have inside := (preparedContract e).asks (@BornPass.bornContract_body (domain e))
    (fun c s _ => ⟨outsideInv, @bornContract_refuses (domain e) c s⟩)
    evalUnbounded (prepared_production e) c s trivial hp
  have agree : ∀ d : Dialogue c.Ret, Asks evalUnbounded P d → d.run rec' = d.run (evalFuel n) := by
    intro d
    induction d with
    | done => exact fun _ => rfl
    | ask call st k ih =>
      intro h
      have eq : (rec' call).runState st = (evalFuel n call).runState st := ite_eq_left h.1
      simp only [Dialogue.run, eq]
      split
      · rfl
      · rename_i complete
        have hprod := (evalFuel_approx_production n call st).resolve_left
          (completes_of_not_incomplete (Bool.eq_false_iff.mpr complete))
        rw [hprod] at complete ⊢
        exact ih _ (h.2 (Bool.eq_false_iff.mpr complete))
  refine ⟨rec', ?_, ?_⟩
  · rw [← body_run, agree _ inside, body_run]
    rw [evalFuel_succ] at hr
    by_cases h : ((evalStep (evalFuel n) c).runState s).1 = .incomplete
    · rw [normalize_of_incomplete _ s h] at hr
      cases hr
    · rwa [normalize_of_complete _ s h] at hr
  · intro call st y after hy
    simp only [rec'] at hy
    split at hy
    · rename_i h
      exact ⟨h, hy, ((production_completes_iff call st _).2
        ⟨n, hy, (evalFuel_completes_iff _ _ _).2 (by rw [hy]; nofun)⟩).1⟩
    · cases hy

/-- The chase never manufactures a view from a static terminal, a cycle,
    or a projection error. It returns with the state of the last projection. -/
def ViewOrigin (a : Algorithm) (row : Expr) (caller : EvalCtx) (exit : EvalState) : Prop :=
  ∃ before after address, BindingLookup a row caller before ∧
    (aliasBindingCell a row caller).runState before = (.ok address, after) ∧
    (projectNeedCallable address).runState after = (.ok none, exit)

private theorem fuel_view_origin (he : AdmittedReceived e) (n : Nat)
    (hp : (preparedContract e).Pre (.resolveAliasChase follow project start ctx visited last) s)
    (hr : (evalFuel n (.resolveAliasChase follow project start ctx visited last)).runState s =
      (.ok (.valueView (.alias p op pr target id r)), t)) :
    ViewOrigin (.alias p op pr target id r) target ctx t := by
  induction n generalizing start visited last s with
  | zero => cases hr
  | succ n ih =>
    obtain ⟨rec, step, child⟩ := prepared_step hp hr
    change (EvalBody.resolveAliasChase rec follow project start ctx visited last).runState s = _ at step
    cases start with
    | alias par opens props row decl ref =>
      simp only [EvalBody.resolveAliasChase] at step
      split at step
      · cases step
      split at step
      · cases step
      obtain ⟨runtime, before, route, step⟩ := ok_of_bind step
      split at step
      · split at step
        · cases step
        obtain ⟨outcome, exit, projected, step⟩ := ok_of_bind step
        cases outcome with
        | terminal =>
          cases step
          unfold runtimeAliasStepWith at projected
          obtain ⟨address, after, cell, projected⟩ := ok_of_bind projected
          obtain ⟨result, final, proj, done⟩ := ok_of_bind projected
          cases result with
          | some => cases done
          | none =>
            cases done
            have bound := chase_binding he hp
            have hrouted := (child (.aliasStepIsRuntime _ _ _ _) _ _ _ route).2.2
            dsimp only at bound
            unfold aliasStepIsRuntime at bound
            rw [hrouted] at bound
            exact ⟨before, after, address, bound.2.1, cell,
              (child (.projectNeedCallable address) _ _ _ proj).2.2⟩
        | «continue» identity =>
          have next := child (.resolveAliasChase follow project identity ctx _ none) _ _ _ step
          exact ih next.1 next.2.1
      · obtain ⟨next, _, _, step⟩ := ok_of_bind step
        have h := child (.resolveAliasChase follow project next.alg ctx _ _) _ _ _ step
        exact ih h.1 h.2.1
    | _ => cases step

theorem chase_view_origin (he : AdmittedReceived e)
    (hp : (preparedContract e).Pre (.resolveAliasChase follow project start ctx visited last) s)
    (hr : (resolveAliasChase follow project start ctx visited last).runState s =
      (.ok (.valueView (.alias p op pr target id r)), t)) :
    ViewOrigin (.alias p op pr target id r) target ctx t := by
  unfold resolveAliasChase at hr
  obtain ⟨n, run, _⟩ := (production_completes_iff _ _ _).1
    ⟨hr, by unfold ProductionCompletes; rw [hr]; nofun⟩
  exact fuel_view_origin he n hp run

/-- The projecting invocation chase's actual caller returns this ordinary
    view. This equation makes no claim that anyone subsequently invokes it. -/
theorem invocation_returns_view {a : Algorithm}
    (hr : (resolveAliasChase true true start ctx [] none).runState s = (.ok (.valueView a), t)) :
    (resolveAliasTarget start ctx).runState s = (.ok a.aliasPropertyView, t) := by
  let c := EvalCall.resolveAliasTarget start ctx
  have step : (evalStep evalUnbounded c).runState s = (.ok a.aliasPropertyView, t) := by
    change (EvalBody.resolveAliasTarget evalUnbounded start ctx).runState s = _
    unfold resolveAliasChase at hr
    rw [EvalBody.resolveAliasTarget, EvalM.bind_runState, EvalRec.resolveAliasChase, hr]
    rfl
  exact (production_folds c s (by unfold ProductionCompletes; rw [step]; nofun)).trans step

/-- A supplied parameter transports its own cell. A view with no record
    for this declaration finds no table address, even after other calls.
    Table absence is explicit here. Kind agreement alone cannot prove it. -/
theorem parameter_view (name : Ident) (activation : Option ParameterActivation)
    (hact : (capturedParameterActivation? name (ctx.push (.alias p op pr (.param name) id r))).runState s =
      (.ok activation, s))
    (hfind : lookupAssoc name (activation.map ParameterActivation.needs |>.getD ctx.needEnv) = some addr)
    (absent : recordedCarrier? id t.aliasCells = none) (reader : EvalCtx) :
    let a := Algorithm.alias p op pr (.param name) id r
    (aliasBindingCell a (.param name) ctx).runState s = (.ok addr, s) ∧
    (valueViewCell? a.aliasPropertyView reader).runState t = (.ok none, t) := by
  intro a
  refine ⟨aliasBindingCell_parameter_transport a name ctx s activation addr hact hfind, ?_⟩
  simp only [a, Algorithm.aliasPropertyView, valueViewCell?, EvalM.bind_runState, CallPlan.get_run, absent,
    Option.bind_none]
  rfl

/-! ## Identity across readers -/

/-- Compare the two declaring scopes without activation indices. The declaration
    and reference bit are shared explicitly. This includes host and component marks
    and the property owner's identity, even when rebuilt lists happen to agree. -/
theorem reader_scope (h : p.map ScopeCtx.declaration = q.map ScopeCtx.declaration) :
    aliasBindingCellScopeKey (.alias p op pr target id r) =
    aliasBindingCellScopeKey (.alias q op pr target id r) := by
  cases p <;> cases q
  · rfl
  · cases h
  · cases h
  · rename_i a b
    have same : a.declaration = b.declaration := Option.some.inj h
    rw [← aliasBindingCellScopeKey_declaration a, ← aliasBindingCellScopeKey_declaration b, same]

/-- Exposure selects which owner matters. For a local-only cell the reader
    supplies a context only where the chain itself has none. -/
def SameLifetime (a b : Algorithm) (first later : EvalCtx) (st : EvalState) : Prop :=
  (aliasCellIsExported a st = true ∧ aliasCellIsExported b st = true ∧
    propertyOwnerInvocation a.parent st = propertyOwnerInvocation b.parent st) ∨
  (aliasCellIsExported a st = false ∧ aliasCellIsExported b st = false ∧
    (propertyOwnerBindingContext a.parent st).getD first.bindingContext =
    (propertyOwnerBindingContext b.parent st).getD later.bindingContext)

theorem reader_key (scope : p.map ScopeCtx.declaration = q.map ScopeCtx.declaration)
    (life : SameLifetime (.alias p op pr target id r) (.alias q op pr target id r) ctx reader t) :
    aliasBindingCellKey (.alias p op pr target id r) ctx t =
    aliasBindingCellKey (.alias q op pr target id r) reader t := by
  rcases life with ⟨ha, hb, hi⟩ | ⟨ha, hb, hc⟩
  · exact aliasBindingCellKey_exported_same_invocation _ _ _ _ _ _ ha hb (reader_scope scope) hi
  · unfold aliasBindingCellKey
    rw [reader_scope scope, aliasCell_local_only_unchanged _ _ _ ha, aliasCell_local_only_unchanged _ _ _ hb, hc]

/-- No reader restriction for an inline carrier in its wiring. In a call
    there is always a declaring context, outside calls the run owns it. -/
theorem inline_readers {a : Algorithm} (h : InlineCarrier a) (ctx reader : EvalCtx) (t : EvalState) :
    SameLifetime a a ctx reader t := by
  have hexp := aliasCellIsExported_inline a t h
  cases hi : propertyOwnerInvocation a.parent t with
  | none =>
    rw [hi] at hexp
    exact .inl ⟨hexp, hexp, rfl⟩
  | some n =>
    rw [hi] at hexp
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (owner_context_of_invocation a.parent t hi)
    exact .inr ⟨hexp, hexp, by rw [hm]; rfl⟩

/-- For a property-less transparent reference the reader's binding context
    matters precisely on the fallback. Forwarding can keep the original caller. -/
theorem reference_readers (h : aliasOwnProperty? (.alias p op pr target id true) = none)
    (ctx reader : EvalCtx) (t : EvalState) :
    let a := Algorithm.alias p op pr target id true
    SameLifetime a a ctx reader t ↔
      (propertyOwnerBindingContext p t).isSome = true ∨ ctx.bindingContext = reader.bindingContext := by
  intro a
  have localOnly := aliasCellIsExported_reference p op pr target id t h
  unfold SameLifetime a
  simp only [localOnly, Algorithm.parent, Bool.false_eq_true, false_and, false_or, true_and]
  cases propertyOwnerBindingContext p t <;> simp

/-- The state after any finite sequence of production requests in the same
    prepared domain. Requests need not succeed or even complete. -/
inductive Intervening (program : Expr) : EvalState → EvalState → Prop where
  | refl (s : EvalState) : Intervening program s s
  | next {c : EvalCall} {s t : EvalState} (hp : (preparedContract program).Pre c s)
      (rest : Intervening program ((evalUnbounded c).runState s).2 t) : Intervening program s t

theorem Intervening.keeps (calls : Intervening e s t) (hs : @Reached (domain e) s) :
    @Reached (domain e) t ∧ NavExt s t := by
  induction calls with
  | refl => exact ⟨hs, NavExt.refl _⟩
  | @next c s t hp _ ih =>
    obtain ⟨ht, ext⟩ := ih (prepared_production e c s hp).1
    exact ⟨ht, (production_navExt c s).trans ext⟩

/-- The later view itself performs the read and, if invoked on empty supply,
    demands that address in the newly minted context. -/
structure ReadsView (a : Algorithm) (caller : EvalCtx) (st : EvalState) (address : Nat) : Prop where
  kind : KindAgrees a st.aliasCells
  lookup : lookupAliasCell (aliasBindingCellKey a caller st) st.aliasCells = some address
  view : (valueViewCell? a.aliasPropertyView caller).runState st = (.ok (some address), st)
  demand : ∀ env, (EvalBody.evalNeedUserSupplyOutput evalUnbounded a.aliasPropertyView [] caller env).runState st =
    (demandNeedRecursive address).runState { st with nextBindingContext := st.nextBindingContext + 1 }

/-- The ordinary production call also re-counts a successful result. Its
    incomplete outcome restores the call's entry state, before the mint. -/
theorem ReadsView.call {a : Algorithm} (h : ReadsView a reader t addr) (env : ValEnv) :
    (evalNeedUserSupply a.aliasPropertyView [] reader env).runState t =
      match (demandNeedRecursive addr).runState { t with nextBindingContext := t.nextBindingContext + 1 } with
      | (.ok result, after) => (.ok (reCountValueBoundary result), after)
      | (.error err, after) => (.error err, after)
      | (.incomplete, _) => (.incomplete, t) := by
  let c := EvalCall.evalNeedUserSupply a.aliasPropertyView [] reader env
  have step : (evalStep evalUnbounded c).runState t =
      (demandNeedRecursive addr >>= fun result => pure (reCountValueBoundary result)).runState
        { t with nextBindingContext := t.nextBindingContext + 1 } := by
    change (EvalBody.evalNeedUserSupply evalUnbounded a.aliasPropertyView [] reader env).runState t = _
    rw [EvalBody.evalNeedUserSupply, EvalM.bind_runState, h.demand, EvalM.bind_runState]
  rw [evalNeedUserSupply, production_eq_step_or_entry c t, step, EvalM.bind_runState]
  cases (demandNeedRecursive addr).runState { t with nextBindingContext := t.nextBindingContext + 1 } with
  | mk outcome after => cases outcome <;> rfl

theorem reads_of_lookup (hk : KindAgrees (.alias p op pr target id r) t.aliasCells)
    (hl : lookupAliasCell (aliasBindingCellKey (.alias p op pr target id r) reader t) t.aliasCells = some addr) :
    ReadsView (.alias p op pr target id r) reader t addr :=
  ⟨hk, hl, valueViewCell_reads_only _ _ _ _ _ _ _ _ _ hk hl,
    fun env => valueView_zero_supply evalUnbounded _ _ _ _ _ _ _ env _ _ hk hl⟩

/-- Cross-reader full-key equality, lookup and demand from any successful
    non-parameter binding, keeping search validity, navigation extension
    and kind agreement explicit for routes outside a prepared chase. -/
theorem binding_later_reader {u : EvalState} (hnp : ∀ n, target ≠ .param n)
    (hv : OwnerSearchValid p s) (hi : InvocationSearchValid p s)
    (hcell : (aliasBindingCell (.alias p op pr target id r) target ctx).runState s = (.ok addr, u))
    (ext : NavExt u t) (hk : KindAgrees (.alias p op pr target id r) t.aliasCells)
    (scope : p.map ScopeCtx.declaration = q.map ScopeCtx.declaration)
    (life : SameLifetime (.alias p op pr target id r) (.alias q op pr target id r) ctx reader t) :
    let a := Algorithm.alias p op pr target id r
    let b := Algorithm.alias q op pr target id r
    aliasBindingCellKey a ctx s = aliasBindingCellKey b reader t ∧ ReadsView b reader t addr := by
  intro a b
  have kept := (aliasBindingCell_run_extends a target ctx s u addr hnp hcell).trans ext.memo.activations
  have stable := aliasBindingCellKey_stable a ctx kept hv hi
  have agree := reader_key scope life
  have current := later_lookup hnp hv hi hcell ext
  rw [agree] at current
  exact ⟨stable.symm.trans agree, reads_of_lookup hk current⟩

/-- A non-parameter value view returned by *any* successful prepared chase.
    Neither the original address nor a table hit nor either search is assumed.
    A newer first row for this declaration may have another full key. -/
theorem chase_later_reader {exit : EvalState} (he : AdmittedReceived e)
    (hp : (preparedContract e).Pre (.resolveAliasChase follow project start ctx visited last) s)
    (hr : (resolveAliasChase follow project start ctx visited last).runState s =
      (.ok (.valueView (.alias p op pr target id r)), exit))
    (hnp : ∀ n, target ≠ .param n) (calls : Intervening e exit t) :
    let a := Algorithm.alias p op pr target id r
    ∃ before after address,
      (aliasBindingCell a target ctx).runState before = (.ok address, after) ∧
      (projectNeedCallable address).runState after = (.ok none, exit) ∧
      ReadsView a ctx exit address ∧ ReadsView a ctx t address ∧
      ∀ (q : Option ScopeCtx) reader, p.map ScopeCtx.declaration = q.map ScopeCtx.declaration →
        SameLifetime a (.alias q op pr target id r) ctx reader t →
        aliasBindingCellKey a ctx before = aliasBindingCellKey (.alias q op pr target id r) reader t ∧
        ReadsView (.alias q op pr target id r) reader t address := by
  intro a
  obtain ⟨before, after, address, binding, cell, proj⟩ := chase_view_origin he hp hr
  have ext := production_navExt (.projectNeedCallable address) after
  unfold projectNeedCallable at proj
  rw [proj] at ext
  have hw := (chase_returned_view he hp hr).1
  have post := prepared_production e _ _ hp
  unfold resolveAliasChase at hr
  rw [hr] at post
  obtain ⟨ht, later⟩ := calls.keeps post.1
  have initial := later_lookup (p := p) hnp binding.owner binding.invocation cell ext
  have current := later_lookup (p := p) hnp binding.owner binding.invocation cell (ext.trans later)
  refine ⟨before, after, address, cell, proj, reads_of_lookup (prepared_kind he hw post.1) initial,
    reads_of_lookup (prepared_kind he hw ht) current, ?_⟩
  intro q reader scope life
  exact binding_later_reader hnp binding.owner binding.invocation cell (ext.trans later)
    (prepared_kind he hw ht) scope life

/-! ## Cross-wiring instances and separation -/

/-- A read activation and a structural path see the same cell. The reader
    can change even for a local-only member because the parent retained m.
    The first lookup can be supplied by chase_later_reader. -/
theorem read_entry_reader (owner : Algorithm) (bound caller : EvalCtx) (env : ValEnv) (s : EvalState)
    {m : Nat} (records : WhileRoundProduction.recordsActivation owner = true)
    (retained : RetainedAt owner.parent s m)
    (op : List Expr) (pr : List PropDef) (target : Expr) (id : Option PropertyIdentity) (r : Bool)
    (ctx reader : EvalCtx) (addr : Nat) :
    let a := Algorithm.alias (some (enteredScope owner s)) op pr target id r
    let b := Algorithm.alias (some owner.asScopeCtx) op pr target id r
    let t := WhileRoundProduction.enteredState owner
      { bound with bindingContext := PropertyOwnerContext.inheritedContext owner caller s,
                   enteringInvocation := false } env s
    KindAgrees a t.aliasCells →
    lookupAliasCell (aliasBindingCellKey a ctx t) t.aliasCells = some addr →
    ReadsView b reader t addr := by
  intro a b t hk hl
  have eq : aliasBindingCellKey a ctx t = aliasBindingCellKey b reader t :=
    aliasBindingCellKey_read_entry owner bound caller env s records retained op pr target id r ctx reader
  rw [eq] at hl
  exact reads_of_lookup hk hl

/-- Different keys of the same kind and declaration. Even when the second
    record is first in the table, both views demand their own addresses.
    This is a table law, without an assertion of public reachability. -/
theorem two_bindings
    (hne : aliasBindingCellKey (.alias p op pr target id r) ctx s ≠
      aliasBindingCellKey (.alias q op pr target id r) reader s) :
    let a := Algorithm.alias p op pr target id r
    let b := Algorithm.alias q op pr target id r
    let t := { s with aliasCells := [(aliasBindingCellKey b reader s, 2), (aliasBindingCellKey a ctx s, 1)] }
    KindAgrees a t.aliasCells ∧ recordedCarrier? id t.aliasCells = some (!r) ∧
      ReadsView a ctx t 1 ∧ ReadsView b reader t 2 := by
  intro a b t
  have hk : KindAgrees a t.aliasCells := by
    intro row hm _
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · cases List.mem_singleton.mp hm
      rfl
  have hl : lookupAliasCell (aliasBindingCellKey a ctx t) t.aliasCells = some 1 := by
    rw [aliasBindingCellKey_activations a ctx (s := t) (t := s) rfl]
    simp [t, a, b, lookupAliasCell, hne]
  refine ⟨hk, recordedCarrier_of_lookup ctx t 1 hk hl, reads_of_lookup hk hl, reads_of_lookup hk ?_⟩
  rw [aliasBindingCellKey_activations b reader (s := t) (t := s) rfl]
  simp [t, lookupAliasCell]

/-- Another owning call misses the original exported row, even with one
    structural scope. Separation by printed invocation has exactly E-36's
    printer premise. A table containing both rows is covered by two_bindings. -/
theorem distinct_owner
    (scope : p.map ScopeCtx.declaration = q.map ScopeCtx.declaration)
    (ha : aliasCellIsExported (.alias p op pr target id r) s = true)
    (hb : aliasCellIsExported (.alias q op pr target id r) s = true)
    (printed : reprStr (propertyOwnerInvocation p s) ≠ reprStr (propertyOwnerInvocation q s)) :
    let a := Algorithm.alias p op pr target id r
    let b := Algorithm.alias q op pr target id r
    aliasBindingCellKey a ctx s ≠ aliasBindingCellKey b reader s ∧
      ∀ address, let t := { s with aliasCells := [(aliasBindingCellKey a ctx s, address)] }
        (valueViewCell? b.aliasPropertyView reader).runState t = (.ok none, t) := by
  intro a b
  have diff : aliasBindingCellKey a ctx s ≠ aliasBindingCellKey b reader s :=
    aliasBindingCellKey_exported_calls_differ _ _ _ _ _ _ ha hb (reader_scope scope) printed
  refine ⟨diff, ?_⟩
  intro address t
  have bit : recordedCarrier? id t.aliasCells = some (!r) := by
    simp [t, a, recordedCarrier?, aliasBindingCellKey_fields, Algorithm.declarationId, Algorithm.isForwardingCarrier]
  have miss : lookupAliasCell (aliasBindingCellKey b reader t) t.aliasCells = none := by
    rw [aliasBindingCellKey_activations b reader (s := t) (t := s) rfl]
    simp [t, lookupAliasCell, Ne.symm diff]
  simp only [b, Algorithm.aliasPropertyView, valueViewCell?, EvalM.bind_runState, CallPlan.get_run, bit,
    Option.bind_some, Bool.not_not]
  unfold b at miss
  rw [miss]
  rfl

/-- Unconditional forged control, independent of printing. Both searches
    succeed for both readers and the declaration and kind agree. Distinct
    host marks still give distinct full keys and different view lookups. -/
theorem distinct_host_readers (ctx reader : EvalCtx) :
    let scope := fun n => some (ScopeCtx.mk none [] [] [] [] [] none (some (.host n)))
    let a := Algorithm.alias (scope 1) [] [] (.num 0) (some (.shared 7)) false
    let b := Algorithm.alias (scope 2) [] [] (.num 0) (some (.shared 7)) false
    let k := aliasBindingCellKey a ctx EvalState.empty
    let l := aliasBindingCellKey b reader EvalState.empty
    let t := { EvalState.empty with aliasCells := [(l, 2), (k, 1)] }
    OwnerSearchValid a.parent t ∧ InvocationSearchValid a.parent t ∧
    OwnerSearchValid b.parent t ∧ InvocationSearchValid b.parent t ∧
    k ≠ l ∧ KindAgrees a t.aliasCells ∧ ReadsView a ctx t 1 ∧ ReadsView b reader t 2 := by
  intro scope a b k l t
  have diff : k ≠ l := fun h =>
    absurd (show [(0, 1)] = [(0, 2)] from congrArg AliasBindingCellKey.hostMarks h) (by decide)
  have both := two_bindings (p := scope 1) (q := scope 2) (op := []) (pr := [])
    (target := .num 0) (id := some (.shared 7)) (r := false)
    (s := EvalState.empty) (ctx := ctx) (reader := reader) diff
  refine ⟨?_, ?_, ?_, ?_, diff, both.1, both.2.2⟩ <;>
    simp [a, b, scope, Algorithm.parent, OwnerSearchValid, InvocationSearchValid]

/-- info: 'KatLang.RuntimeAliasLaws.chase_view_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chase_view_origin

/-- info: 'KatLang.RuntimeAliasLaws.invocation_returns_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms invocation_returns_view

/-- info: 'KatLang.RuntimeAliasLaws.parameter_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms parameter_view

/-- info: 'KatLang.RuntimeAliasLaws.reader_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reader_key

/-- info: 'KatLang.RuntimeAliasLaws.inline_readers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inline_readers

/-- info: 'KatLang.RuntimeAliasLaws.reference_readers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reference_readers

/-- info: 'KatLang.RuntimeAliasLaws.Intervening.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Intervening.keeps

/-- info: 'KatLang.RuntimeAliasLaws.ReadsView.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReadsView.call

/-- info: 'KatLang.RuntimeAliasLaws.binding_later_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms binding_later_reader

/-- info: 'KatLang.RuntimeAliasLaws.chase_later_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chase_later_reader

/-- info: 'KatLang.RuntimeAliasLaws.read_entry_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_entry_reader

/-- info: 'KatLang.RuntimeAliasLaws.two_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_bindings

/-- info: 'KatLang.RuntimeAliasLaws.distinct_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms distinct_owner

/-- info: 'KatLang.RuntimeAliasLaws.distinct_host_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms distinct_host_readers

/-- info: 'KatLang.RuntimeAliasLaws.reader_scope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reader_scope

/-- info: 'KatLang.RuntimeAliasLaws.reads_of_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reads_of_lookup

end KatLang.RuntimeAliasLaws
