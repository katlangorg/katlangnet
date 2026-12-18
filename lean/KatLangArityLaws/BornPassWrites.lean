import KatLangArityLaws.BornPassTriple

open KatLang KatLang.EvaluatorCore
open KatLang.CallPlan (bind_run get_run pure_run modify_run)

/-!
# Born-cell pass: the primitive operations (ledger E-18.11, E-5)

The contracts of the evaluator's primitive state operations over the combined triple
(`BornPassTriple.CSound`), one for one with `AddressInvariantWrites.lean`: allocation, parameter transport,
activation recording, body entry, binding contexts and the input-record steps. Each keeps the state REACHED
(`HeapInsertionCellsBorn.Reached`): a pushed suspended expression is born at its push
(`HeapInsertionCellsBorn.allocateAs_bsound`), an activation is recorded with a need tier valid in the heap,
and body entry names the activation it has just recorded. The activation-bound lemmas of the scope and context
constructors the evaluator uses are registered for the leaf solver here.
-/

namespace KatLang.BornPass

open KatLang.HeapInsertionCellsBorn (Reached Grows GMono BSound bnd Bnd)
open KatLang.HeapInsertionProbeSettles (CellsBorn BornSusp BExpr BExprs BAlg BCtx BScope BChain BProps boundLevel)

section WithAliases
variable [AliasDomain]

/-! ## Bounds of contexts, scopes and algorithms -/

section Bounds
variable {n : Nat}

@[bp_simp] theorem bnd_ctx_mk (cs : List Algorithm) (ne : NeedEnv) (bc : Nat) (hs : Option ScopeCtx) (ei : Bool) :
    bnd n (EvalCtx.mk cs ne bc hs ei) ↔ bnd n cs ∧ BChain n hs := Iff.rfl

@[bp_simp] theorem bChain_none : BChain n none ↔ True := Iff.rfl
@[bp_simp] theorem bChain_some (s : ScopeCtx) : BChain n (some s) ↔ BScope n s := Iff.rfl

theorem BCtx.stack {ctx : EvalCtx} (h : bnd n ctx) : bnd n ctx.callStack := h.1
theorem BCtx.headScope {ctx : EvalCtx} (h : bnd n ctx) : BChain n ctx.headScope := h.2
theorem BCtx.stack_cons {ctx : EvalCtx} {a : Algorithm} {rest : List Algorithm}
    (e : ctx.callStack = a :: rest) (h : bnd n ctx) : bnd n a := h.1 a (by rw [e]; exact List.mem_cons_self)
theorem BCtx.stack_head {ctx : EvalCtx} {a : Algorithm} (e : ctx.callStack.head? = some a) (h : bnd n ctx) :
    bnd n a := h.1 a (List.mem_of_mem_head? e)
theorem BCtx.head {ctx : EvalCtx} {a : Algorithm} (e : ctx.head? = some a) (h : bnd n ctx) : bnd n a :=
  h.1 a (List.mem_of_mem_head? e)
omit [AliasDomain] in
theorem bnd_mem {α : Type} [Bnd α] {xs : List α} {x : α} (m : x ∈ xs) (h : bnd n xs) : bnd n x := h x m
omit [AliasDomain] in
theorem bnd_of_some {α : Type} [Bnd α] {o : Option α} {x : α} (e : o = some x) (h : bnd n o) : bnd n x := h x e
omit [AliasDomain] in
theorem bnd_of_ok {α : Type} [Bnd α] {o : Except Error α} {x : α} (e : o = .ok x) (h : bnd n o) : bnd n x :=
  h x e

theorem withActivation_bnd {sc : ScopeCtx} {id : Nat} (h : BScope n sc) (hid : id < n) :
    BScope n (sc.withActivation id) := by
  cases sc with
  | mk p ps op props out branches activation decl =>
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun k hk => by cases hk; exact hid⟩

theorem bnd_cell_suspension {c : NeedCell} (h : bnd n c) : bnd n c.suspension := h.1
theorem bnd_cell_callable {c : NeedCell} (h : bnd n c) : bnd n c.callable := h.2.1
theorem bnd_cell_plan {c : NeedCell} (h : bnd n c) : bnd n c.plan := h.2.2

theorem bnd_susp_expr {susp : NeedSuspension} {e : Expr} {c : EvalCtx} {v : ValEnv}
    (hs : susp = .expression e c v) (h : bnd n susp) : bnd n e ∧ bnd n c := by subst hs; exact h
theorem bnd_susp_source {susp : NeedSuspension} {e : Expr} {c : EvalCtx} {v : ValEnv}
    (hs : susp = .expression e c v) (h : bnd n susp) : bnd n e := (bnd_susp_expr hs h).1
theorem bnd_susp_caller {susp : NeedSuspension} {e : Expr} {c : EvalCtx} {v : ValEnv}
    (hs : susp = .expression e c v) (h : bnd n susp) : bnd n c := (bnd_susp_expr hs h).2
theorem bnd_susp_applied_parts {susp : NeedSuspension} {callee : Algorithm} {cells : List (Nat × Option Expr)}
    {c : EvalCtx} {v : ValEnv} {name : String} (hs : susp = .applied callee cells c v name) (h : bnd n susp) :
    bnd n callee ∧ bnd n cells ∧ bnd n c := by subst hs; exact h
theorem bnd_callable_outcome {st : NeedCallableState} {o : Except Error (Option Algorithm)}
    (hs : st = .projected o) (h : bnd n st) : bnd n o := by subst hs; exact h
theorem bnd_plan_outcome {st : NeedPlanSupply} {o : Except Error (List (Nat × Option Expr))}
    (hs : st = .prepared o) (h : bnd n st) : bnd n o := by subst hs; exact h
theorem bChain_of_scope {s : ScopeCtx} (h : BScope n s) : BChain n (some s) := h
theorem bScope_mk {p : Option ScopeCtx} {ps : List Ident} {op : List Expr} {props : List PropDef} {out : List Expr}
    {branches : List CondBranch} {act : Option Nat} {id : Option PropertyIdentity} (hp : BChain n p)
    (hop : bnd n op) (hprops : bnd n props) (hout : bnd n out) (hb : bnd n branches) (ha : boundLevel n p act) :
    BScope n (.mk p ps op props out branches act id) :=
  ⟨hp, bExprs_iff.2 hop, bProps_iff.2 hprops, bExprs_iff.2 hout, bBranches_iff.2 hb, ha⟩
theorem bnd_opens {a : Algorithm} (h : bnd n a) : bnd n a.opens :=
  bExprs_iff.1 (HeapInsertionProbeSettles.BAlg.opens h)
theorem bnd_props {a : Algorithm} (h : bnd n a) : bnd n a.props :=
  bProps_iff.1 (HeapInsertionProbeSettles.BAlg.props h)
theorem bnd_output {a : Algorithm} (h : bnd n a) : bnd n a.output :=
  bExprs_iff.1 (HeapInsertionProbeSettles.BAlg.output h)
theorem bnd_algBranches {a : Algorithm} (h : bnd n a) : bnd n a.branches :=
  bBranches_iff.1 (HeapInsertionProbeSettles.BAlg.branches h)
omit [AliasDomain] in
theorem boundLevel_some {p : Option ScopeCtx} {id : Nat} (h : id < n) : boundLevel n p (some id) :=
  fun k hk => by cases hk; exact h
omit [AliasDomain] in
theorem boundLevel_none' {p : Option ScopeCtx} : boundLevel n p none := fun _ h => nomatch h
theorem bnd_branch_body {b : CondBranch} (h : bnd n b) : bnd n b.body := by
  cases b; exact h
theorem bnd_prop_alg {p : PropDef} (h : bnd n p) : bnd n p.alg := by
  cases p; exact h

theorem bnd_plan_of_outcome {o : Except Error (List (Nat × Option Expr))} (h : bnd n o) :
    bnd n (NeedPlanSupply.prepared o) := h
theorem bnd_callable_of_outcome {o : Except Error (Option Algorithm)} (h : bnd n o) :
    bnd n (NeedCallableState.projected o) := h

end Bounds

attribute [bp_lemmas] bnd_plan_of_outcome bnd_callable_of_outcome bChain_of_scope bScope_mk boundLevel_some boundLevel_none' bnd_branch_body bnd_prop_alg
attribute [bp_lemmas] BCtx.stack BCtx.headScope BCtx.stack_cons BCtx.stack_head BCtx.head bnd_mem bnd_of_some
  bnd_of_ok withActivation_bnd
  KatLang.HeapInsertionProbeSettles.asScopeCtx_bnd KatLang.HeapInsertionProbeSettles.withParent_bnd
  KatLang.HeapInsertionProbeSettles.childOf_bnd KatLang.HeapInsertionProbeSettles.scopeInContext_bnd
  KatLang.HeapInsertionProbeSettles.childOfInContext_bnd KatLang.HeapInsertionProbeSettles.wireToCaller_bnd
  KatLang.HeapInsertionProbeSettles.push_bnd KatLang.HeapInsertionProbeSettles.openContext_bnd
  KatLang.HeapInsertionProbeSettles.BAlg.parent bnd_opens bnd_props bnd_output bnd_algBranches
  KatLang.HeapInsertionProbeSettles.siteScope?_bnd
  KatLang.HeapInsertionProbeSettles.anchorChain_bnd
  bnd_cell_suspension bnd_cell_callable bnd_cell_plan bnd_susp_source bnd_susp_caller bnd_callable_outcome
  bnd_plan_outcome
attribute [bp_fwd] BCtx.stack_cons BCtx.stack_head BCtx.head bnd_of_some bnd_of_ok bnd_susp_source bnd_susp_caller bnd_susp_applied_parts
  bnd_callable_outcome bnd_plan_outcome

/-! ## Reading E-5's context and activation predicates -/

omit [AliasDomain] in
@[bp_simp] theorem validCtx_mk (h : Array NeedCell) (cs : List Algorithm) (ne : NeedEnv) (bc : Nat)
    (hs : Option ScopeCtx) (ei : Bool) :
    HeapAddressValidity.ValidCtx h (EvalCtx.mk cs ne bc hs ei) ↔
      HeapAddressValidity.ValidNeedEnv h ne := Iff.rfl

omit [AliasDomain] in
theorem validCtx_needEnv {h : Array NeedCell} {ctx : EvalCtx} (v : HeapAddressValidity.ValidCtx h ctx) :
    HeapAddressValidity.ValidNeedEnv h ctx.needEnv := v
omit [AliasDomain] in
theorem actV_needs {h : Array NeedCell} {act : ParameterActivation} (v : AddressInvariant.ActV h act) :
    HeapAddressValidity.ValidNeedEnv h act.needs := v.1
omit [AliasDomain] in
theorem actV_values {h : Array NeedCell} {act : ParameterActivation} (v : AddressInvariant.ActV h act) :
    AddressInvariant.VEV h act.values := v.2

attribute [bp_lemmas] validCtx_needEnv actV_needs actV_values
attribute [bp_fwd] actV_needs actV_values

/-! ## Captured outcomes stored in a cell -/

theorem planV_of_excS {s : EvalState} {o : Except Error (List NeedSupply.Sourced)}
    (v : ExcS (fun xs h => ValidSourced h xs) o s) : AddressInvariant.PlanV s.needs (.prepared o) := by
  cases o with
  | ok r => exact (v r rfl).1
  | error _ => trivial
theorem bnd_plan_of_excS {s : EvalState} {o : Except Error (List NeedSupply.Sourced)}
    (v : ExcS (fun xs h => ValidSourced h xs) o s) :
    bnd s.lexicalActivations.size (NeedPlanSupply.prepared o) := fun x hx => (v x hx).2
omit [AliasDomain] in
theorem stateV_of_excS {s : EvalState} {o : Except Error CountedResult}
    (v : ExcS (fun r h => CRV h r) o s) : AddressInvariant.StateV s.needs (.completed o) := by
  cases o with
  | ok r => exact v r rfl
  | error _ => trivial
theorem bnd_callable_of_excS {s : EvalState} {o : Except Error (Option Algorithm)}
    (v : ExcS (fun r h => Bd h r) o s) :
    bnd s.lexicalActivations.size (NeedCallableState.projected o) := fun x hx => v x hx

attribute [bp_lemmas] planV_of_excS bnd_plan_of_excS stateV_of_excS bnd_callable_of_excS

/-! ## The primitive operations -/

theorem allocateAs_spec {P : EvalState → Prop} {role : NeedInvocationRole} {susp : NeedSuspension}
    (hreq : ∀ s, P s → SuspV s susp) :
    CSound P (allocateNeedAs role susp) (fun a s => a < s.needs.size) :=
  fun _ => HeapInsertionCellsBorn.allocateAs_bsound hreq

theorem allocate_spec {P : EvalState → Prop} {susp : NeedSuspension}
    (hreq : ∀ s, P s → SuspV s susp) : CSound P (allocateNeed susp) (fun a s => a < s.needs.size) :=
  allocateAs_spec (role := .supplied) hreq

theorem ready_spec {P : EvalState → Prop} {v : CountedResult}
    (hreq : ∀ s, P s → CRV s v) : CSound P (readyNeed v) (fun a s => a < s.needs.size) :=
  allocate_spec (susp := .ready v) (fun s ps => ⟨hreq s ps, trivial⟩)

/-- `capturedParameterActivation?` writes nothing; a selected activation is a saved one. -/
theorem captured_spec {P : EvalState → Prop} {name : Ident} {ctx : EvalCtx} :
    CSound P (capturedParameterActivation? name ctx) (fun act? s => OptActV s act?) := by
  refine CSound.of_readonly (fun s vs _ => ?_)
  rcases HeapAddressValidity.captured_run name ctx s with hrefused | ⟨act?, t, hc, ht, hact⟩
  · rw [hrefused]
    exact ⟨rfl, fun _ h => by cases h⟩
  rw [hc]
  refine ⟨ht, fun x hx act he => ?_⟩
  cases hx
  obtain ⟨i, hi⟩ := hact act he
  exact vs.inv.activations i act hi

theorem supply_spec {P : EvalState → Prop} {source : Expr} {caller : EvalCtx} {values : ValEnv}
    (hreq : ∀ s, P s → ValidCtx s caller ∧ VEV s values ∧ Bd s source) :
    CSound P (supplyNeed source caller values) (fun a s => a < s.needs.size) :=
  fun _ => HeapInsertionCellsBorn.supply_bsound
    (fun s ps => ⟨⟨(hreq s ps).1.1, (hreq s ps).2.1⟩, (hreq s ps).2.2, (hreq s ps).1.2⟩)

/-- Recording an activation: the saved need tier is a part of the entering context's, valid in the heap; the
    recorded index is below the new count. -/
theorem record_spec {P : EvalState → Prop} {names : List Ident} {ctx : EvalCtx} {env : ValEnv}
    (hreq : ∀ s, P s → ValidCtx s ctx ∧ VEV s env) :
    CSound P (recordParameterActivation names ctx env) (fun id s => id < s.lexicalActivations.size) := by
  intro _ s vs ps
  rw [OwnerContextStability.recordParameterActivation_run]
  have hv := hreq s ps
  have hle : s.lexicalActivations.size ≤ (s.lexicalActivations.push
      { values := env.filter (fun b => names.contains b.fst)
        needs := ctx.needEnv.filter (fun b => names.contains b.fst)
        bindingContext := ctx.bindingContext
        ownsInvocation := ctx.enteringInvocation }).size := by
    rw [Array.size_push]; exact Nat.le_succ _
  refine ⟨⟨AddressInvariant.inv_activation vs.inv _
      ⟨HeapAddressValidity.ValidNeedEnv.filter hv.1.1 _, AddressInvariant.VEV.filter hv.2 _⟩,
    HeapInsertionProbeSettles.cellsBorn_recordActivation vs.born _,
    (fun a c hc => Bnd.mono hle c (vs.stored a c hc)), vs.aliases⟩, ⟨Nat.le_refl _, hle⟩, fun x hx => ?_⟩
  cases hx
  show s.lexicalActivations.size < (s.lexicalActivations.push _).size
  rw [Array.size_push]
  exact Nat.lt_succ_self _

theorem reached_of_fields {s t : EvalState} (hs : Reached s) (hn : t.needs = s.needs)
    (ha : t.lexicalActivations = s.lexicalActivations) (hc : t.zeroArgPropertyCache = s.zeroArgPropertyCache)
    (hl : t.aliasCells = s.aliasCells) : Reached t :=
  ⟨AddressInvariant.inv_of_fields hs.inv hn ha hc hl, fun a c h => by
      rw [hn] at h; rw [ha]; exact hs.born a c h,
    (fun a c h => by rw [hn] at h; rw [ha]; exact hs.stored a c h), hl.symm ▸ hs.aliases⟩

omit [AliasDomain] in
theorem grows_of_fields {s t : EvalState} (hn : t.needs = s.needs)
    (ha : t.lexicalActivations = s.lexicalActivations) : Grows s t :=
  ⟨by rw [hn]; exact Nat.le_refl _, by rw [ha]; exact Nat.le_refl _⟩

theorem bindParameters_spec {P : EvalState → Prop} {names : List Ident} {ctx : EvalCtx}
    (hreq : ∀ s, P s → ValidCtx s ctx) :
    CSound P (EvalCtx.bindParameters names ctx) (fun c s => ValidCtx s c) := by
  intro _ s vs ps
  refine ⟨reached_of_fields vs rfl rfl rfl rfl, grows_of_fields rfl rfl, fun x hx => ?_⟩
  cases hx
  exact ⟨HeapAddressValidity.ValidNeedEnv.filter (hreq _ ps).1 _, (hreq _ ps).2⟩

attribute [bp_spec] allocate_spec allocateAs_spec ready_spec supply_spec captured_spec record_spec
  bindParameters_spec

theorem enterAlgorithmBody_spec {P : EvalState → Prop} {a : Algorithm} {ctx : EvalCtx} {env : ValEnv}
    (hreq : ∀ s, P s → ValidCtx s ctx ∧ VEV s env ∧ Bd s a) :
    CSound P (enterAlgorithmBody a ctx env) (fun c s => ValidCtx s c) := by
  unfold enterAlgorithmBody; bp_tac

attribute [bp_spec] enterAlgorithmBody_spec

theorem enterPropertyOwnerBody_spec {P : EvalState → Prop} {a : Algorithm} {ctx : EvalCtx}
    {env : ValEnv} {bc : Nat} (hreq : ∀ s, P s → ValidCtx s ctx ∧ VEV s env ∧ Bd s a) :
    CSound P (enterPropertyOwnerBody a ctx env bc) (fun c s => ValidCtx s c) := by
  unfold enterPropertyOwnerBody; bp_tac

theorem needBindingContext_spec {P : EvalState → Prop} {ctx : EvalCtx} {bindings : NeedEnv}
    (hreq : ∀ s, P s → ValidCtx s ctx ∧ ValidNeedEnv s bindings) :
    CSound P (needBindingContext ctx bindings) (fun c s => ValidCtx s c) := by
  unfold needBindingContext; bp_tac

theorem parameterContext_spec {P : EvalState → Prop} {name : Ident} {ctx : EvalCtx} {env : ValEnv}
    (hreq : ∀ s, P s → ValidCtx s ctx ∧ VEV s env) :
    CSound P (parameterContext name ctx env) (fun r s => ValidCtx s r.1 ∧ VEV s r.2) := by
  unfold parameterContext; bp_tac

theorem wireSelectedBranchBody_spec {P : EvalState → Prop} {callee body : Algorithm}
    {names : List Ident} {ctx : EvalCtx} {env : ValEnv}
    (hreq : ∀ s, P s → ValidCtx s ctx ∧ VEV s env ∧ Bd s callee ∧ Bd s body) :
    CSound P (wireSelectedBranchBody callee body names ctx env) (fun r s => Bd s r) := by
  unfold wireSelectedBranchBody; bp_tac

attribute [bp_spec] enterPropertyOwnerBody_spec needBindingContext_spec parameterContext_spec
  wireSelectedBranchBody_spec

theorem needActivateBranch_spec {P : EvalState → Prop} {callee : Algorithm} {ctx : EvalCtx}
    {env : ValEnv} {branch : CondBranch} {bindings : NeedEnv}
    (hreq : ∀ s, P s → ValidCtx s ctx ∧ VEV s env ∧ ValidNeedEnv s bindings ∧ Bd s callee ∧ Bd s branch) :
    CSound P (needActivateBranch callee ctx env branch bindings)
      (fun r s => Bd s r.1 ∧ ValidCtx s r.2.1 ∧ VEV s r.2.2) := by
  unfold needActivateBranch; bp_tac

end WithAliases

-- An arbitrary replacement declaration is safe only for unrestricted bounds.
-- The two actual constructors in resolveAlg are covered by identify_bsound.
theorem withDeclarationId_bnd {n : Nat} {a : Algorithm} (id : Option PropertyIdentity) (h : BAlg n a) :
    BAlg n (a.withDeclarationId id) := by
  cases a <;> exact h

theorem identifyRuntimeAlgorithm_spec {P : EvalState → Prop} {a : Algorithm} (hreq : ∀ s, P s → Bd s a) :
    CSound P (identifyRuntimeAlgorithm a) (fun r s => Bd s r) := by
  intro _ s vs ps
  refine ⟨reached_of_fields vs rfl rfl rfl rfl, grows_of_fields rfl rfl, fun x hx => ?_⟩
  cases hx
  exact withDeclarationId_bnd _ (hreq s ps)

attribute [bp_spec] needActivateBranch_spec identifyRuntimeAlgorithm_spec

end KatLang.BornPass
