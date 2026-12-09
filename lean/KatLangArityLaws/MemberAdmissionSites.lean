import KatLangArityLaws.MemberAdmission
import KatLangArityLaws.EvaluatorCore
import KatLangArityLaws.DotMemberDuplicateRefusal
import KatLangArityLaws.OpenStepDuplicateRefusal

open KatLang KatLang.EvaluatorCore KatLang.MemberAdmission
open KatLang.DotMemberDuplicateRefusal (historicalSelectDotEdge historicalAliasStepNavigateWith
  historicalClassifyPlanRouteWith historicalProjectNeedStructuralMember historicalResolveDotReceiver?
  historicalEvalDotCallCounted historicalEvalStep historicalEvalFuel historicalEvalFuel_succ)
open KatLang.OpenStepDuplicateRefusal (historicalOpenNavigateWith historicalResolveAlgForOpen)

/-!
# THE member admission at its sites: every consumer is its former self

`MemberAdmission.lean` proves THE member admission `admitMember?` equal to the former gate guarding
the former evidence. This module proves, at every evaluator site that consumed the former gate or
recorded an admitted access, that the site with the admission's evidence IS the site as it was before
(HEAD `a21e4336`, 2026-12-03) — as `EvalM` values, so every outcome with its error kind, payload and
context, every cell record written inside a retained cell's computation (ledger R-1), every exit state
and every recursive request:

* the dot decision `selectDotEdge` (`selectDotEdge_eq_legacy`), whose selected member now carries the
  evidence the former consumers resolved again (`selectDotEdge_member_evidence`);
* the plan route `classifyPlanRouteWith` (`classifyPlanRouteWith_eq_legacy`) and the evaluator bodies
  `EvalBody.evalDotCallCounted`, `EvalBody.resolveDotReceiver?` and
  `EvalBody.projectNeedStructuralMember`, for EVERY evaluator answer `rec`, so at every fuel and in
  production (`step_eq_legacy`, `fuel_eq_legacy`);
* the static alias path walk `aliasStepNavigateWith`, the `open` target's walk `openNavigateWith` and
  resolution `resolveAlgForOpen` (with the target admissions they report, `openAdmissionOf`), for
  every structure answer;
* the `open` lookup of one level `lookupOpenProperties`, which now reports the provided member's
  evidence with its refusal (`ResolvedProperty.openAccess`), and the noted lexical lookup
  `lookupLexicalPropertyNoted` (`lookupLexicalPropertyNoted_eq_legacy`): every selection of the
  lexical lookup carries the former evidence in its own context (`lookupLexicalPropertyRaw_evidence`),
  which is the context its consumer recorded the former evidence in.

Each frozen copy `legacy*` is the HEAD definition verbatim except for the frozen gate and evidence
(`legacyMemberAccessible?`, `legacyMemberAccessActivations`, `legacyNoteMemberAccess`,
`legacyOpenAdmissionOf`), the frozen copies of the other changed sites, and two carriers the former
definitions did not have: the selected member's evidence (`DotSelection.member`; the former consumers
ignore it, `_`) and the provided member's admission (`openAccess`, which replaced the bare refusal
`openRefusal`; its evidence is the former evidence). A frozen copy calls the CURRENT definitions of
everything that did not change (`openStructure`, `resolveAllOpens`, the lookup chain, the route facts):
their text is HEAD's, and each changed definition is proven equal to its frozen copy, so rewriting the
model with these equations, one definition at a time, gives HEAD's model. The route facts
`EvalBody.algorithmIntrinsicRoute` and `aliasRouteIsIntrinsicWith` decide through `selectDotEdge` and
record nothing for its selection, as before.

Since the duplicate refusal of a direct member selection (owner decision 2026-12-07, option 2; ledger
E-39) the dot decision, the static alias path walk, the plan route and the three evaluator bodies refuse a
member their receiver declares twice. Their text as it stood until then (HEAD `625b8c8e`) is frozen in
`DotMemberDuplicateRefusal.lean` (`historicalSelectDotEdge`, `historicalAliasStepNavigateWith`,
`historicalClassifyPlanRouteWith`, `historicalProjectNeedStructuralMember`, `historicalResolveDotReceiver?`,
`historicalEvalDotCallCounted`, and the step and the fuel evaluator over the three bodies, `historicalEvalStep`
and `historicalEvalFuel`), and the equalities of those sites below are stated over the frozen text: each keeps
its name and its claim, that the site as it stood before the refusal is the site as it was at HEAD
`a21e4336`. Where no receiver declares a requested name twice the current sites are the frozen ones
(`DotMemberDuplicateRefusal.lean` § 3). `selectDotEdge_member_evidence` holds of the current decision,
`historicalSelectDotEdge_member_evidence` of the frozen one.

Since the duplicate refusal of an `open` target's member steps (owner decision 2026-12-09, option 1; ledger E-39)
the `open` target's walk `openNavigateWith` and resolution `resolveAlgForOpen` refuse a member their receiver
declares twice too. Their text as it stood until then (HEAD `f0255b1f`) is frozen in `OpenStepDuplicateRefusal.lean`
(`historicalOpenNavigateWith`, `historicalResolveAlgForOpen`), and their two equalities below are stated over the
frozen text, each keeping its name and its claim. Where no receiver declares a requested name twice the current walk
is the frozen one (`OpenStepDuplicateRefusal.openNavigateWith_eq_historical`), and from every state the current walk
and resolution run as the frozen ones or report a duplicate refusal (`OpenStepDuplicateRefusal.openNavigateWith_run`,
`OpenStepDuplicateRefusal.resolveAlgForOpen_run`).
-/

namespace KatLang.MemberAdmissionSites

/-! ## 0. Frozen helpers and run lemmas -/

/-- The former recording step `noteMemberAccess` (HEAD `a21e4336`), verbatim: it resolved the owners
    AGAIN (`memberAccessActivations`, frozen as `legacyMemberAccessActivations`). -/
def legacyNoteMemberAccess (ctx : EvalCtx) (container : Algorithm) (p : PropDef) (refusal : Error) : EvalM Unit :=
  match ctx.inputRecord with
  | none => pure ()
  | some cell =>
      cellInputsStep fun inputs => inputs.noteReads cell (legacyMemberAccessActivations ctx container p) refusal

/-- The former `openAdmissionOf` (HEAD `a21e4336`), verbatim. -/
def legacyOpenAdmissionOf (ctx : EvalCtx) (container : Algorithm) (p : PropDef) (refusal : Error) : List OpenAdmission :=
  match legacyMemberAccessActivations ctx container p with
  | [] => []
  | reads => [{ reads := reads, refusal := refusal }]

/-- Recording the former evidence IS the former recording step. -/
theorem noteMemberAccess_legacy (ctx : EvalCtx) (container : Algorithm) (p : PropDef) (refusal : Error) :
    noteMemberAccess ctx (legacyMemberAccessActivations ctx container p) refusal =
      legacyNoteMemberAccess ctx container p refusal := rfl

/-- Reporting the former evidence IS the former report. -/
theorem openAdmissionOf_legacy (ctx : EvalCtx) (container : Algorithm) (p : PropDef) (refusal : Error) :
    openAdmissionOf (legacyMemberAccessActivations ctx container p) refusal =
      legacyOpenAdmissionOf ctx container p refusal := rfl

/-- Two computations with the same run from every state are equal. -/
theorem evalM_ext {α : Type} {m n : EvalM α} (h : ∀ s, m.runState s = n.runState s) : m = n := by
  cases m with
  | mk r =>
    cases n with
    | mk r' =>
      congr 1
      funext s
      exact h s

/-- Binding equal continuations. -/
theorem bind_congr {α β : Type} (m : EvalM α) {f g : α → EvalM β} (h : ∀ a, f a = g a) :
    m >>= f = m >>= g := by
  rw [funext h]

/-! ## 1. The dot decision: the selection carries the former evidence -/

/-- The former dot decision (HEAD `a21e4336`) with the former gate, its selected member carrying the
    evidence the former consumers recomputed (`legacyMemberAccessActivations`); otherwise verbatim. -/
def legacySelectDotEdge (ctx : EvalCtx) (target : Expr) (name : Ident) : Option Algorithm → Except Error DotSelection
  | none => .ok (.miss (DotMiss.ofName name))
  | some targetAlg =>
    match Algorithm.lookupPropDefAny? targetAlg name with
    | some p =>
      if !(legacyMemberAccessible? ctx targetAlg p) then
        .error (Error.localOnlyProperty (openExprName target) name p.exposure)
      else .ok (.member targetAlg p (legacyMemberAccessActivations ctx targetAlg p))
    | none =>
      if Algorithm.conditionalBranchesDefineProperty targetAlg name then
        .error (Error.localOnlyProperty (openExprName target) name .localConditional)
      else .ok (.miss (DotMiss.ofName name))

/-- **The dot decision is the former one**, its member carrying the former evidence: the decision as it
    stood until the duplicate refusal (`historicalSelectDotEdge`, ledger E-39). -/
theorem selectDotEdge_eq_legacy : historicalSelectDotEdge = legacySelectDotEdge := by
  funext ctx target name t
  cases t with
  | none => rfl
  | some targetAlg =>
    simp only [historicalSelectDotEdge, legacySelectDotEdge]
    cases Algorithm.lookupPropDefAny? targetAlg name with
    | none => rfl
    | some p =>
      dsimp only
      rw [admitMember?_eq_legacy]
      cases legacyMemberAccessible? ctx targetAlg p <;> rfl

/-- A selected member carries exactly the former evidence of its admission. -/
theorem selectDotEdge_member_evidence {ctx : EvalCtx} {target : Expr} {name : Ident} {t : Option Algorithm}
    {a : Algorithm} {p : PropDef} {reads : List Nat}
    (h : selectDotEdge ctx target name t = .ok (.member a p reads)) :
    admitMember? ctx a p = some reads ∧ reads = legacyMemberAccessActivations ctx a p := by
  cases t with
  | none => cases h
  | some targetAlg =>
    simp only [selectDotEdge] at h
    cases hl : Algorithm.lookupPropDefAny? targetAlg name with
    | none =>
      rw [hl] at h
      dsimp only at h
      split at h <;> cases h
    | some q =>
      rw [hl] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hadm
          cases h
          exact ⟨hadm, admitMember?_evidence hadm⟩

/-- A member the decision selected as it stood until the duplicate refusal carries exactly the former
    evidence of its admission. -/
theorem historicalSelectDotEdge_member_evidence {ctx : EvalCtx} {target : Expr} {name : Ident}
    {t : Option Algorithm} {a : Algorithm} {p : PropDef} {reads : List Nat}
    (h : historicalSelectDotEdge ctx target name t = .ok (.member a p reads)) :
    admitMember? ctx a p = some reads ∧ reads = legacyMemberAccessActivations ctx a p := by
  cases t with
  | none => cases h
  | some targetAlg =>
    simp only [historicalSelectDotEdge] at h
    cases hl : Algorithm.lookupPropDefAny? targetAlg name with
    | none =>
      rw [hl] at h
      dsimp only at h
      split at h <;> cases h
    | some q =>
      rw [hl] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hadm
        cases h
        exact ⟨hadm, admitMember?_evidence hadm⟩

/-! ## 2. The `open` target path -/

/-- The former member walk of an `open` target's static path (HEAD `a21e4336`), verbatim but for the
    frozen gate and report. -/
def legacyOpenNavigateWith (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission)) (ctx : EvalCtx)
    (notStatic : Error) : Algorithm → String → List Ident → EvalM (Option Algorithm × List OpenAdmission)
  | value, _, [] => pure (some value, [])
  | value, receiverName, member :: rest => do
      let (receiver, walked) <- structureOf value
      match Algorithm.lookupPropDefAny? receiver member with
      | some prop =>
          if !(legacyMemberAccessible? ctx receiver prop) then
            .error (Error.localOnlyProperty receiverName member prop.exposure)
          else do
            let (endpoint, later) <- legacyOpenNavigateWith structureOf ctx notStatic (childOfInContext receiver prop.alg ctx)
              (receiverName ++ "." ++ member) rest
            pure (endpoint, walked ++ legacyOpenAdmissionOf ctx receiver prop
              (Error.localOnlyProperty receiverName member prop.exposure) ++ later)
      | none =>
          -- `X.Algorithm` on a structural miss is the intrinsic: a runtime link.
          if member == "Algorithm" then pure (none, walked)
          else if Algorithm.conditionalBranchesDefineProperty receiver member then
            .error (Error.localOnlyProperty receiverName member .localConditional)
          else .error notStatic

/-- **The `open` target's member walk is the former one**, for every structure answer: the walk as it stood
    until its step's duplicate refusal (`historicalOpenNavigateWith`, ledger E-39). -/
theorem openNavigateWith_eq_legacy : historicalOpenNavigateWith = legacyOpenNavigateWith := by
  funext structureOf ctx notStatic value receiverName members
  induction members generalizing value receiverName with
  | nil => rfl
  | cons member rest ih =>
    simp only [historicalOpenNavigateWith, legacyOpenNavigateWith]
    apply bind_congr
    rintro ⟨receiver, walked⟩
    dsimp only
    cases Algorithm.lookupPropDefAny? receiver member with
    | none => rfl
    | some prop =>
      dsimp only
      rw [admitMember?_eq_legacy]
      cases legacyMemberAccessible? ctx receiver prop with
      | false => rfl
      | true =>
        rw [ih]
        rfl

/-- The former resolution of an `open` target (HEAD `a21e4336`), verbatim but for the frozen gate and
    report. -/
def legacyResolveAlgForOpen (e : Expr) (ctx : EvalCtx) : EvalM (Algorithm × List OpenAdmission) := do
  -- This match mirrors `Expr.openForm?` case-for-case (algorithmExpr /
  -- resolve / no-arg dotCall / reject-the-rest) but matches the
  -- expression directly so the dotted-path recursion is visibly structural.
  -- Keep the two in sync.
  match e with
  | .algorithmExpr a => pure (wireOpenBlockToGlobalScope ctx a, [])
  -- A capture is a value boundary, never algorithm/namespace identity:
  -- `open` consumes algorithm identity, so a captured target such as
  -- `open (M, N)` is not openable. Top-level capture targets are already
  -- rejected by resolveAllOpens' open-form validation; this arm is reached
  -- through dotted-path recursion (`open (X, Y).B`) and prebuilt ASTs — the
  -- C# front end refuses such a head statically (`BadOpenForm`).
  | .capture _ => throw (Error.badOpenForm "captured value groups cannot be opened")
  | .resolve n =>
    match ctx.callStack with
    | a::_ =>
      match lookupInParentsDirect (scopeInContext a ctx) n with
      | some r =>
          if r.isBuiltin then .error (Error.illegalInOpen s!"builtin '{n}'")
          else pure (r, [])
      | none => .error (Error.unknownName n)
    | [] => .error (Error.unknownName n)
  -- Only argumentless dot paths resolve as open targets. Grace-marked open
  -- targets are rejected by the C# front end before Lean encoding.
  | .dotMember o n _ none => do
    -- A transparent reference receiver is navigated as its target (OD-C), resolved without opens.
    let (receiver, path) <- legacyResolveAlgForOpen o ctx
    let (a, crossed) <- openStructure (openStructureFuel receiver) ctx receiver
    -- First check if property exists at all so ownership still wins over opens.
    match Algorithm.lookupPropDefAny? a n with
    | some p =>
        if p.alg.isBuiltin then
          .error (Error.illegalInOpen s!"builtin not allowed in open: {openExprName o}.{n}")
        else if !p.isPublic then
          .error (Error.notPublicProperty (openExprName o) n)
        -- Open paths select public members before checking contextual accessibility.
        else if !(legacyMemberAccessible? ctx a p) then
          .error (Error.localOnlyProperty (openExprName o) n p.exposure)
        else
          -- Property exists; check if it's public
          match Algorithm.lookupPublicProp a n with
          | some publicAlg => pure (childOfInContext a publicAlg ctx,
              path ++ crossed ++ legacyOpenAdmissionOf ctx a p (Error.localOnlyProperty (openExprName o) n p.exposure))
          | none   => .error (Error.notPublicProperty (openExprName o) n)
    | none =>
        if Algorithm.conditionalBranchesDefineProperty a n then
          .error (Error.localOnlyProperty (openExprName o) n .localConditional)
        else
          .error (Error.unknownProperty (openExprName o) n)
  -- load('url') is not a core Expr constructor; it is represented as
  -- Call(Resolve("load"), ...) at parse time and elaborated to Block before
  -- open resolution.  If it reaches here un-elaborated, it falls through to
  -- the call/default case below (exactly as `Expr.openForm?` maps it to none).
  | _ =>
      throw (Error.badOpenForm s!"{Expr.kind e}: {openExprName e}")


/-- **The resolution of an `open` target is the former one**: outcome, error payload, exit state and
    the reported target admissions, for every target expression and context, of
    the resolution as it stood until its dotted step's duplicate refusal (`historicalResolveAlgForOpen`, ledger E-39). -/
theorem resolveAlgForOpen_eq_legacy (e : Expr) (ctx : EvalCtx) :
    historicalResolveAlgForOpen e ctx = legacyResolveAlgForOpen e ctx := by
  cases e with
  | dotMember o n fb args =>
    cases args with
    | some args => rfl
    | none =>
      have ih := resolveAlgForOpen_eq_legacy o ctx
      simp only [historicalResolveAlgForOpen, legacyResolveAlgForOpen]
      rw [ih]
      apply bind_congr
      rintro ⟨receiver, path⟩
      dsimp only
      apply bind_congr
      rintro ⟨a, crossed⟩
      dsimp only
      cases Algorithm.lookupPropDefAny? a n with
      | none => rfl
      | some p =>
        dsimp only
        rw [admitMember?_eq_legacy]
        cases legacyMemberAccessible? ctx a p <;> rfl
  | _ => rfl

/-! ## 3. The `open`-provided name: the evidence the selection reports -/

/-- The former `open` lookup of one level (HEAD `a21e4336`), verbatim but for the frozen gate; the
    admission it reports carries the former evidence (`openAccess`, which replaced the bare refusal). -/
def legacyLookupOpenProperties (a : Algorithm) (name : Ident) (ctx : EvalCtx)
    : EvalM (Option ResolvedProperty × List OpenAdmission) := do
  let ctx' := { ctx.push a with headScope := some (scopeInContext a ctx) }
  let (resolvedOpens, admissions) <- resolveAllOpens a ctx'
  let mut hits : List OpenPropertyHit := []
  for ri in resolvedOpens do
    match Algorithm.lookupPropDefPublic? ri.lib name with
    | some prop =>
        hits := {
          provider := ri.key,
          property := {
            owner := ri.lib,
            binding := prop,
            alg := childOfInContext ri.lib prop.alg ctx
          }
        } :: hits
    | none => pure ()
  hits := hits.reverse

  -- SELECTION IS BY VISIBILITY ONLY: a public member is provided by its open whatever its
  -- exposure (it takes part in precedence and ambiguity like any provided name), and
  -- accessibility is checked on the selected member afterwards, from the site — the
  -- algorithm whose body reads the name (the original context's head), not the level
  -- whose opens are consulted. Which declaration a name selects therefore never depends
  -- on exposure, which is what lets the surface layer reproduce the selection before
  -- exposure is classified.
  match hits with
  | [] => pure (none, admissions)
  | [h] =>
      let refusal := Error.localOnlyProperty h.provider name h.property.binding.exposure
      if legacyMemberAccessible? ctx h.property.owner h.property.binding then
        pure (some { h.property with
          openAccess := some { reads := legacyMemberAccessActivations ctx h.property.owner h.property.binding,
                               refusal := refusal } }, admissions)
      else
        .error refusal
  | hs => .error (Error.ambiguousOpen name (hs.map (fun hit => hit.provider)))


/-- **The `open` lookup of one level is the former one**, the provided member's admission carrying the
    former evidence. -/
theorem lookupOpenProperties_eq_legacy : lookupOpenProperties = legacyLookupOpenProperties := by
  funext a name ctx
  simp only [lookupOpenProperties, legacyLookupOpenProperties]
  apply bind_congr
  rintro ⟨resolvedOpens, admissions⟩
  dsimp only
  apply bind_congr
  intro hits
  rcases hits.reverse with _ | ⟨h, _ | ⟨h2, rest⟩⟩
  · rfl
  · dsimp only
    rw [admitMember?_eq_legacy]
    cases legacyMemberAccessible? ctx h.property.owner h.property.binding <;> rfl
  · rfl

/-- Every value a computation completes with satisfies `P` (from every state). -/
def Post {α : Type} (m : EvalM α) (P : α → Prop) : Prop :=
  ∀ s a t, m.runState s = (.ok a, t) → P a

theorem post_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Post (pure a : EvalM α) P := by
  intro s b t hr
  cases hr
  exact h

theorem post_error {α : Type} {P : α → Prop} (e : Error) : Post (EvalM.error e : EvalM α) P := by
  intro s b t hr
  cases hr

theorem post_throw {α : Type} {P : α → Prop} (e : Error) : Post (throw e : EvalM α) P := by
  intro s b t hr
  cases hr

theorem post_bind {α β : Type} {m : EvalM α} {f : α → EvalM β} {P : β → Prop} (h : ∀ a, Post (f a) P) :
    Post (m >>= f) P := by
  intro s b t hr
  rw [EvalM.bind_runState] at hr
  rcases hm : m.runState s with ⟨_ | a, s'⟩ <;> rw [hm] at hr
  · cases hr
  · exact h a s' b t hr

/-- Binding continuations that agree on every value the computation completes with. -/
theorem bind_congr_post {α β : Type} {m : EvalM α} {P : α → Prop} {f g : α → EvalM β} (hm : Post m P)
    (h : ∀ a, P a → f a = g a) : m >>= f = m >>= g := by
  apply evalM_ext
  intro s
  rw [EvalM.bind_runState, EvalM.bind_runState]
  rcases hr : m.runState s with ⟨_ | a, t⟩
  · rfl
  · dsimp only
    rw [h a (hm s a t hr)]

/-- THE OPEN EVIDENCE OF A SELECTION in the context `ctx`: an admission it reports for its provided
    member (`ResolvedProperty.openAccess`) carries the former evidence of that member's access in
    `ctx` — what the former consumer resolved again (`noteOpenAccess` at HEAD). -/
def OpenEvidence (ctx : EvalCtx) (r : ResolvedProperty) : Prop :=
  ∀ access, r.openAccess = some access → access.reads = legacyMemberAccessActivations ctx r.owner r.binding

/-- The levels' target admissions a chain lookup attaches keep the provided member's evidence. -/
theorem openEvidence_with_admissions {ctx : EvalCtx} {r : ResolvedProperty} (h : OpenEvidence ctx r)
    (admissions : List OpenAdmission) : OpenEvidence ctx { r with openAdmissions := admissions } := h

/-- A selection without an `open` admission has the open evidence vacuously. -/
theorem openEvidence_of_none {ctx : EvalCtx} {r : ResolvedProperty} (h : r.openAccess = none) :
    OpenEvidence ctx r := by
  intro access hacc
  rw [h] at hacc
  cases hacc

/-- One level's `open` lookup reports the provided member's admission with its evidence. -/
theorem lookupOpenProperties_evidence (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    Post (lookupOpenProperties a name ctx) (fun x => ∀ r, x.1 = some r → OpenEvidence ctx r) := by
  unfold lookupOpenProperties
  apply post_bind
  rintro ⟨resolvedOpens, admissions⟩
  apply post_bind
  intro hits
  dsimp only
  rcases hits.reverse with _ | ⟨h, _ | ⟨h2, rest⟩⟩
  · refine post_pure ?_
    intro r hr
    cases hr
  · dsimp only
    cases hadm : admitMember? ctx h.property.owner h.property.binding with
    | none => exact post_error _
    | some reads =>
      refine post_pure ?_
      intro r hr
      cases hr
      intro access hacc
      cases hacc
      exact admitMember?_evidence hadm
  · exact post_error _

/-- The parent chain's `open` lookups report the provided member's admission with its evidence. -/
theorem lookupOpenPropertiesInParentChain_evidence (name : Ident) (ctx : EvalCtx) :
    ∀ (sc : ScopeCtx),
      Post (lookupOpenPropertiesInParentChain sc name ctx) (fun x => ∀ r, x.1 = some r → OpenEvidence ctx r)
  | .mk parent ps op props out br act id => by
    intro s x t hr
    unfold lookupOpenPropertiesInParentChain at hr
    rw [EvalM.bind_runState] at hr
    rcases hl : (lookupOpenProperties (Algorithm.forOpens (.mk parent ps op props out br act id)) name ctx).runState s
      with ⟨_ | ⟨found, level⟩, s'⟩
    · rw [hl] at hr
      cases hr
    · rw [hl] at hr
      cases found with
      | some r =>
        dsimp only at hr
        cases hr
        exact lookupOpenProperties_evidence _ name ctx _ _ _ hl
      | none =>
        dsimp only at hr
        cases parent with
        | none =>
          dsimp only at hr
          cases hr
          intro r hr'
          cases hr'
        | some sc' =>
          dsimp only at hr
          rw [EvalM.bind_runState] at hr
          rcases hp : (lookupOpenPropertiesInParentChain sc' name ctx).runState s' with ⟨_ | ⟨found', later⟩, s''⟩
          · rw [hp] at hr
            cases hr
          · rw [hp] at hr
            dsimp only at hr
            cases hr
            exact lookupOpenPropertiesInParentChain_evidence name ctx sc' _ (found', later) _ hp

/-- The chain's `open` lookup reports the provided member's admission with its evidence. -/
theorem lookupOpenPropertiesInChain_evidence (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    Post (lookupOpenPropertiesInChain a name ctx) (fun x => ∀ r, x = some r → OpenEvidence ctx r) := by
  unfold lookupOpenPropertiesInChain
  intro s x t hr
  rw [EvalM.bind_runState] at hr
  rcases hl : (lookupOpenProperties a name ctx).runState s with ⟨_ | ⟨found, level⟩, s'⟩ <;> rw [hl] at hr
  · cases hr
  · cases found with
    | some r =>
      cases hr
      intro r' hr'
      cases hr'
      exact openEvidence_with_admissions (lookupOpenProperties_evidence a name ctx _ _ _ hl r rfl) level
    | none =>
      dsimp only at hr
      cases hp : Algorithm.parent a with
      | none =>
        rw [hp] at hr
        cases hr
        intro r hr'
        cases hr'
      | some sc =>
        rw [hp] at hr
        dsimp only at hr
        rw [EvalM.bind_runState] at hr
        rcases hc : (lookupOpenPropertiesInParentChain sc name ctx).runState s' with ⟨_ | ⟨found', later⟩, s''⟩ <;>
          rw [hc] at hr
        · cases hr
        · cases found' with
          | some r =>
            cases hr
            intro r' hr'
            cases hr'
            exact openEvidence_with_admissions
              (lookupOpenPropertiesInParentChain_evidence name ctx sc _ _ _ hc r rfl) _
          | none =>
            cases hr
            intro r hr'
            cases hr'

/-- A structural parent-chain hit carries no `open` admission. -/
theorem lookupInParentsStructuralProperty_openAccess {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : lookupInParentsStructuralProperty sc name = some r) : r.openAccess = none := by
  unfold lookupInParentsStructuralProperty at h
  cases hp : parentProperty? sc name with
  | none => rw [hp] at h; cases h
  | some lp =>
    rw [hp] at h
    cases h
    rfl

/-- **Every selection of the lexical lookup carries the former evidence** of the member an `open`
    provided, in the lookup's own context. -/
theorem lookupLexicalPropertyRaw_evidence (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    Post (lookupLexicalPropertyRaw a name ctx) (OpenEvidence ctx) := by
  unfold lookupLexicalPropertyRaw
  cases hl : Algorithm.lookupPropDefAny? a name with
  | some prop =>
    exact post_pure (openEvidence_of_none rfl)
  | none =>
    dsimp only
    have hchain : Post (lookupOpenPropertiesInChain a name ctx >>= fun found =>
        match found with
        | some r => pure r
        | none => .error (Error.unknownName name)) (OpenEvidence ctx) := by
      intro s r t hr
      rw [EvalM.bind_runState] at hr
      rcases hc : (lookupOpenPropertiesInChain a name ctx).runState s with ⟨_ | found, s'⟩ <;> rw [hc] at hr
      · cases hr
      · cases found with
        | some r' =>
          cases hr
          exact lookupOpenPropertiesInChain_evidence a name ctx _ _ _ hc _ rfl
        | none => cases hr
    cases hp : Algorithm.parent a with
    | none => exact hchain
    | some sc =>
      dsimp only
      cases hs : lookupInParentsStructuralProperty sc name with
      | some r =>
        try dsimp only
        -- A refused duplicate selects nothing; an admitted parent-chain hit carries no `open` admission.
        cases hd : parentPropertyDuplicate? sc name with
        | some refusal =>
          intro s r' t hr
          cases hr
        | none =>
          try dsimp only
          exact post_pure (openEvidence_of_none (lookupInParentsStructuralProperty_openAccess hs))
      | none => exact hchain

/-- The former consumer of a selection (HEAD `a21e4336`), verbatim but for the frozen recording step:
    it resolved the provided member's owners AGAIN, in the consuming context. -/
def legacyNoteOpenAccess (ctx : EvalCtx) (resolved : ResolvedProperty) : EvalM Unit :=
  match resolved.openAccess with
  | some access => do
      resolved.openAdmissions.forM (noteOpenAdmission ctx)
      legacyNoteMemberAccess ctx resolved.owner resolved.binding access.refusal
  | none => pure ()

/-- On a selection with the open evidence, the consumer recording the reported evidence IS the former
    consumer. -/
theorem noteOpenAccess_eq_legacy {ctx : EvalCtx} {r : ResolvedProperty} (h : OpenEvidence ctx r) :
    noteOpenAccess ctx r = legacyNoteOpenAccess ctx r := by
  unfold noteOpenAccess legacyNoteOpenAccess
  cases hacc : r.openAccess with
  | none => rfl
  | some access =>
    dsimp only
    rw [h access hacc]
    rfl

/-- The former noted lexical lookup (HEAD `a21e4336`), verbatim but for the frozen consumer. -/
def legacyLookupLexicalPropertyNoted (a : Algorithm) (name : Ident) (ctx : EvalCtx) : EvalM ResolvedProperty := do
  let resolved <- lookupLexicalPropertyRaw a name ctx
  legacyNoteOpenAccess ctx resolved
  pure resolved

/-- **THE NOTED LEXICAL LOOKUP IS THE FORMER ONE**: the evidence the lookup reports for an
    `open`-provided member is the evidence the former consumer resolved again, in the same context —
    so every outcome, the cell records written inside a retained cell's computation and every exit
    state are unchanged. -/
theorem lookupLexicalPropertyNoted_eq_legacy : lookupLexicalPropertyNoted = legacyLookupLexicalPropertyNoted := by
  funext a name ctx
  unfold lookupLexicalPropertyNoted legacyLookupLexicalPropertyNoted
  exact bind_congr_post (lookupLexicalPropertyRaw_evidence a name ctx)
    (fun r hr => by rw [noteOpenAccess_eq_legacy hr])

/-! ## 4. The static alias path step -/

/-- The former member walk of a static alias path (HEAD `a21e4336`), verbatim but for the frozen gate
    and recording step. -/
def legacyAliasStepNavigateWith (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (stepCtx : EvalCtx) (notStatic : Error) :
    Algorithm → Option ResolvedProperty → String → List Ident → EvalM (Option ResolvedProperty)
  | _, last, _, [] => pure last
  | value, _, receiverName, member :: rest => do
      let some receiver <- structureOf value stepCtx | .error notStatic
      match Algorithm.lookupPropDefAny? receiver member with
      | some p =>
          if !(legacyMemberAccessible? stepCtx receiver p) then
            .error (Error.localOnlyProperty receiverName member p.exposure)
          else do
            legacyNoteMemberAccess stepCtx receiver p (Error.localOnlyProperty receiverName member p.exposure)
            let wired := childOfInContext receiver p.alg stepCtx
            legacyAliasStepNavigateWith structureOf stepCtx notStatic wired
              (some { owner := receiver, binding := p, alg := wired }) (receiverName ++ "." ++ member) rest
      | none =>
          if Algorithm.conditionalBranchesDefineProperty receiver member then
            .error (Error.localOnlyProperty receiverName member .localConditional)
          else
            .error notStatic


/-- **The static alias path walk is the former one**, for every structure answer: the walk as it stood
    until the duplicate refusal (`historicalAliasStepNavigateWith`, ledger E-39). -/
theorem aliasStepNavigateWith_eq_legacy : historicalAliasStepNavigateWith = legacyAliasStepNavigateWith := by
  funext structureOf stepCtx notStatic value last receiverName members
  induction members generalizing value last receiverName with
  | nil => rfl
  | cons member rest ih =>
    simp only [historicalAliasStepNavigateWith, legacyAliasStepNavigateWith]
    apply bind_congr
    intro found
    cases found with
    | none => rfl
    | some receiver =>
      dsimp only
      cases Algorithm.lookupPropDefAny? receiver member with
      | none => rfl
      | some p =>
        dsimp only
        rw [admitMember?_eq_legacy]
        cases legacyMemberAccessible? stepCtx receiver p with
        | false => rfl
        | true =>
          simp only [ih]
          rfl

/-! ## 5. The plan route -/

/-- The former plan-route classification (HEAD `a21e4336`), verbatim but for the former dot decision
    and the frozen recording step, which resolved the owners AGAIN (the selection's evidence unused). -/
def legacyClassifyPlanRouteWith (resolveReceiver? : Expr → EvalCtx → EvalM (Option Algorithm))
    (algorithmRoute : Expr → EvalCtx → EvalM Bool) (shape : NeedPlan.CallShape) : EvalM PlanRoute := do
  match shape.form with
  | .call =>
    match linkEdge? shape.callee with
    | some (receiver, _) => if ← algorithmRoute receiver shape.caller then pure .algorithm else pure .call
    | none => pure .call
  | .dot receiver name _ =>
    match legacySelectDotEdge shape.caller receiver name (← resolveReceiver? receiver shape.caller) with
    | .error err => throw err
    | .ok (.member targetAlg p _) => do
      -- The admitted member access is an input read of a retained cell's computation (ledger R-1).
      legacyNoteMemberAccess shape.caller targetAlg p (Error.localOnlyProperty (openExprName receiver) name p.exposure)
      pure .call
    | .ok (.miss kind) => pure kind.planRoute


/-- **The plan route is the former one**, for every receiver probe and route fact: the route as it stood
    until the duplicate refusal (`historicalClassifyPlanRouteWith`, ledger E-39). -/
theorem classifyPlanRouteWith_eq_legacy : historicalClassifyPlanRouteWith = legacyClassifyPlanRouteWith := by
  funext resolveReceiver? algorithmRoute shape
  simp only [historicalClassifyPlanRouteWith, legacyClassifyPlanRouteWith, ← selectDotEdge_eq_legacy]
  cases shape.form with
  | call => rfl
  | dot receiver name fallback =>
    dsimp only
    apply bind_congr
    intro t
    cases hsel : historicalSelectDotEdge shape.caller receiver name t with
    | error e => rfl
    | ok sel =>
      cases sel with
      | miss kind => rfl
      | member a p reads =>
        obtain ⟨-, rfl⟩ := historicalSelectDotEdge_member_evidence hsel
        rfl

/-! ## 6. The three evaluator bodies, at every evaluator answer -/

/-- The former structural projection of a dot path (HEAD `a21e4336`), verbatim but for the frozen gate,
    the frozen recording step and the former noted lookup. -/
def legacyProjectNeedStructuralMember (rec : EvalRec) (source : Expr) (ctx : EvalCtx) : EvalM (Option Algorithm) := do
  match source with
  | .dotMember receiver name _ none =>
      let container <- rec.projectNeedStructuralMember receiver ctx
      let some selected := container | return none
      -- M4★: the receiver's members are its STRUCTURE's — a transparent reference navigates its
      -- target's, a carrier only its own (no inheritance).
      let some algorithm <- rec.resolveAliasStructure selected ctx | return none
      match Algorithm.lookupPropDefAny? algorithm name with
      | some property =>
          if !(legacyMemberAccessible? ctx algorithm property) then
            throw (Error.localOnlyProperty (openExprName receiver) name property.exposure)
          legacyNoteMemberAccess ctx algorithm property (Error.localOnlyProperty (openExprName receiver) name property.exposure)
          pure (some (childOfInContext algorithm property.alg ctx))
      | none =>
          if Algorithm.conditionalBranchesDefineProperty algorithm name then
            throw (Error.localOnlyProperty (openExprName receiver) name .localConditional)
          return none
  | .resolve name =>
      match ctx.callStack with
      | owner :: _ => pure (some (<- legacyLookupLexicalPropertyNoted owner name ctx).alg)
      | [] => throw (Error.unknownName name)
  | .algorithmExpr algorithm => pure (some (wireToCaller ctx algorithm))
  -- L2 (META-S3-1): a parameter head is its supplied cell's TYPED CALLABLE outcome — absence is
  -- `none`, and a runtime projection failure propagates whatever its kind (never read as absence).
  | .param x => rec.projectParameterCallable x ctx
  | _ => pure none


/-- The former receiver probe (HEAD `a21e4336`), verbatim but for the frozen gate, the frozen recording
    step and the former noted lookup. -/
def legacyResolveDotReceiver? (rec : EvalRec) (e : Expr) (ctx : EvalCtx) : EvalM (Option Algorithm) :=
  match e with
  | .dotMember o n _ none =>
      do
        match <- rec.resolveDotReceiver? o ctx with
        | some a =>
            match Algorithm.lookupPropDefAny? a n with
            | some p =>
                if !(legacyMemberAccessible? ctx a p) then
                  .error (Error.localOnlyProperty (openExprName o) n p.exposure)
                else do
                  legacyNoteMemberAccess ctx a p (Error.localOnlyProperty (openExprName o) n p.exposure)
                  -- The navigated member is read through its STRUCTURE (M4★): a member that is a
                  -- transparent reference navigates its target, a carrier itself, and a value-only
                  -- runtime reference makes the next edge an ordinary dot result.
                  match <- rec.resolveAliasStructure (childOfInContext a p.alg ctx) ctx with
                  | some member => pure (some member)
                  | none => some <$> rec.resolveAlg e ctx
            | none =>
                if Algorithm.conditionalBranchesDefineProperty a n then
                  .error (Error.localOnlyProperty (openExprName o) n .localConditional)
                else
                  -- Structural miss: the edge is an ordinary dot result.
                  some <$> rec.resolveAlg e ctx
        -- A value receiver makes the edge an ordinary dot result too.
        | none => some <$> rec.resolveAlg e ctx
  -- A written receiver HEAD is navigated through its STRUCTURE (M4★ whole-algorithm transport): a
  -- transparent reference is its target — its members, its context, its accessibility — and a
  -- structural carrier its OWN declarations only (never its forwarding target's members). A
  -- value-only runtime reference has no structure: the edge is an ordinary dot result.
  -- C#: `Evaluator.ResolveReceiverHead`.
  | .resolve n =>
      match ctx.callStack with
      | a :: _ => do
          let resolved <- legacyLookupLexicalPropertyNoted a n ctx
          rec.resolveAliasStructure resolved.alg ctx
      | [] => .error (Error.unknownName n)
  | .algorithmExpr a => rec.resolveAliasStructure (wireToCaller ctx a) ctx
  -- L2 (META-S3-1): a parameter head is its cell's TYPED CALLABLE outcome.
  | .param x => rec.projectParameterCallable x ctx
  -- Every other head is a written value shape: no identity is the absence report.
  | _ => do
      match <- evalAttempt (rec.resolveAlg e ctx) with
      | .ok a => pure (some a)
      | .error (.notAnAlgorithm _) => pure none
      | .error err => .error err


/-- The former dot evaluation (HEAD `a21e4336`), verbatim but for the former dot decision and the frozen
    recording step, which resolved the owners AGAIN (the selection's evidence unused). -/
def legacyEvalDotCallCounted (rec : EvalRec) (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult := do
  -- The receiver's TYPED identity (META-S3-1, L2): `none` is a value receiver; a failure — a
  -- parameter cell's runtime projection failure of any kind included — propagates.
  let targetAlg? <- rec.resolveDotReceiver? target ctx
  -- ONE structural lookup decides the route, whatever the member's spelling (`selectDotEdge`,
  -- META-S3-4: the same decision an invocation plan's route takes): a declared member wins (a
  -- member named `string` included — Q-17 S-C), its accessibility from THIS site is decided
  -- afterwards, a branch-only member is the local-only error, and only a structural MISS (a
  -- value receiver declares no member) takes the miss route.
  match legacySelectDotEdge ctx target name targetAlg? with
  | .error err => throw err
  | .ok (.member targetAlg p _) => do
      -- The admitted member access is an input read of a retained cell's computation (ledger R-1).
      legacyNoteMemberAccess ctx targetAlg p (Error.localOnlyProperty (openExprName target) name p.exposure)
      -- A member that is an alias is read through its VALUE terminal and called through its
      -- INVOCATION target (OD-E, M4★; C#: `EvalAliasMemberCounted`): a read uses the TERMINAL
      -- binding's zero-argument entry (or a runtime alias's binding cell), never one of its own; a
      -- call publishes under the target's origin (`.bound` → `aliasOriginBinding?`).
      match argsOpt with
      | none =>
          match <- rec.resolveAliasValueTarget (childOfInContext targetAlg p.alg ctx) ctx with
          | terminal@(.runtime _ _) => reCountValueBoundary <$> EvalBody.terminalAccess rec terminal ctx env
          | terminal =>
            let wired := terminal.alg
            -- A structurally navigated member read with NO argument list is an
            -- ordinary zero-argument value demand, so the ONE law decides
            -- (`acceptsZeroArgumentValueDemand`) and the rejection names the
            -- member's true minimum supply (`minimumSuppliedSlots`), never its
            -- flattened declared capture count. The read is the TERMINAL binding's (the
            -- member's own when it is no alias), and a read crossing a carrier is nested (Q-36).
            match flatBinderUserEquivalent? wired with
            | some simple =>
                if acceptsZeroArgumentValueDemand simple then
                  reCountValueBoundary <$> withMissingOutputNesting terminal.nested
                    (rec.evalZeroArgPropertyAccessCounted .structural (terminal.ownerOr targetAlg) (terminal.bindingOr p) simple ctx env)
                else
                  .error (Error.arityMismatch
                    (ParameterPattern.minimumSuppliedSlots (Algorithm.parameterPatterns simple)) 0)
            | none =>
                if acceptsZeroArgumentValueDemand wired then
                  reCountValueBoundary <$> withMissingOutputNesting terminal.nested
                    (rec.evalZeroArgPropertyAccessCounted .structural (terminal.ownerOr targetAlg) (terminal.bindingOr p) wired ctx env)
                else
                  match wired with
                  | .conditional _ _ _ _ => .error (Error.noMatchingBranch name)
                  | _ =>
                      .error (Error.arityMismatch
                        (ParameterPattern.minimumSuppliedSlots (Algorithm.parameterPatterns wired)) 0)
      | some args =>
          rec.evalResolvedCallCounted (<- rec.resolveAliasTarget (childOfInContext targetAlg p.alg ctx) ctx) args ctx env name (.bound targetAlg p)
  | .ok (.miss .string) =>
      -- `string` is the number-to-text intrinsic (DOT-08) — it takes the extension call's
      -- place, so a lexical `string` is never consulted.
      -- The intrinsic is a ZERO-parameter member: a written argument list is
      -- formed like every call's supply (explicit spreads opened, every other
      -- slot a suspended need) and rejected by its cardinality before any
      -- argument or the receiver is demanded, exactly as `Obj.V(1)` is for a
      -- declared zero-parameter member; `x.string()` (an empty list) stays the
      -- intrinsic.
      -- C#: `RejectDotStringIntrinsicArguments`.
      match targetAlg? with
      | some targetAlg => do
        rec.rejectDotStringIntrinsicArguments argsOpt ctx env
        -- A receiver that is an alias is demanded as its VALUE terminal (OD-E, M4★; C#:
        -- `EvalAliasDotStringCounted`; the VALUE chase): the law below is judged on the terminal's
        -- algorithm, while the read keeps the alias, so every shape reads the TERMINAL binding's
        -- cached entry (an inline carrier through the demand funnel's alias arm).
        let valueAlg := (<- rec.resolveAliasValueTarget targetAlg ctx).alg
        -- The receiver is demanded for its VALUE with zero arguments. A PARAMETER
        -- bound to a supplied cell is a VALUE demand of that cell (CALL-06): the
        -- first demand evaluates the written argument once, and its outcome is
        -- reported exactly as that argument reports it, as every other read of the
        -- parameter reports it — `Show(v) = v.string` / `Show(Inc)` is Inc's
        -- property-context arity error, `Show({ x + 1 })` the block's
        -- `unresolvedImplicitParams`, a clause family its own `noMatchingBranch` —
        -- never a report re-judged against the parameter's callable. Every other
        -- receiver is judged by the ONE zero-argument demand law from the resolved
        -- receiver's signature before its body is entered: `Inc.string` with
        -- `Inc(x)` is the property arity error, a navigated parameterized member the
        -- bare one, and a written parameterized block `unresolvedImplicitParams`.
        -- The receiver is then READ like a value position reads it
        -- (`evalDotStringReceiverValue`): a named property through its cached
        -- property access, a parameter through its bound value.
        -- C#: `EvalDotStringReceiverAlgOutput`.
        if !(<- hasSuppliedParameterCell target ctx env) then
          match zeroArgumentDemandError? (some target) valueAlg with
          | some err => .error err
          | none => pure ()
        let val <- rec.evalDotStringReceiverValue target targetAlg ctx env
        let out <- resultToString val
        pure (out, Result.valueCount out)
      | none => do
        rec.rejectDotStringIntrinsicArguments argsOpt ctx env
        let val <- withNestedMissingOutput (rec.eval target ctx env)
        let out <- resultToString val
        pure (out, Result.valueCount out)
  | .ok (.miss .invoke) =>
      -- `Invoke` is the call-reference intrinsic (CallReference S1, J1) — it takes the
      -- extension call's place, so a lexical `Invoke` is never consulted. The argument list
      -- is a route fact checked BEFORE the receiver is demanded: a bare `R.Invoke` is
      -- refused, a non-empty list is the zero-parameter cardinality rejection. The receiver
      -- is then read exactly as the `string` intrinsic reads it (alias target, the
      -- zero-argument demand law, the ordinary value read) and must be a call reference.
      match targetAlg? with
      | some targetAlg => do
        rec.rejectInvokeIntrinsicArguments argsOpt ctx env
        let valueAlg := (<- rec.resolveAliasValueTarget targetAlg ctx).alg
        if !(<- hasSuppliedParameterCell target ctx env) then
          match zeroArgumentDemandError? (some target) valueAlg with
          | some err => .error err
          | none => pure ()
        let val <- rec.evalDotStringReceiverValue target targetAlg ctx env
        rec.invokeCallReferenceValue val
      | none => do
        rec.rejectInvokeIntrinsicArguments argsOpt ctx env
        let val <- withNestedMissingOutput (rec.eval target ctx env)
        rec.invokeCallReferenceValue val
  | .ok (.miss .arguments) =>
      -- `Arguments` is the call-reference ARGUMENT VIEW intrinsic (CallReference S2) — it
      -- takes the extension call's place, so a lexical `Arguments` is never consulted. A
      -- written argument list is refused as a route fact before the receiver is demanded;
      -- the receiver is read exactly as the `Invoke` intrinsic reads it and must be a call
      -- reference. Nothing else runs.
      match targetAlg? with
      | some targetAlg => do
        rejectArgumentsIntrinsicArguments argsOpt
        let valueAlg := (<- rec.resolveAliasValueTarget targetAlg ctx).alg
        if !(<- hasSuppliedParameterCell target ctx env) then
          match zeroArgumentDemandError? (some target) valueAlg with
          | some err => .error err
          | none => pure ()
        let val <- rec.evalDotStringReceiverValue target targetAlg ctx env
        argumentsOfValue val
      | none => do
        rejectArgumentsIntrinsicArguments argsOpt
        let val <- withNestedMissingOutput (rec.eval target ctx env)
        argumentsOfValue val
  | .ok (.miss .algorithm) =>
      -- `Algorithm` is the callable-projection intrinsic (META-S3-1, CR-14) — it takes the
      -- extension call's place, so a lexical `Algorithm` is never consulted. The receiver is
      -- read exactly as the `Invoke` intrinsic reads it; bare, the edge is the captured
      -- callee's VALUE, with arguments a fresh call of it.
      match targetAlg? with
      | some targetAlg => do
        let val <- rec.referenceReceiverValue target targetAlg ctx env
        rec.algorithmOfValue val argsOpt ctx env
      | none => do
        let val <- withNestedMissingOutput (rec.eval target ctx env)
        rec.algorithmOfValue val argsOpt ctx env
  | .ok (.miss .extension) =>
      rec.callLexicalWithReceiverCounted name target fallback argsOpt ctx env


/-- **The structural projection of a dot path is the former one**, for every evaluator answer `rec`: the
    projection as it stood until the duplicate refusal (`historicalProjectNeedStructuralMember`, ledger
    E-39). -/
theorem projectNeedStructuralMember_eq_legacy (rec : EvalRec) (source : Expr) (ctx : EvalCtx) :
    historicalProjectNeedStructuralMember rec source ctx = legacyProjectNeedStructuralMember rec source ctx := by
  unfold historicalProjectNeedStructuralMember legacyProjectNeedStructuralMember
  rw [← lookupLexicalPropertyNoted_eq_legacy]
  cases source with
  | dotMember receiver name fb args =>
    cases args with
    | some _ => rfl
    | none =>
      dsimp only
      apply bind_congr
      intro container
      cases container with
      | none => rfl
      | some selected =>
        dsimp only
        apply bind_congr
        intro found
        cases found with
        | none => rfl
        | some algorithm =>
          dsimp only
          cases Algorithm.lookupPropDefAny? algorithm name with
          | none => rfl
          | some property =>
            dsimp only
            rw [admitMember?_eq_legacy]
            cases legacyMemberAccessible? ctx algorithm property <;> rfl
  | _ => rfl

/-- **The receiver probe is the former one**, for every evaluator answer `rec`: the probe as it stood until
    the duplicate refusal (`historicalResolveDotReceiver?`, ledger E-39). -/
theorem resolveDotReceiver_eq_legacy (rec : EvalRec) (e : Expr) (ctx : EvalCtx) :
    historicalResolveDotReceiver? rec e ctx = legacyResolveDotReceiver? rec e ctx := by
  unfold historicalResolveDotReceiver? legacyResolveDotReceiver?
  rw [← lookupLexicalPropertyNoted_eq_legacy]
  cases e with
  | dotMember o n fb args =>
    cases args with
    | some _ => rfl
    | none =>
      dsimp only
      apply bind_congr
      intro found
      cases found with
      | none => rfl
      | some a =>
        dsimp only
        cases Algorithm.lookupPropDefAny? a n with
        | none => rfl
        | some p =>
          dsimp only
          rw [admitMember?_eq_legacy]
          cases legacyMemberAccessible? ctx a p <;> rfl
  | _ => rfl

/-- **The dot evaluation is the former one**, for every evaluator answer `rec`: the selected member's
    evidence is the evidence the former evaluation resolved again. The evaluation as it stood until the
    duplicate refusal (`historicalEvalDotCallCounted`, ledger E-39). -/
theorem evalDotCallCounted_eq_legacy (rec : EvalRec) (target : Expr) (name : Ident) (fallback : Expr)
    (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    historicalEvalDotCallCounted rec target name fallback argsOpt ctx env =
      legacyEvalDotCallCounted rec target name fallback argsOpt ctx env := by
  unfold historicalEvalDotCallCounted legacyEvalDotCallCounted
  rw [← selectDotEdge_eq_legacy]
  apply bind_congr
  intro t
  cases hsel : historicalSelectDotEdge ctx target name t with
  | error e => rfl
  | ok sel =>
    cases sel with
    | miss kind => cases kind <;> rfl
    | member a p reads =>
      obtain ⟨-, rfl⟩ := historicalSelectDotEdge_member_evidence hsel
      rfl

/-- The three bodies at one evaluator step, for every evaluator answer `rec`: the step as it stood until
    the duplicate refusal (`historicalEvalStep`, ledger E-39). -/
theorem step_eq_legacy (rec : EvalRec) :
    (∀ source ctx, historicalEvalStep rec (.projectNeedStructuralMember source ctx) =
      legacyProjectNeedStructuralMember rec source ctx) ∧
    (∀ e ctx, historicalEvalStep rec (.resolveDotReceiver? e ctx) = legacyResolveDotReceiver? rec e ctx) ∧
    (∀ target name fallback argsOpt ctx env,
      historicalEvalStep rec (.evalDotCallCounted target name fallback argsOpt ctx env) =
        legacyEvalDotCallCounted rec target name fallback argsOpt ctx env) :=
  ⟨projectNeedStructuralMember_eq_legacy rec, resolveDotReceiver_eq_legacy rec,
   evalDotCallCounted_eq_legacy rec⟩

/-- At EVERY fuel, each body is the former body over the children one fuel lower: the fuel evaluator as
    it stood until the duplicate refusal (`historicalEvalFuel`, ledger E-39). -/
theorem fuel_eq_legacy (n : Nat) :
    (∀ source ctx, historicalEvalFuel (n + 1) (.projectNeedStructuralMember source ctx) =
      (legacyProjectNeedStructuralMember (historicalEvalFuel n) source ctx).normalizeIncomplete) ∧
    (∀ e ctx, historicalEvalFuel (n + 1) (.resolveDotReceiver? e ctx) =
      (legacyResolveDotReceiver? (historicalEvalFuel n) e ctx).normalizeIncomplete) ∧
    (∀ target name fallback argsOpt ctx env,
      historicalEvalFuel (n + 1) (.evalDotCallCounted target name fallback argsOpt ctx env) =
        (legacyEvalDotCallCounted (historicalEvalFuel n) target name fallback argsOpt ctx env).normalizeIncomplete) := by
  obtain ⟨h1, h2, h3⟩ := step_eq_legacy (historicalEvalFuel n)
  exact ⟨fun source ctx => by rw [historicalEvalFuel_succ, h1], fun e ctx => by rw [historicalEvalFuel_succ, h2],
    fun target name fallback argsOpt ctx env => by rw [historicalEvalFuel_succ, h3]⟩

end KatLang.MemberAdmissionSites
