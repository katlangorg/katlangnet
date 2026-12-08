import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.EvaluatorCore

/-!
# A member its receiver declares twice is refused: the dot route before the refusal, frozen (ledger E-39)

Until the owner decision of 2026-12-07 (option 2), a dot edge `X.M` selected the FIRST declaration of `M` in its
receiver `X` (`Algorithm.lookupPropDefAny?`) even when `X` declared `M` more than once. Only a host-built tree holds
such a receiver: the parser refuses a second declaration of a name in one scope and the body admission
(`ActivatedBody.admissionError?`) refuses an entered body that holds one, but the dot route reads `X` through its
structure and never enters it. Every consumer of a member selection now refuses it with `duplicateProperty M`
(`memberDuplicate?`) before the member's access is judged, before anything is evaluated and before a miss route is
taken: the dot decision `selectDotEdge`, the receiver navigation `EvalBody.resolveDotReceiver?`, the callable
projection `EvalBody.projectNeedStructuralMember` and the static alias path walk `aliasStepNavigateWith`. The plan
route `classifyPlanRouteWith` and the dot evaluation `EvalBody.evalDotCallCounted` decide through `selectDotEdge`, and
the route facts `EvalBody.algorithmIntrinsicRoute` and `aliasRouteIsIntrinsicWith` read its refusal as `false`, as they
read every selection but the `.Algorithm` miss. An `open` target's member steps keep their own walk.

* § 1 THE SITES AS THEY STOOD, frozen verbatim from HEAD `625b8c8e` (`historicalSelectDotEdge`,
  `historicalAliasStepNavigateWith`, `historicalProjectNeedStructuralMember`, `historicalResolveDotReceiver?`); the two
  definitions that decided through the former dot decision, verbatim but for it (`historicalClassifyPlanRouteWith`,
  `historicalEvalDotCallCounted`); and the evaluator over them: the step (`historicalEvalStep`: the frozen bodies for
  the three dot requests, every other body as it stands) and the fuel evaluator (`historicalEvalFuel`). The frozen
  E-30 layer (`MemberAdmissionSites.lean`) states its equalities over these.
* § 2 THE REFUSAL. `memberDuplicate?` refuses exactly a name its receiver declares more than once
  (`memberDuplicate?_eq_some_iff`); a receiver that declares a name twice selects it (`lookup_of_memberDuplicate`), so
  the dot decision reports the refusal in place of the selection (`selectDotEdge_refuses`), and a miss is never refused
  (`memberDuplicate?_of_miss`). The historical decision reported no error but a local-only one
  (`historicalSelectDotEdge_error`).
* § 3 WHERE THEY AGREE. On a receiver that does not declare the requested name twice the dot decision is the
  historical one (`selectDotEdge_eq_historical`). Where every receiver answer declares no name twice (`NoRepeats`), the
  walk (`aliasStepNavigateWith_eq_historical`), the plan route (`classifyPlanRouteWith_eq_historical`) and the three
  evaluator bodies (`projectNeedStructuralMember_eq_historical`, `resolveDotReceiver_eq_historical`,
  `evalDotCallCounted_eq_historical`) are the historical ones. Every other request is answered by the same body
  (`historicalEvalStep_other`).
* § 4 WHERE THEY DIFFER (`Witness`): `Mid = { D = 1 / D = 2 / 0 }`. The dot decision and the walk refuse `D`; the
  frozen ones select the first declaration (`Witness.current_refuses`, `Witness.historical_selects`,
  `Witness.walk_refuses`, `Witness.historical_walk_selects`, `Witness.decisions_differ`, `Witness.walks_differ`).

Identification of the remaining shared bodies with revision `625b8c8e` is source evidence. Behavioral runs of both
evaluators on the matched host-built programs are in `DotMemberDuplicateRefusalGuards.lean`; the differential rows
are HP-40.
-/

namespace KatLang.DotMemberDuplicateRefusal

/-! ## 1. The sites as they stood, frozen verbatim (HEAD `625b8c8e`)

Each copy differs from HEAD's text only in its name and, for the plan route and the dot evaluation, in the name of the
dot decision it calls. -/

/-- The former dot decision (HEAD `625b8c8e`): a receiver's FIRST declaration of the name, whatever it declares. -/
def historicalSelectDotEdge (ctx : EvalCtx) (target : Expr) (name : Ident) : Option Algorithm → Except Error DotSelection
  | none => .ok (.miss (DotMiss.ofName name))
  | some targetAlg =>
    match Algorithm.lookupPropDefAny? targetAlg name with
    | some p =>
      match admitMember? ctx targetAlg p with
      | none => .error (Error.localOnlyProperty (openExprName target) name p.exposure)
      | some reads => .ok (.member targetAlg p reads)
    | none =>
      if Algorithm.conditionalBranchesDefineProperty targetAlg name then
        .error (Error.localOnlyProperty (openExprName target) name .localConditional)
      else .ok (.miss (DotMiss.ofName name))

/-- The former member walk of a static alias path (HEAD `625b8c8e`). -/
def historicalAliasStepNavigateWith (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (stepCtx : EvalCtx) (notStatic : Error) :
    Algorithm → Option ResolvedProperty → String → List Ident → EvalM (Option ResolvedProperty)
  | _, last, _, [] => pure last
  | value, _, receiverName, member :: rest => do
      let some receiver <- structureOf value stepCtx | .error notStatic
      match Algorithm.lookupPropDefAny? receiver member with
      | some p =>
          match admitMember? stepCtx receiver p with
          | none => .error (Error.localOnlyProperty receiverName member p.exposure)
          | some reads => do
            noteMemberAccess stepCtx reads (Error.localOnlyProperty receiverName member p.exposure)
            let wired := childOfInContext receiver p.alg stepCtx
            historicalAliasStepNavigateWith structureOf stepCtx notStatic wired
              (some { owner := receiver, binding := p, alg := wired }) (receiverName ++ "." ++ member) rest
      | none =>
          if Algorithm.conditionalBranchesDefineProperty receiver member then
            .error (Error.localOnlyProperty receiverName member .localConditional)
          else
            .error notStatic

/-- The former plan-route classification (HEAD `625b8c8e`), over the former dot decision. -/
def historicalClassifyPlanRouteWith (resolveReceiver? : Expr → EvalCtx → EvalM (Option Algorithm))
    (algorithmRoute : Expr → EvalCtx → EvalM Bool) (shape : NeedPlan.CallShape) : EvalM PlanRoute := do
  match shape.form with
  | .call =>
    match linkEdge? shape.callee with
    | some (receiver, _) => if ← algorithmRoute receiver shape.caller then pure .algorithm else pure .call
    | none => pure .call
  | .dot receiver name _ =>
    match historicalSelectDotEdge shape.caller receiver name (← resolveReceiver? receiver shape.caller) with
    | .error err => throw err
    | .ok (.member _ p reads) => do
      -- The admitted member access is an input read of a retained cell's computation (ledger R-1),
      -- through the activations of the selection's own admission evidence.
      noteMemberAccess shape.caller reads (Error.localOnlyProperty (openExprName receiver) name p.exposure)
      pure .call
    | .ok (.miss kind) => pure kind.planRoute

/-- The former callable projection of a dot path (HEAD `625b8c8e`). -/
def historicalProjectNeedStructuralMember (rec : EvalRec) (source : Expr) (ctx : EvalCtx) : EvalM (Option Algorithm) := do
  match source with
  | .dotMember receiver name _ none =>
      let container <- rec.projectNeedStructuralMember receiver ctx
      let some selected := container | return none
      -- M4★: the receiver's members are its STRUCTURE's — a transparent reference navigates its
      -- target's, a carrier only its own (no inheritance).
      let some algorithm <- rec.resolveAliasStructure selected ctx | return none
      match Algorithm.lookupPropDefAny? algorithm name with
      | some property =>
          match admitMember? ctx algorithm property with
          | none => throw (Error.localOnlyProperty (openExprName receiver) name property.exposure)
          | some reads =>
            noteMemberAccess ctx reads (Error.localOnlyProperty (openExprName receiver) name property.exposure)
            pure (some (childOfInContext algorithm property.alg ctx))
      | none =>
          if Algorithm.conditionalBranchesDefineProperty algorithm name then
            throw (Error.localOnlyProperty (openExprName receiver) name .localConditional)
          return none
  | .resolve name =>
      match ctx.callStack with
      | owner :: _ => pure (some (<- lookupLexicalPropertyNoted owner name ctx).alg)
      | [] => throw (Error.unknownName name)
  | .algorithmExpr algorithm => pure (some (wireToCaller ctx algorithm))
  -- L2 (META-S3-1): a parameter head is its supplied cell's TYPED CALLABLE outcome — absence is
  -- `none`, and a runtime projection failure propagates whatever its kind (never read as absence).
  | .param x => rec.projectParameterCallable x ctx
  | _ => pure none

/-- The former receiver navigation (HEAD `625b8c8e`). -/
def historicalResolveDotReceiver? (rec : EvalRec) (e : Expr) (ctx : EvalCtx) : EvalM (Option Algorithm) :=
  match e with
  | .dotMember o n _ none =>
      do
        match <- rec.resolveDotReceiver? o ctx with
        | some a =>
            match Algorithm.lookupPropDefAny? a n with
            | some p =>
                match admitMember? ctx a p with
                | none => .error (Error.localOnlyProperty (openExprName o) n p.exposure)
                | some reads => do
                  noteMemberAccess ctx reads (Error.localOnlyProperty (openExprName o) n p.exposure)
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
          let resolved <- lookupLexicalPropertyNoted a n ctx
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

/-- The former dot evaluation (HEAD `625b8c8e`), over the former dot decision. -/
def historicalEvalDotCallCounted (rec : EvalRec) (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult := do
  -- The receiver's TYPED identity (META-S3-1, L2): `none` is a value receiver; a failure — a
  -- parameter cell's runtime projection failure of any kind included — propagates.
  let targetAlg? <- rec.resolveDotReceiver? target ctx
  -- ONE structural lookup decides the route, whatever the member's spelling (`selectDotEdge`,
  -- META-S3-4: the same decision an invocation plan's route takes): a declared member wins (a
  -- member named `string` included — Q-17 S-C), its accessibility from THIS site is decided
  -- afterwards, a branch-only member is the local-only error, and only a structural MISS (a
  -- value receiver declares no member) takes the miss route.
  match historicalSelectDotEdge ctx target name targetAlg? with
  | .error err => throw err
  | .ok (.member targetAlg p reads) => do
      -- The admitted member access is an input read of a retained cell's computation (ledger R-1),
      -- through the activations of the selection's own admission evidence.
      noteMemberAccess ctx reads (Error.localOnlyProperty (openExprName target) name p.exposure)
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

/-- THE HISTORICAL STEP: the frozen bodies answer the three dot requests; every other body runs as it stands. -/
def historicalEvalStep (rec : EvalRec) : EvalRec := fun c =>
  match c with
  | .projectNeedStructuralMember source ctx => historicalProjectNeedStructuralMember rec source ctx
  | .resolveDotReceiver? e ctx => historicalResolveDotReceiver? rec e ctx
  | .evalDotCallCounted target name fallback argsOpt ctx env =>
    historicalEvalDotCallCounted rec target name fallback argsOpt ctx env
  | c => evalStep rec c

/-- The historical fuel evaluator: the historical step iterated, every answer normalized as `evalFuel` normalizes
    it. -/
def historicalEvalFuel : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | Nat.succ n => fun c => (historicalEvalStep (historicalEvalFuel n) c).normalizeIncomplete

theorem historicalEvalFuel_succ (n : Nat) (c : EvalCall) :
    historicalEvalFuel (n + 1) c = (historicalEvalStep (historicalEvalFuel n) c).normalizeIncomplete := rfl

/-! ## 2. The refusal -/

/-- The refusal names exactly a name its receiver declares more than once. -/
theorem memberDuplicate?_eq_some_iff (receiver : Algorithm) (name : Ident) (e : Error) :
    memberDuplicate? receiver name = some e ↔
      declaresMoreThanOnce (Algorithm.props receiver) name = true ∧ e = Error.duplicateProperty name := by
  unfold memberDuplicate?
  cases declaresMoreThanOnce (Algorithm.props receiver) name <;> simp [eq_comm]

theorem memberDuplicate?_eq_none_iff (receiver : Algorithm) (name : Ident) :
    memberDuplicate? receiver name = none ↔ declaresMoreThanOnce (Algorithm.props receiver) name = false := by
  unfold memberDuplicate?
  cases declaresMoreThanOnce (Algorithm.props receiver) name <;> simp

/-- A list that declares a name more than once declares it: its first declaration is selected. -/
theorem lookupPropDefAny?_isSome_of_declaresMoreThanOnce (ps : List PropDef) (name : Ident)
    (h : declaresMoreThanOnce ps name = true) : (KatLang.lookupPropDefAny? ps name).isSome = true := by
  unfold declaresMoreThanOnce at h
  unfold KatLang.lookupPropDefAny?
  rcases hf : ps.filter (fun p => p.name == name) with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rw [hf] at h
    simp at h
  · rw [hf] at h
    simp at h
  · have hx : x ∈ ps.filter (fun p => p.name == name) := by
      rw [hf]
      simp
    rw [List.mem_filter] at hx
    rw [List.find?_isSome]
    exact ⟨x, hx.1, by simpa using hx.2⟩

/-- A receiver that declares a name more than once selects it. -/
theorem lookup_of_memberDuplicate {receiver : Algorithm} {name : Ident} {e : Error}
    (h : memberDuplicate? receiver name = some e) : ∃ p, Algorithm.lookupPropDefAny? receiver name = some p := by
  have hd := ((memberDuplicate?_eq_some_iff receiver name e).1 h).1
  have hs := lookupPropDefAny?_isSome_of_declaresMoreThanOnce _ _ hd
  unfold Algorithm.lookupPropDefAny?
  exact Option.isSome_iff_exists.1 hs

/-- A name the receiver does not declare is never refused. -/
theorem memberDuplicate?_of_miss {receiver : Algorithm} {name : Ident}
    (h : Algorithm.lookupPropDefAny? receiver name = none) : memberDuplicate? receiver name = none := by
  cases hd : memberDuplicate? receiver name with
  | none => rfl
  | some e =>
    obtain ⟨p, hp⟩ := lookup_of_memberDuplicate hd
    rw [h] at hp
    cases hp

/-- **The dot decision refuses a duplicated member** in place of selecting it, whatever its access. -/
theorem selectDotEdge_refuses {ctx : EvalCtx} {target : Expr} {name : Ident} {receiver : Algorithm} {e : Error}
    (h : memberDuplicate? receiver name = some e) : selectDotEdge ctx target name (some receiver) = .error e := by
  obtain ⟨p, hp⟩ := lookup_of_memberDuplicate h
  simp only [selectDotEdge, hp, h]

/-- The historical decision reported no error but a local-only one: it never refused a duplicated member. -/
theorem historicalSelectDotEdge_error {ctx : EvalCtx} {target : Expr} {name : Ident} {t : Option Algorithm} {e : Error}
    (h : historicalSelectDotEdge ctx target name t = .error e) :
    ∃ obj member exposure, e = Error.localOnlyProperty obj member exposure := by
  cases t with
  | none => cases h
  | some targetAlg =>
    simp only [historicalSelectDotEdge] at h
    split at h
    · split at h
      · cases h
        exact ⟨_, _, _, rfl⟩
      · cases h
    · split at h
      · cases h
        exact ⟨_, _, _, rfl⟩
      · cases h

/-! ## 3. Where they agree -/

/-- **On a receiver that does not declare the requested name twice the dot decision is the historical one.** -/
theorem selectDotEdge_eq_historical (ctx : EvalCtx) (target : Expr) (name : Ident) (t : Option Algorithm)
    (h : ∀ a, t = some a → memberDuplicate? a name = none) :
    selectDotEdge ctx target name t = historicalSelectDotEdge ctx target name t := by
  cases t with
  | none => rfl
  | some targetAlg =>
    simp only [selectDotEdge, historicalSelectDotEdge]
    cases Algorithm.lookupPropDefAny? targetAlg name with
    | none => rfl
    | some p =>
      simp only [h targetAlg rfl]
      rfl

/-- A receiver answer that declares no name more than once (or no receiver). -/
def NoRepeats (found : Option Algorithm) : Prop :=
  ∀ a, found = some a → ∀ name, memberDuplicate? a name = none

/-- Every value a computation completes with satisfies `P` (from every state). -/
def Post {α : Type} (m : EvalM α) (P : α → Prop) : Prop :=
  ∀ s a t, m.runState s = (.ok a, t) → P a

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

/-- **The static alias path walk is the historical one** for a structure answer whose receivers declare no name
    twice. -/
theorem aliasStepNavigateWith_eq_historical (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (h : ∀ value stepCtx, Post (structureOf value stepCtx) NoRepeats) :
    aliasStepNavigateWith structureOf = historicalAliasStepNavigateWith structureOf := by
  funext stepCtx notStatic value last receiverName members
  induction members generalizing value last receiverName with
  | nil => rfl
  | cons member rest ih =>
    simp only [aliasStepNavigateWith, historicalAliasStepNavigateWith]
    apply bind_congr_post (h value stepCtx)
    intro found hfound
    cases found with
    | none => rfl
    | some receiver =>
      dsimp only
      cases Algorithm.lookupPropDefAny? receiver member with
      | none => rfl
      | some p =>
        simp only [hfound receiver rfl member]
        cases admitMember? stepCtx receiver p with
        | none => rfl
        | some reads =>
          simp only [ih]

/-- **The plan route is the historical one** for a receiver probe whose answers declare no name twice. -/
theorem classifyPlanRouteWith_eq_historical (resolveReceiver? : Expr → EvalCtx → EvalM (Option Algorithm))
    (algorithmRoute : Expr → EvalCtx → EvalM Bool) (shape : NeedPlan.CallShape)
    (h : ∀ e ctx, Post (resolveReceiver? e ctx) NoRepeats) :
    classifyPlanRouteWith resolveReceiver? algorithmRoute shape =
      historicalClassifyPlanRouteWith resolveReceiver? algorithmRoute shape := by
  simp only [classifyPlanRouteWith, historicalClassifyPlanRouteWith]
  cases shape.form with
  | call => rfl
  | dot receiver name fallback =>
    dsimp only
    apply bind_congr_post (h receiver shape.caller)
    intro t ht
    simp only [selectDotEdge_eq_historical shape.caller receiver name t (fun a ha => ht a ha name)]
    rfl

/-- **The callable projection is the historical one** for an evaluator answer whose receiver structures declare no
    name twice. -/
theorem projectNeedStructuralMember_eq_historical (rec : EvalRec) (source : Expr) (ctx : EvalCtx)
    (h : ∀ selected, Post (rec.resolveAliasStructure selected ctx) NoRepeats) :
    EvalBody.projectNeedStructuralMember rec source ctx = historicalProjectNeedStructuralMember rec source ctx := by
  unfold EvalBody.projectNeedStructuralMember historicalProjectNeedStructuralMember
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
        apply bind_congr_post (h selected)
        intro found hfound
        cases found with
        | none => rfl
        | some algorithm =>
          dsimp only
          cases Algorithm.lookupPropDefAny? algorithm name with
          | none => rfl
          | some property =>
            simp only [hfound algorithm rfl name]
            rfl
  | _ => rfl

/-- **The receiver navigation is the historical one** for an evaluator answer whose receivers declare no name
    twice. -/
theorem resolveDotReceiver_eq_historical (rec : EvalRec) (e : Expr) (ctx : EvalCtx)
    (h : ∀ o, Post (rec.resolveDotReceiver? o ctx) NoRepeats) :
    EvalBody.resolveDotReceiver? rec e ctx = historicalResolveDotReceiver? rec e ctx := by
  unfold EvalBody.resolveDotReceiver? historicalResolveDotReceiver?
  cases e with
  | dotMember o n fb args =>
    cases args with
    | some _ => rfl
    | none =>
      dsimp only
      apply bind_congr_post (h o)
      intro found hfound
      cases found with
      | none => rfl
      | some a =>
        dsimp only
        cases Algorithm.lookupPropDefAny? a n with
        | none => rfl
        | some p =>
          simp only [hfound a rfl n]
          rfl
  | _ => rfl

/-- **The dot evaluation is the historical one** for an evaluator answer whose receiver declares no name twice. -/
theorem evalDotCallCounted_eq_historical (rec : EvalRec) (target : Expr) (name : Ident) (fallback : Expr)
    (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (h : Post (rec.resolveDotReceiver? target ctx) NoRepeats) :
    EvalBody.evalDotCallCounted rec target name fallback argsOpt ctx env =
      historicalEvalDotCallCounted rec target name fallback argsOpt ctx env := by
  unfold EvalBody.evalDotCallCounted historicalEvalDotCallCounted
  apply bind_congr_post h
  intro t ht
  simp only [selectDotEdge_eq_historical ctx target name t (fun a ha => ht a ha name)]
  rfl

/-- Every request but the three dot requests is answered by the same body. -/
theorem historicalEvalStep_other (rec : EvalRec) (c : EvalCall)
    (h1 : ∀ source ctx, c ≠ .projectNeedStructuralMember source ctx)
    (h2 : ∀ e ctx, c ≠ .resolveDotReceiver? e ctx)
    (h3 : ∀ target name fallback argsOpt ctx env, c ≠ .evalDotCallCounted target name fallback argsOpt ctx env) :
    historicalEvalStep rec c = evalStep rec c := by
  cases c
  case projectNeedStructuralMember source ctx => exact absurd rfl (h1 source ctx)
  case resolveDotReceiver? e ctx => exact absurd rfl (h2 e ctx)
  case evalDotCallCounted target name fallback argsOpt ctx env => exact absurd rfl (h3 target name fallback argsOpt ctx env)
  all_goals rfl

/-! ## 4. Where they differ -/

namespace Witness

/-- `D = 1`, `Mid`'s first declaration of `D`. -/
def first : PropDef := { name := "D", alg := alg [] [] [] [.num 1], isPublic := false }

/-- `D = 2`, its second. -/
def second : PropDef := { name := "D", alg := alg [] [] [] [.num 2], isPublic := false }

/-- `Mid = { D = 1 / D = 2 / 0 }`: a host-built receiver that declares `D` twice. -/
def mid : Algorithm := alg [] [] [first, second] [.num 0]

/-- The dot decision refuses `Mid.D`, from every site. -/
theorem current_refuses (ctx : EvalCtx) (target : Expr) :
    selectDotEdge ctx target "D" (some mid) = .error (Error.duplicateProperty "D") :=
  selectDotEdge_refuses rfl

/-- The frozen decision selected the first declaration, whose access is exported. -/
theorem historical_selects (ctx : EvalCtx) (target : Expr) :
    historicalSelectDotEdge ctx target "D" (some mid) = .ok (.member mid first []) := rfl

theorem decisions_differ : selectDotEdge ≠ historicalSelectDotEdge := by
  intro h
  have hd := congrFun (congrFun (congrFun (congrFun h EvalCtx.empty) (.resolve "Mid")) "D") (some mid)
  rw [current_refuses, historical_selects] at hd
  cases hd

/-- The receiver's own structure, from every site. -/
def ownStructure (value : Algorithm) (_ : EvalCtx) : EvalM (Option Algorithm) := pure (some value)

/-- The walk `Mid.D` refuses `D`. -/
theorem walk_refuses (s : EvalState) :
    ((aliasStepNavigateWith ownStructure EvalCtx.empty (Error.unknownName "Mid") mid none "Mid" ["D"]).runState s).1 =
      .error (Error.duplicateProperty "D") := rfl

/-- The frozen walk selected the first declaration, wired under `Mid`. -/
theorem historical_walk_selects (s : EvalState) :
    ((historicalAliasStepNavigateWith ownStructure EvalCtx.empty (Error.unknownName "Mid") mid none "Mid" ["D"]).runState s).1 =
      .ok (some { owner := mid, binding := first, alg := childOfInContext mid first.alg EvalCtx.empty }) := rfl

theorem walks_differ : aliasStepNavigateWith ownStructure ≠ historicalAliasStepNavigateWith ownStructure := by
  intro h
  have hw := walk_refuses {}
  rw [h, historical_walk_selects] at hw
  cases hw

end Witness

end KatLang.DotMemberDuplicateRefusal
