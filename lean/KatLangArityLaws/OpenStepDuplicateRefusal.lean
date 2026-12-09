import KatLangArityLaws.DotMemberDuplicateRefusal

open KatLang

/-!
# A member its receiver declares twice is refused on an `open` target's step: the steps before the refusal, frozen (ledger E-39)

The duplicate refusal of a direct member selection (owner decision 2026-12-07, option 2;
`DotMemberDuplicateRefusal.lean`) left an `open` target's member steps with their own walk. Until the owner decision
of 2026-12-09 (option 1) they selected the FIRST declaration of the member in their receiver
(`Algorithm.lookupPropDefAny?`) even when the receiver declared it more than once, while `Mid.D` itself was refused:
a dotted step of the target (`resolveAlgForOpen`'s `.dotMember` arm, as in `open Mid.D`) and a step of a crossed
transparent reference's static path (`openNavigateWith`, as in `open A` with `A = Mid.D`). Only a host-built tree
holds such a receiver: the parser refuses a second declaration of a name in one scope and the body admission
(`ActivatedBody.admissionError?`) refuses an entered body that holds one, but resolving an `open` target reads its
receivers through their structure and never enters them. Both steps now ask `memberDuplicate?` right after the
lookup and report `duplicateProperty` for the member: the dotted step before its builtin, visibility and access
checks, the reference's step before its access check, so it never ends the walk at an `.Algorithm` runtime link.
The target's head (`openTargetHeadDuplicate?`), a reference's name head (`openStructure`'s
`parentPropertyDuplicate?`) and the selection of the name an `open` provides (`lookupOpenProperties`) are unchanged.

* § 1 THE SITES AS THEY STOOD, frozen verbatim from HEAD `f0255b1f` (`historicalOpenNavigateWith`,
  `historicalResolveAlgForOpen`). The frozen resolution calls the CURRENT structure `openStructure`, whose text is
  HEAD's: a reference crossed by a dotted step's receiver is walked by the current `openNavigateWith`. The frozen
  E-30 layer (`MemberAdmissionSites.lean`) states its two `open` equalities over these copies.
* § 2 THE REFUSAL. A walk step whose receiver declares the member twice is refused in place of its selection, in the
  state the receiver's structure answer left (`openNavigateWith_refuses`), and so is a dotted step
  (`resolveAlgForOpen_refuses`). A name the receiver does not declare is never refused
  (`DotMemberDuplicateRefusal.memberDuplicate?_of_miss`).
* § 3 WHERE THEY AGREE. Over a structure answer whose receivers declare no name twice the walk is the historical one
  (`openNavigateWith_eq_historical`). From every state, the current walk and resolution run as the historical ones or
  report a duplicate refusal (`openNavigateWith_run`, `resolveAlgForOpen_run`): the refusal is the only difference.
* § 4 WHERE THEY DIFFER (`Witness`): `Mid = { public D = { public P = 1 } / public D = { public P = 2 } / 0 }`. The
  walk and the resolution refuse `D`; the frozen ones select the first declaration (`Witness.walk_refuses`,
  `Witness.historical_walk_selects`, `Witness.walks_differ`, `Witness.resolution_refuses`,
  `Witness.historical_resolution_selects`, `Witness.resolutions_differ`).

That the copies are verbatim from revision `f0255b1f` is source evidence. Runs of the production evaluator on the
matched host-built programs are in `OpenStepDuplicateRefusalGuards.lean`; the differential rows are HP-43.
-/

namespace KatLang.OpenStepDuplicateRefusal

open KatLang.DotMemberDuplicateRefusal (lookup_of_memberDuplicate memberDuplicate?_eq_some_iff Post bind_congr_post)

/-! ## 1. The sites as they stood, frozen verbatim (HEAD `f0255b1f`)

Each copy differs from HEAD's text only in its name and the name of its recursive call. -/

/-- The former member walk of an `open` target reference's static path (HEAD `f0255b1f`): a receiver's FIRST
    declaration of the member, whatever it declares. -/
def historicalOpenNavigateWith (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission)) (ctx : EvalCtx)
    (notStatic : Error) : Algorithm → String → List Ident → EvalM (Option Algorithm × List OpenAdmission)
  | value, _, [] => pure (some value, [])
  | value, receiverName, member :: rest => do
      let (receiver, walked) <- structureOf value
      match Algorithm.lookupPropDefAny? receiver member with
      | some prop =>
          match admitMember? ctx receiver prop with
          | none => .error (Error.localOnlyProperty receiverName member prop.exposure)
          | some reads => do
            let (endpoint, later) <- historicalOpenNavigateWith structureOf ctx notStatic (childOfInContext receiver prop.alg ctx)
              (receiverName ++ "." ++ member) rest
            pure (endpoint, walked ++ openAdmissionOf reads
              (Error.localOnlyProperty receiverName member prop.exposure) ++ later)
      | none =>
          -- `X.Algorithm` on a structural miss is the intrinsic: a runtime link.
          if member == "Algorithm" then pure (none, walked)
          else if Algorithm.conditionalBranchesDefineProperty receiver member then
            .error (Error.localOnlyProperty receiverName member .localConditional)
          else .error notStatic

/-- The former resolution of an `open` target (HEAD `f0255b1f`): a dotted step's receiver's FIRST declaration of the
    member, whatever it declares. -/
def historicalResolveAlgForOpen (e : Expr) (ctx : EvalCtx) : EvalM (Algorithm × List OpenAdmission) := do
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
    let (receiver, path) <- historicalResolveAlgForOpen o ctx
    let (a, crossed) <- openStructure (openStructureFuel receiver) ctx receiver
    -- First check if property exists at all so ownership still wins over opens.
    match Algorithm.lookupPropDefAny? a n with
    | some p =>
        if p.alg.isBuiltin then
          .error (Error.illegalInOpen s!"builtin not allowed in open: {openExprName o}.{n}")
        else if !p.isPublic then
          .error (Error.notPublicProperty (openExprName o) n)
        -- Open paths select public members before checking contextual accessibility.
        else match admitMember? ctx a p with
        | none => .error (Error.localOnlyProperty (openExprName o) n p.exposure)
        | some reads =>
          -- Property exists; check if it's public
          match Algorithm.lookupPublicProp a n with
          | some publicAlg => pure (childOfInContext a publicAlg ctx,
              path ++ crossed ++ openAdmissionOf reads (Error.localOnlyProperty (openExprName o) n p.exposure))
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

/-! ## 2. The refusal -/

/-- **A walk step whose receiver declares the member twice is refused** in place of its selection, whatever its
    access, in the state the receiver's structure answer left. -/
theorem openNavigateWith_refuses {structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission)} {ctx : EvalCtx}
    {notStatic : Error} {value : Algorithm} {receiverName : String} {member : Ident} {rest : List Ident}
    {s s' : EvalState} {receiver : Algorithm} {walked : List OpenAdmission} {e : Error}
    (hs : (structureOf value).runState s = (.ok (receiver, walked), s'))
    (h : memberDuplicate? receiver member = some e) :
    (openNavigateWith structureOf ctx notStatic value receiverName (member :: rest)).runState s = (.error e, s') := by
  obtain ⟨p, hp⟩ := lookup_of_memberDuplicate h
  simp only [openNavigateWith]
  rw [EvalM.bind_runState, hs]
  simp only [hp, h]
  rfl

/-- **A dotted step whose receiver declares the member twice is refused** in place of its selection, before its
    builtin, visibility and access checks, in the state the receiver's structure left. -/
theorem resolveAlgForOpen_refuses {o : Expr} {n : Ident} {fb : Expr} {ctx : EvalCtx}
    {s s₁ s₂ : EvalState} {receiver a : Algorithm} {path crossed : List OpenAdmission} {e : Error}
    (ho : (resolveAlgForOpen o ctx).runState s = (.ok (receiver, path), s₁))
    (hs : (openStructure (openStructureFuel receiver) ctx receiver).runState s₁ = (.ok (a, crossed), s₂))
    (h : memberDuplicate? a n = some e) :
    (resolveAlgForOpen (.dotMember o n fb none) ctx).runState s = (.error e, s₂) := by
  obtain ⟨p, hp⟩ := lookup_of_memberDuplicate h
  simp only [resolveAlgForOpen]
  rw [EvalM.bind_runState, ho]
  dsimp only
  rw [EvalM.bind_runState, hs]
  simp only [hp, h]
  rfl

/-! ## 3. Where they agree -/

/-- A structure answer that declares no name more than once. -/
def Unrepeated (r : Algorithm × List OpenAdmission) : Prop :=
  ∀ name, memberDuplicate? r.1 name = none

/-- **The walk is the historical one** over a structure answer whose receivers declare no name twice. -/
theorem openNavigateWith_eq_historical (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission))
    (h : ∀ value, Post (structureOf value) Unrepeated) :
    openNavigateWith structureOf = historicalOpenNavigateWith structureOf := by
  funext ctx notStatic value receiverName members
  induction members generalizing value receiverName with
  | nil => rfl
  | cons member rest ih =>
    simp only [openNavigateWith, historicalOpenNavigateWith]
    apply bind_congr_post (h value)
    rintro ⟨receiver, walked⟩ hfound
    dsimp only
    cases Algorithm.lookupPropDefAny? receiver member with
    | none => rfl
    | some prop =>
      have hd : memberDuplicate? receiver member = none := hfound member
      simp only [hd]
      cases admitMember? ctx receiver prop with
      | none => rfl
      | some reads =>
        simp only [ih]

/-- A run that is the historical run, or the refusal of a member declared twice. -/
def RunsAsOrRefuses {α : Type} (current historical : EvalM α) (s : EvalState) : Prop :=
  current.runState s = historical.runState s ∨
    ∃ name s', current.runState s = (.error (Error.duplicateProperty name), s')

theorem runsAsOrRefuses_bind {α β : Type} {m m' : EvalM α} {f g : α → EvalM β} {s : EvalState}
    (hm : RunsAsOrRefuses m m' s) (hf : ∀ a t, RunsAsOrRefuses (f a) (g a) t) :
    RunsAsOrRefuses (m >>= f) (m' >>= g) s := by
  rcases hm with heq | ⟨name, s', hr⟩
  · rw [RunsAsOrRefuses, EvalM.bind_runState, EvalM.bind_runState, heq]
    rcases m'.runState s with ⟨_ | a, t⟩
    · exact Or.inl rfl
    · exact hf a t
  · right
    refine ⟨name, s', ?_⟩
    rw [EvalM.bind_runState, hr]

/-- **The walk runs as the historical one, or refuses a member declared twice**, from every state and for every
    structure answer: the refusal is the only difference. -/
theorem openNavigateWith_run (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission)) (ctx : EvalCtx)
    (notStatic : Error) (members : List Ident) :
    ∀ (value : Algorithm) (receiverName : String) (s : EvalState),
      RunsAsOrRefuses (openNavigateWith structureOf ctx notStatic value receiverName members)
        (historicalOpenNavigateWith structureOf ctx notStatic value receiverName members) s := by
  induction members with
  | nil => intro value receiverName s; exact Or.inl rfl
  | cons member rest ih =>
    intro value receiverName s
    simp only [openNavigateWith, historicalOpenNavigateWith]
    refine runsAsOrRefuses_bind (Or.inl rfl) ?_
    rintro ⟨receiver, walked⟩ t
    dsimp only
    cases Algorithm.lookupPropDefAny? receiver member with
    | none => exact Or.inl rfl
    | some prop =>
      dsimp only
      cases hd : memberDuplicate? receiver member with
      | some duplicate =>
        right
        refine ⟨member, t, ?_⟩
        rw [((memberDuplicate?_eq_some_iff _ _ _).1 hd).2]
        rfl
      | none =>
        dsimp only
        cases admitMember? ctx receiver prop with
        | none => exact Or.inl rfl
        | some reads =>
          dsimp only
          exact runsAsOrRefuses_bind (ih _ _ t) (fun _ _ => Or.inl rfl)

/-- **The resolution runs as the historical one, or refuses a member declared twice**, from every state, for every
    target and context: the refusal is the only difference. -/
theorem resolveAlgForOpen_run (ctx : EvalCtx) :
    ∀ (e : Expr) (s : EvalState), RunsAsOrRefuses (resolveAlgForOpen e ctx) (historicalResolveAlgForOpen e ctx) s
  | .dotMember o n fb none, s => by
    simp only [resolveAlgForOpen, historicalResolveAlgForOpen]
    refine runsAsOrRefuses_bind (resolveAlgForOpen_run ctx o s) ?_
    rintro ⟨receiver, path⟩ t
    dsimp only
    refine runsAsOrRefuses_bind (Or.inl rfl) ?_
    rintro ⟨a, crossed⟩ t'
    dsimp only
    cases Algorithm.lookupPropDefAny? a n with
    | none => exact Or.inl rfl
    | some p =>
      dsimp only
      cases hd : memberDuplicate? a n with
      | some duplicate =>
        right
        refine ⟨n, t', ?_⟩
        rw [((memberDuplicate?_eq_some_iff _ _ _).1 hd).2]
        rfl
      | none => exact Or.inl rfl
  | .dotMember _ _ _ (some _), _ => Or.inl rfl
  | .algorithmExpr _, _ => Or.inl rfl
  | .capture _, _ => Or.inl rfl
  | .resolve _, _ => Or.inl rfl
  | .param _, _ => Or.inl rfl
  | .num _, _ => Or.inl rfl
  | .stringLiteral _, _ => Or.inl rfl
  | .boolLiteral _, _ => Or.inl rfl
  | .unary _ _, _ => Or.inl rfl
  | .binary _ _ _, _ => Or.inl rfl
  | .comparison _ _, _ => Or.inl rfl
  | .index _ _, _ => Or.inl rfl
  | .sequenceConstruct _ _, _ => Or.inl rfl
  | .emptySequence _, _ => Or.inl rfl
  | .sequenceSpread _, _ => Or.inl rfl
  | .listLiteral _, _ => Or.inl rfl
  | .call _ _, _ => Or.inl rfl

/-! ## 4. Where they differ -/

namespace Witness

/-- `{ public P = v }`: a provider. -/
def provider (v : Int) : Algorithm := alg [] [] [publicProp "P" (alg [] [] [] [.num v])] []

/-- `public D = { public P = 1 }`, `Mid`'s first declaration of `D`. -/
def first : PropDef := publicProp "D" (provider 1)

/-- `public D = { public P = 2 }`, its second. -/
def second : PropDef := publicProp "D" (provider 2)

/-- `Mid = { public D = { public P = 1 } / public D = { public P = 2 } / 0 }`: a host-built receiver that declares
    `D` twice. -/
def mid : Algorithm := alg [] [] [first, second] [.num 0]

/-- The receiver's own structure. -/
def ownStructure (value : Algorithm) : EvalM (Algorithm × List OpenAdmission) := pure (value, [])

/-- The walk of the reference path `Mid.D` refuses `D`. -/
theorem walk_refuses (s : EvalState) :
    ((openNavigateWith ownStructure EvalCtx.empty (Error.unknownName "Mid") mid "Mid" ["D"]).runState s).1 =
      .error (Error.duplicateProperty "D") := rfl

/-- The frozen walk selected the first declaration, wired under `Mid`. -/
theorem historical_walk_selects (s : EvalState) :
    ((historicalOpenNavigateWith ownStructure EvalCtx.empty (Error.unknownName "Mid") mid "Mid" ["D"]).runState s).1 =
      .ok (some (childOfInContext mid first.alg EvalCtx.empty), []) := rfl

theorem walks_differ : openNavigateWith ownStructure ≠ historicalOpenNavigateWith ownStructure := by
  intro h
  have hw := walk_refuses {}
  rw [h, historical_walk_selects] at hw
  cases hw

/-- The written target whose head is the block `mid` itself, stepping to `D`. (A name head is resolved by the
    structural parent search, which the kernel does not unfold; the guards resolve `open Mid.D` through a name.) -/
def target : Expr := Expr.dotCall (.algorithmExpr mid) "D" none

/-- The resolution of the dotted step `D` refuses it. -/
theorem resolution_refuses (s : EvalState) :
    ((resolveAlgForOpen target EvalCtx.empty).runState s).1 = .error (Error.duplicateProperty "D") := rfl

/-- The frozen resolution selected the first declaration, wired under the block. -/
theorem historical_resolution_selects (s : EvalState) :
    ((historicalResolveAlgForOpen target EvalCtx.empty).runState s).1 =
      .ok (childOfInContext mid first.alg EvalCtx.empty, []) := rfl

theorem resolutions_differ : resolveAlgForOpen ≠ historicalResolveAlgForOpen := by
  intro h
  have hr := resolution_refuses {}
  rw [h, historical_resolution_selects] at hr
  cases hr

end Witness

end KatLang.OpenStepDuplicateRefusal
