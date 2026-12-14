import KatLang

/-!
# THE member admission: one owner resolution, its verdict and its evidence

Every evaluator site that accesses a SELECTED member decides the member-accessibility law with ONE
pure decision, `admitMember? ctx container p : Option (List Nat)`: `none` refuses the access and
`some reads` admits it with its EVIDENCE — the activation serials of the required owners the
admission found, one per requirement in requirement order, duplicates kept (`some []` for an
exported member, or, from a site with a scope, a local-only one that requires nothing). The verdict
alone is its success (`memberAccessible?`). A selected dot member carries the evidence of its
admission (`selectDotEdge_member_evidence`); no evaluator site reads it since the input records of
retained cells were removed on 2026-12-13.

§ 1 proves the shape of the evidence (`admitMember?_evidence_length`: one serial per requirement)
and what every admitted step checked (`admitMember?_step_positions`, `admitMember?_step_names`).
§ 2 states every corner as the refusal it is: host metadata that is malformed (a requirement without
a depth, a depth above the chain), a requirement naming a parameter its owner does not bind, a context
without a site scope, an owner that was never activated, and a synthetic context whose lexical chain
does not hold the owner; and the exported and requirement-free admissions as the empty evidence.
Concrete executions are `MemberAdmissionGuards.lean`.

Until 2026-12-13 this module also froze the former gate and the former evidence, two separate owner
resolutions (HEAD `a21e4336`), and proved the admission equal to them on every input. The former
gate read the watermark of detached evaluation, which that change removed; the comparison and the
consumers' frozen equations (`MemberAdmissionSites.lean`) were retired with it (ledger § Retired
frozen claims).
-/

namespace KatLang.MemberAdmission

/-! ## 1. Traversals, and the evidence's shape -/

/-- A traversal fails when one of its steps does. -/
theorem mapM_none_of_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (a : α), a ∈ l → f a = none → l.mapM f = none
  | [], _, ha, _ => absurd ha List.not_mem_nil
  | b :: l, a, ha, hf => by
    rw [List.mapM_cons]
    rcases List.mem_cons.mp ha with rfl | hl
    · simp [hf]
    · cases hb : f b with
      | none => simp
      | some _ => simp [mapM_none_of_mem f l a hl hf]

/-- Every step of a successful traversal succeeds. -/
theorem mapM_isSome_of_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (out : List β), l.mapM f = some out → ∀ a ∈ l, (f a).isSome = true := by
  intro l out h a ha
  cases hf : f a with
  | none => rw [mapM_none_of_mem f l a ha hf] at h; cases h
  | some _ => rfl

/-- A successful traversal has one result per element. -/
theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (out : List β), l.mapM f = some out → out.length = l.length
  | [], out, h => by cases h; rfl
  | a :: l, out, h => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some rest =>
        simp [hf, hl] at h
        subst h
        simp [mapM_length f l rest hl]

/-- An admitted access has one serial per requirement: per positioned requirement, per required name
    without positions, none for an exported member. -/
theorem admitMember?_evidence_length {ctx : EvalCtx} {container : Algorithm} {p : PropDef}
    {reads : List Nat} (h : admitMember? ctx container p = some reads) :
    reads.length = (match p.exposure, p.requiredOwnerDepths with
      | .localCapturedAncestorParams _, some requirements => requirements.length
      | .localCapturedAncestorParams required, none => required.length
      | _, _ => 0) := by
  unfold admitMember? at h
  cases hexp : p.exposure with
  | exported => rw [hexp] at h; cases h; rfl
  | localConditional => rw [hexp] at h; cases h
  | localCapturedAncestorParams required =>
    rw [hexp] at h
    dsimp only at h
    cases hsite : siteScope? ctx with
    | none => rw [hsite] at h; cases h
    | some site =>
      rw [hsite] at h
      dsimp only at h
      cases hdep : p.requiredOwnerDepths with
      | some requirements =>
        rw [hdep] at h
        exact mapM_length _ requirements reads h
      | none =>
        rw [hdep] at h
        exact mapM_length _ required reads h

/-- What an admitted access checked of one positioned requirement: its owner, at the requirement's
    depth on the container's chain in context, binds the name, is activated and is on the site's
    lexical chain. -/
theorem admitMember?_step_positions {ctx : EvalCtx} {container : Algorithm} {p : PropDef}
    {required : List Ident} {requirements : List (Ident × Option Nat)} {reads : List Nat}
    (hexp : p.exposure = .localCapturedAncestorParams required)
    (hdep : p.requiredOwnerDepths = some requirements) (h : admitMember? ctx container p = some reads)
    {name : Ident} {depth : Option Nat} (hmem : (name, depth) ∈ requirements) :
    ∃ owner, (depth >>= (scopeInContext container ctx).ancestor?) = some owner ∧
      owner.params.contains name = true ∧ owner.activation.isSome = true ∧
      lexicalChainContains ctx owner = true := by
  unfold admitMember? at h
  rw [hexp] at h
  dsimp only at h
  cases hsite : siteScope? ctx with
  | none => rw [hsite] at h; cases h
  | some site =>
    rw [hsite, hdep] at h
    dsimp only at h
    have hstep := mapM_isSome_of_mem _ requirements reads h (name, depth) hmem
    try dsimp only at hstep
    cases hown : (depth >>= (scopeInContext container ctx).ancestor?) with
    | none => rw [hown] at hstep; cases hstep
    | some owner =>
      rw [hown] at hstep
      try dsimp only at hstep
      cases hc : (owner.params.contains name && owner.activation.isSome && lexicalChainContains ctx owner) with
      | false => rw [hc] at hstep; cases hstep
      | true =>
        simp only [Bool.and_eq_true] at hc
        exact ⟨owner, rfl, hc.1.1, hc.1.2, hc.2⟩

/-- What an admitted access checked of one required name without positions: its nearest owner on the
    container's chain in context is activated and on the site's lexical chain. -/
theorem admitMember?_step_names {ctx : EvalCtx} {container : Algorithm} {p : PropDef}
    {required : List Ident} {reads : List Nat}
    (hexp : p.exposure = .localCapturedAncestorParams required)
    (hdep : p.requiredOwnerDepths = none) (h : admitMember? ctx container p = some reads)
    {name : Ident} (hmem : name ∈ required) :
    ∃ owner, requiredParameterOwner? (scopeInContext container ctx) name = some owner ∧
      owner.activation.isSome = true ∧ lexicalChainContains ctx owner = true := by
  unfold admitMember? at h
  rw [hexp] at h
  dsimp only at h
  cases hsite : siteScope? ctx with
  | none => rw [hsite] at h; cases h
  | some site =>
    rw [hsite, hdep] at h
    dsimp only at h
    have hstep := mapM_isSome_of_mem _ required reads h name hmem
    try dsimp only at hstep
    cases hown : requiredParameterOwner? (scopeInContext container ctx) name with
    | none => rw [hown] at hstep; cases hstep
    | some owner =>
      rw [hown] at hstep
      try dsimp only at hstep
      cases hc : (owner.activation.isSome && lexicalChainContains ctx owner) with
      | false => rw [hc] at hstep; cases hstep
      | true =>
        simp only [Bool.and_eq_true] at hc
        exact ⟨owner, rfl, hc.1, hc.2⟩

/-- A selected dot member carries exactly the evidence of its admission. -/
theorem selectDotEdge_member_evidence {ctx : EvalCtx} {target : Expr} {name : Ident} {t : Option Algorithm}
    {a : Algorithm} {p : PropDef} {reads : List Nat}
    (h : selectDotEdge ctx target name t = .ok (.member a p reads)) :
    admitMember? ctx a p = some reads := by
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
      · rename_i hadm
        cases h
        exact hadm

/-! ## 2. The corners -/

/-- An exported member is admitted with no evidence. -/
theorem admit_exported (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    (h : p.exposure = .exported) : admitMember? ctx container p = some [] := by
  simp [admitMember?, h]

/-- A branch-only (`localConditional`) member declared by a host is refused. -/
theorem admit_localConditional (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    (h : p.exposure = .localConditional) : admitMember? ctx container p = none := by
  simp [admitMember?, h]

/-- A local-only member is refused from a context without a site scope. -/
theorem admit_no_site (ctx : EvalCtx) (container : Algorithm) (p : PropDef) {required : List Ident}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = none) :
    admitMember? ctx container p = none := by
  simp [admitMember?, h, hsite]

/-- A local-only member whose positions list nothing is admitted with no evidence. -/
theorem admit_no_positions (ctx : EvalCtx) (container : Algorithm) (p : PropDef) {required : List Ident}
    {site : ScopeCtx} (h : p.exposure = .localCapturedAncestorParams required)
    (hsite : siteScope? ctx = some site) (hdep : p.requiredOwnerDepths = some []) :
    admitMember? ctx container p = some [] := by
  simp [admitMember?, h, hsite, hdep]

/-- A positioned requirement whose owner the declaring chain does not have — no depth (malformed
    host metadata) or a depth above the chain — refuses the access. -/
theorem admit_unresolved_depth (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site : ScopeCtx} {requirements : List (Ident × Option Nat)}
    {name : Ident} {depth : Option Nat}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = some requirements) (hmem : (name, depth) ∈ requirements)
    (hnone : (depth >>= (scopeInContext container ctx).ancestor?) = none) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ requirements (name, depth) hmem (by simp only [hnone])

/-- A positioned requirement whose owner does not bind the required name refuses the access. -/
theorem admit_unbound_name (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site owner : ScopeCtx} {requirements : List (Ident × Option Nat)}
    {name : Ident} {depth : Option Nat}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = some requirements) (hmem : (name, depth) ∈ requirements)
    (hown : (depth >>= (scopeInContext container ctx).ancestor?) = some owner)
    (hname : owner.params.contains name = false) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ requirements (name, depth) hmem (by simp only [hown, hname]; rfl)

/-- A positioned requirement whose owner was never activated refuses the access. -/
theorem admit_unactivated_at_depth (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site owner : ScopeCtx} {requirements : List (Ident × Option Nat)}
    {name : Ident} {depth : Option Nat}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = some requirements) (hmem : (name, depth) ∈ requirements)
    (hown : (depth >>= (scopeInContext container ctx).ancestor?) = some owner)
    (hunactivated : owner.activation = none) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ requirements (name, depth) hmem (by simp only [hown, hunactivated]; simp)

/-- A positioned requirement whose owner is not on the site's lexical chain — a synthetic context
    inconsistent with the container — refuses the access. -/
theorem admit_off_chain_at_depth (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site owner : ScopeCtx} {requirements : List (Ident × Option Nat)}
    {name : Ident} {depth : Option Nat}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = some requirements) (hmem : (name, depth) ∈ requirements)
    (hown : (depth >>= (scopeInContext container ctx).ancestor?) = some owner)
    (hchain : lexicalChainContains ctx owner = false) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ requirements (name, depth) hmem (by simp only [hown, hchain]; simp)

/-- A required name (no positions) that no level of the declaring chain binds refuses the access. -/
theorem admit_no_owner (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site : ScopeCtx} {name : Ident}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = none) (hmem : name ∈ required)
    (hnone : requiredParameterOwner? (scopeInContext container ctx) name = none) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ required name hmem (by simp only [hnone])

/-- A required name (no positions) whose nearest owner was never activated refuses the access. -/
theorem admit_unactivated_names (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site owner : ScopeCtx} {name : Ident}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = none) (hmem : name ∈ required)
    (hown : requiredParameterOwner? (scopeInContext container ctx) name = some owner)
    (hunactivated : owner.activation = none) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ required name hmem (by simp only [hown, hunactivated]; simp)

/-- A required name (no positions) whose nearest owner is not on the site's lexical chain refuses
    the access. -/
theorem admit_off_chain_names (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site owner : ScopeCtx} {name : Ident}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = none) (hmem : name ∈ required)
    (hown : requiredParameterOwner? (scopeInContext container ctx) name = some owner)
    (hchain : lexicalChainContains ctx owner = false) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ required name hmem (by simp only [hown, hchain]; simp)

end KatLang.MemberAdmission
