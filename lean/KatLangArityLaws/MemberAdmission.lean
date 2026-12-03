import KatLang

/-!
# THE member admission: one owner resolution, its verdict and its evidence

Every evaluator site that accesses a SELECTED member decides the member-accessibility law with ONE
pure decision, `admitMember? ctx container p : Option (List Nat)`: `none` refuses the access and
`some reads` admits it with its EVIDENCE — the activation serials of the required owners the
admission found, one per requirement in requirement order, duplicates kept (`some []` for an
exported member, or, from a site with a scope, a local-only one that requires nothing). The verdict
alone is its success (`memberAccessible?`), and a site that records the admitted access
(`noteMemberAccess`, `openAdmissionOf`, `ResolvedProperty.openAccess`; ledger R-1) records the
evidence of the admission that dominates it, never a second owner resolution.

## Old/new equations

Before this refactor (HEAD `a21e4336`, 2026-12-03) the verdict `memberAccessible?` and the evidence
`memberAccessActivations` were two definitions, each resolving the required owners again. § 1
freezes both verbatim (`legacyMemberAccessible?`, `legacyMemberAccessActivations`; the precedent of
`BodyAdmission.lean`), and § 2 proves, for EVERY context, container and member — no hypothesis:

* `admitMember?_eq_legacy` — the admission IS the former gate guarding the former evidence:
  `some (legacyMemberAccessActivations …)` exactly when `legacyMemberAccessible?` holds, `none`
  otherwise;
* `memberAccessible?_eq_legacy` — the success predicate IS the former gate;
* `admitMember?_evidence` — on success the payload IS the former activation list, so the same
  serials in the same order with the same duplicates; `admitMember?_evidence_length` — one serial
  per requirement.

Every input is covered, so the corners are too: host metadata that is malformed (a requirement
without a depth, a depth above the chain), a requirement naming a parameter its owner does not bind,
a context without a site scope, an unactivated or a DETACHED owner activation, and a synthetic
context whose lexical chain does not hold the owner. § 3 states each of them as the refusal it is,
and the exported and requirement-free admissions as the empty evidence. The consumers' old/new
equations — every site that records an admitted access, as `EvalM` values — are
`MemberAdmissionSites.lean`; concrete executions are `MemberAdmissionGuards.lean`.
-/

namespace KatLang.MemberAdmission

/-! ## 1. The former definitions, frozen verbatim (HEAD `a21e4336`) -/

/-- The former member-accessibility law `memberAccessible?`, verbatim. -/
def legacyMemberAccessible? (ctx : EvalCtx) (container : Algorithm) (p : PropDef) : Bool :=
  match p.exposure with
  | .exported => true
  | .localConditional => false
  | .localCapturedAncestorParams required =>
      match siteScope? ctx with
      | none => false
      | some _ =>
          let declaringScope := scopeInContext container ctx
          match p.requiredOwnerDepths with
          | some requirements => requirements.all fun (name, depth) =>
              match depth >>= declaringScope.ancestor? with
              | some owner =>
                  owner.params.contains name && ctx.usableActivation owner.activation && lexicalChainContains ctx owner
              | none => false
          | none => required.all fun name =>
              match requiredParameterOwner? declaringScope name with
              | some owner => ctx.usableActivation owner.activation && lexicalChainContains ctx owner
              | none => false

/-- The former second owner resolution `memberAccessActivations`, verbatim: the activation serials an
    admitted access used. -/
def legacyMemberAccessActivations (ctx : EvalCtx) (container : Algorithm) (p : PropDef) : List Nat :=
  match p.exposure, siteScope? ctx with
  | .localCapturedAncestorParams required, some _ =>
      let scope := scopeInContext container ctx
      match p.requiredOwnerDepths with
      | some requirements => requirements.filterMap fun (_, depth) => do
          let owner ← depth >>= scope.ancestor?
          owner.activation
      | none => required.filterMap fun name => do
          let owner ← requiredParameterOwner? scope name
          owner.activation
  | _, _ => []

/-! ## 2. One decision: the former verdict guarding the former evidence -/

/-- A usable activation exists (the watermark only ever removes owners). -/
theorem usable_isSome (ctx : EvalCtx) (activation : Option Nat)
    (h : ctx.usableActivation activation = true) : activation.isSome = true := by
  cases activation with
  | none => simp [EvalCtx.usableActivation] at h
  | some _ => rfl

/-- An `Option` traversal whose step succeeds exactly where the gate `g` holds, and agrees with `h`
    there, IS the gate over the whole list guarding the `filterMap` of `h`. -/
theorem mapM_gate {α : Type} (f : α → Option Nat) (g : α → Bool) (h : α → Option Nat) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome = g a) → (∀ a ∈ l, g a = true → f a = h a) →
      l.mapM f = if l.all g then some (l.filterMap h) else none
  | [], _, _ => rfl
  | a :: l, hg, hh => by
    have ih := mapM_gate f g h l (fun x hx => hg x (List.mem_cons_of_mem a hx))
      (fun x hx => hh x (List.mem_cons_of_mem a hx))
    have hga := hg a List.mem_cons_self
    have hha := hh a List.mem_cons_self
    rw [List.mapM_cons, ih]
    cases hgv : g a with
    | false =>
      have hfa : f a = none := by
        cases hf : f a with
        | none => rfl
        | some _ => rw [hf, hgv] at hga; cases hga
      simp [hfa, hgv]
    | true =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hga.trans hgv)
      have hhb : h a = some b := (hha hgv).symm.trans hb
      cases hall : l.all g <;> simp [hb, hgv, hhb, hall]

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

/-- **THE ADMISSION IS THE FORMER GATE GUARDING THE FORMER EVIDENCE**, on every input. -/
theorem admitMember?_eq_legacy (ctx : EvalCtx) (container : Algorithm) (p : PropDef) :
    admitMember? ctx container p =
      if legacyMemberAccessible? ctx container p then some (legacyMemberAccessActivations ctx container p)
      else none := by
  unfold admitMember? legacyMemberAccessible? legacyMemberAccessActivations
  cases p.exposure with
  | exported => rfl
  | localConditional => rfl
  | localCapturedAncestorParams required =>
    cases siteScope? ctx with
    | none => rfl
    | some site =>
      dsimp only
      cases p.requiredOwnerDepths with
      | some requirements =>
        dsimp only
        apply mapM_gate
        · rintro ⟨name, depth⟩ -
          dsimp only
          cases depth >>= (scopeInContext container ctx).ancestor? with
          | none => rfl
          | some owner =>
            dsimp only
            cases hc : (owner.params.contains name && ctx.usableActivation owner.activation &&
                lexicalChainContains ctx owner) with
            | false => rfl
            | true =>
              simp only [Bool.and_eq_true] at hc
              simpa using usable_isSome ctx _ hc.1.2
        · rintro ⟨name, depth⟩ - hg
          dsimp only at hg ⊢
          cases hd : depth >>= (scopeInContext container ctx).ancestor? with
          | none => rw [hd] at hg; cases hg
          | some owner =>
            rw [hd] at hg
            dsimp only at hg ⊢
            simp only [hg, ↓reduceIte]
            rfl
      | none =>
        dsimp only
        apply mapM_gate
        · rintro name -
          cases requiredParameterOwner? (scopeInContext container ctx) name with
          | none => rfl
          | some owner =>
            dsimp only
            cases hc : (ctx.usableActivation owner.activation && lexicalChainContains ctx owner) with
            | false => rfl
            | true =>
              simp only [Bool.and_eq_true] at hc
              simpa using usable_isSome ctx _ hc.1
        · rintro name - hg
          cases hd : requiredParameterOwner? (scopeInContext container ctx) name with
          | none => rw [hd] at hg; cases hg
          | some owner =>
            rw [hd] at hg
            dsimp only at hg ⊢
            simp only [hg, ↓reduceIte]
            rfl

/-- **The success predicate IS the former gate**, on every input. -/
theorem memberAccessible?_eq_legacy (ctx : EvalCtx) (container : Algorithm) (p : PropDef) :
    memberAccessible? ctx container p = legacyMemberAccessible? ctx container p := by
  unfold memberAccessible?
  rw [admitMember?_eq_legacy]
  cases legacyMemberAccessible? ctx container p <;> rfl

/-- The admission refuses exactly where the former gate did. -/
theorem admitMember?_eq_none_iff (ctx : EvalCtx) (container : Algorithm) (p : PropDef) :
    admitMember? ctx container p = none ↔ legacyMemberAccessible? ctx container p = false := by
  rw [admitMember?_eq_legacy]
  cases legacyMemberAccessible? ctx container p <;> simp

/-- The admission admits with `reads` exactly where the former gate admitted and `reads` is the
    former evidence. -/
theorem admitMember?_eq_some_iff (ctx : EvalCtx) (container : Algorithm) (p : PropDef) (reads : List Nat) :
    admitMember? ctx container p = some reads ↔
      legacyMemberAccessible? ctx container p = true ∧ legacyMemberAccessActivations ctx container p = reads := by
  rw [admitMember?_eq_legacy]
  cases legacyMemberAccessible? ctx container p <;> simp

/-- **On success the payload IS the former activation list** — the same serials, in the same order,
    with the same duplicates. -/
theorem admitMember?_evidence {ctx : EvalCtx} {container : Algorithm} {p : PropDef} {reads : List Nat}
    (h : admitMember? ctx container p = some reads) :
    reads = legacyMemberAccessActivations ctx container p :=
  ((admitMember?_eq_some_iff ctx container p reads).mp h).2.symm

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

/-! ## 3. The corners, on the new definition -/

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

/-- A positioned requirement whose owner activation is not usable — never activated, or DETACHED in
    this context — refuses the access. -/
theorem admit_unusable_at_depth (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site owner : ScopeCtx} {requirements : List (Ident × Option Nat)}
    {name : Ident} {depth : Option Nat}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = some requirements) (hmem : (name, depth) ∈ requirements)
    (hown : (depth >>= (scopeInContext container ctx).ancestor?) = some owner)
    (hunusable : ctx.usableActivation owner.activation = false) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ requirements (name, depth) hmem (by simp only [hown, hunusable]; simp)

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

/-- A required name (no positions) whose nearest owner's activation is not usable — never
    activated, or DETACHED in this context — refuses the access. -/
theorem admit_unusable_names (ctx : EvalCtx) (container : Algorithm) (p : PropDef)
    {required : List Ident} {site owner : ScopeCtx} {name : Ident}
    (h : p.exposure = .localCapturedAncestorParams required) (hsite : siteScope? ctx = some site)
    (hdep : p.requiredOwnerDepths = none) (hmem : name ∈ required)
    (hown : requiredParameterOwner? (scopeInContext container ctx) name = some owner)
    (hunusable : ctx.usableActivation owner.activation = false) :
    admitMember? ctx container p = none := by
  simp only [admitMember?, h, hsite, hdep]
  exact mapM_none_of_mem _ required name hmem (by simp only [hown, hunusable]; simp)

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

/-- A DETACHED owner activation is unusable. -/
theorem detached_unusable (ctx : EvalCtx) (id : Nat) (h : ctx.isDetached id = true) :
    ctx.usableActivation (some id) = false := by
  simp [EvalCtx.usableActivation, h]

/-- An owner that was never activated is unusable. -/
theorem unactivated_unusable (ctx : EvalCtx) : ctx.usableActivation none = false := rfl

end KatLang.MemberAdmission
