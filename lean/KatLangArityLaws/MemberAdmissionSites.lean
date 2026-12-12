import KatLangArityLaws.MemberAdmission
import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.EvaluatorCore KatLang.MemberAdmission

/-!
# THE member admission at the sites that report it (ledger E-30)

`MemberAdmission.lean` proves THE member admission `admitMember?` equal to the former gate guarding the former
evidence. This module states which selections of the live evaluator carry that evidence:

* THE DOT DECISION. A member `selectDotEdge` selects is admitted in the decision's context and carries exactly the
  admission's evidence (`selectDotEdge_member_evidence`).
* THE `open` LOOKUP. A member an `open` provides is reported with its admission's evidence and refusal
  (`ResolvedProperty.openAccess`), by one level's lookup (`lookupOpenProperties_evidence`), by the parent chain's
  (`lookupOpenPropertiesInParentChain_evidence`), by the chain's (`lookupOpenPropertiesInChain_evidence`) and by the
  whole lexical lookup (`lookupLexicalPropertyRaw_evidence`), always in the lookup's own context, which is the context
  its consumer records the evidence in.

A frozen layer beside them compares the `open` lookup with its text before the one admission (HEAD `a21e4336`,
2026-12-03): `lookupOpenProperties_eq_legacy`, `noteOpenAccess_eq_legacy` and `lookupLexicalPropertyNoted_eq_legacy`.
Each copy `legacy*` is the former definition verbatim except for the frozen gate and evidence
(`legacyMemberAccessible?`, `legacyMemberAccessActivations`, `legacyNoteMemberAccess`) and the provided member's
admission (`openAccess`, which replaced the bare refusal `openRefusal`). The layer constrains no live definition and
may stay until a change breaks it (ledger § Frozen proof layers).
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

/-! ## 1. The dot decision: the selection carries the admission's evidence -/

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
      · rename_i hadm
        cases h
        exact ⟨hadm, admitMember?_evidence hadm⟩

/-! ## 2. The `open`-provided name: the evidence the selection reports -/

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
        -- A parent-chain hit carries no `open` admission.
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

end KatLang.MemberAdmissionSites
