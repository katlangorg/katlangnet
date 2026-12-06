import KatLangArityLaws.HeapInsertionBirthBounds

/-!
# The whole lexical selection is bounded (ledger E-18.11)

`HeapInsertionProbeSettles.okPost_lookupLexicalPropertyRaw` bounds the selected member's algorithm. A request
that returns the selection also passes on its declaring owner and its binding. This module bounds all three on
every route of the canonical chain: a local member, an enclosing level's member (the owner rebuilt from that
level) and a member an `open` provides. The noted lookup then keeps a reached state reached: the selection reads
and writes no state, and its notes write the input records only.
-/

namespace KatLang.HeapInsertionCellsBorn

open KatLang.EvaluatorCore KatLang.HeapInsertionProbeSettles

section Selection

variable {top : Nat}

/-- A binding is bounded with its algorithm. -/
theorem bProp_of_alg {p : PropDef} (h : BAlg top p.alg) : bnd top p := by
  obtain ⟨_, a, _, _, _, _⟩ := p
  exact h

/-- An alias's property view keeps the alias's parent chain, opens, members and target. -/
theorem aliasPropertyView_bnd {a : Algorithm} (ha : BAlg top a) : BAlg top a.aliasPropertyView := by
  cases a with
  | alias => exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, trivial⟩
  | _ => exact ha

/-- The structural parent walk: the owner rebuilt from the declaring level, the binding and the wired member. -/
theorem bnd_parentSelection {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : BScope top sc) (hr : lookupInParentsStructuralProperty sc name = some r) : bnd top r := by
  unfold lookupInParentsStructuralProperty at hr
  cases hp : parentProperty? sc name with
  | none => rw [hp] at hr; cases hr
  | some lp =>
    obtain ⟨level, prop⟩ := lp
    rw [hp] at hr
    cases hr
    obtain ⟨hl, hprop⟩ := bnd_parentProperty h hp
    refine ⟨?_, bProp_of_alg hprop, withParent_bnd hl hprop⟩
    obtain ⟨parent, ps, op, props, out, br, act, id⟩ := level
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩

/-- A member one level's opens provide: the provider, its public binding and the member wired to the reader. -/
theorem okPost_openSelection {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : BAlg top a)
    (hc : BCtx top ctx) :
    OkPost (lookupOpenProperties a name ctx) (fun r => ∀ p, r.1 = some p → bnd top p) := by
  unfold lookupOpenProperties
  refine okPost_bind (okPost_resolveAllOpens ha (openContext_bnd ha hc)) (fun r hr => ?_)
  obtain ⟨resolvedOpens, admissions⟩ := r
  refine okPost_bind (Q := fun hits : List OpenPropertyHit => ∀ h ∈ hits, bnd top h.property)
    (okPost_forIn _ _ _ _ (fun _ h => nomatch h) ?_) (fun hits hh => ?_)
  · intro ri hri hits hhits
    dsimp only
    split
    · rename_i prop hprop
      refine okPost_pure (fun h hh => ?_)
      rcases List.mem_cons.mp hh with rfl | hh
      · have hb := bnd_lookupPropDefPublic (hr ri hri) hprop
        exact ⟨hr ri hri, bProp_of_alg hb, childOfInContext_bnd (hr ri hri) hb hc⟩
      · exact hhits h hh
    · exact okPost_pure hhits
  · dsimp only
    split
    · refine okPost_pure ?_
      intro p hp
      cases hp
    · rename_i h heq
      have hmem : h ∈ hits := List.mem_reverse.mp (by rw [heq]; exact List.mem_cons_self)
      split
      · refine okPost_pure ?_
        intro p hp
        cases hp
        exact hh h hmem
      · exact okPost_error _
    · exact okPost_error _

theorem okPost_openSelectionInParentChain {name : Ident} {ctx : EvalCtx} (hc : BCtx top ctx) :
    ∀ (sc : ScopeCtx), BScope top sc →
      OkPost (lookupOpenPropertiesInParentChain sc name ctx) (fun r => ∀ p, r.1 = some p → bnd top p)
  | .mk parent ps op props out br act id, h => by
    unfold lookupOpenPropertiesInParentChain
    refine okPost_bind (okPost_openSelection (bnd_forOpens h) hc) (fun r hr => ?_)
    obtain ⟨found, level⟩ := r
    cases found with
    | some r' => exact okPost_pure hr
    | none =>
      dsimp only
      cases parent with
      | none => exact okPost_pure (fun p hp => by cases hp)
      | some sc' =>
        dsimp only
        refine okPost_bind (okPost_openSelectionInParentChain hc sc' h.1) (fun r' hr' => ?_)
        obtain ⟨found', later⟩ := r'
        exact okPost_pure hr'

theorem okPost_openSelectionInChain {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : BAlg top a)
    (hc : BCtx top ctx) :
    OkPost (lookupOpenPropertiesInChain a name ctx) (fun r => ∀ p, r = some p → bnd top p) := by
  unfold lookupOpenPropertiesInChain
  refine okPost_bind (okPost_openSelection ha hc) (fun r hr => ?_)
  obtain ⟨found, level⟩ := r
  cases found with
  | some r' => exact okPost_pure (fun p hp => by cases hp; exact hr r' rfl)
  | none =>
    dsimp only
    cases hpa : Algorithm.parent a with
    | none => exact okPost_pure (fun p hp => by cases hp)
    | some sc =>
      dsimp only
      have hsc : BScope top sc := by have := ha.parent; rw [hpa] at this; exact this
      refine okPost_bind (okPost_openSelectionInParentChain hc sc hsc) (fun r' hr' => ?_)
      obtain ⟨found', later⟩ := r'
      cases found' with
      | some r'' => exact okPost_pure (fun p hp => by cases hp; exact hr' r'' rfl)
      | none => exact okPost_pure (fun p hp => by cases hp)

/-- **THE WHOLE LEXICAL SELECTION IS BOUNDED**: the owner, the binding and the member, on every route. -/
theorem okPost_lexicalSelection {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : BAlg top a)
    (hc : BCtx top ctx) : OkPost (lookupLexicalPropertyRaw a name ctx) (fun r => bnd top r) := by
  unfold lookupLexicalPropertyRaw
  cases hp : Algorithm.lookupPropDefAny? a name with
  | some prop =>
    have hb := bnd_lookupPropDefAny ha hp
    exact okPost_pure ⟨ha, bProp_of_alg hb, childOfInContext_bnd ha hb hc⟩
  | none =>
    dsimp only
    cases hpa : Algorithm.parent a with
    | some sc =>
      dsimp only
      have hsc : BScope top sc := by have := ha.parent; rw [hpa] at this; exact this
      cases hl : lookupInParentsStructuralProperty sc name with
      | some r =>
        dsimp only
        split
        · exact okPost_error _
        · exact okPost_pure (bnd_parentSelection hsc hl)
      | none =>
        dsimp only
        refine okPost_bind (okPost_openSelectionInChain ha hc) (fun r hr => ?_)
        cases r with
        | some r' => exact okPost_pure (hr r' rfl)
        | none => exact okPost_error _
    | none =>
      dsimp only
      refine okPost_bind (okPost_openSelectionInChain ha hc) (fun r hr => ?_)
      cases r with
      | some r' => exact okPost_pure (hr r' rfl)
      | none => exact okPost_error _

end Selection

/-- A computation that reads and writes no state keeps a reached state, and its value satisfies every
    postcondition its completed values satisfy. -/
theorem bsound_stateFree {α : Type} {P : EvalState → Prop} {m : EvalM α} (h : MemberSettled.StateFree m)
    {R : α → EvalState → Prop} (post : ∀ s, P s → OkPost m (fun x => R x s)) : BSound P m R := by
  intro s hs ps
  obtain ⟨o, ho⟩ := h
  have hp := post s ps s
  rw [ho s] at hp ⊢
  refine ⟨hs, Grows.refl _, fun x hx => hp x s ?_⟩
  have : o = .ok x := hx
  rw [this]

/-- The notes of an `open` route write the input records only. -/
theorem noteOpenAccess_bsound {P : EvalState → Prop} (hm : GMono P) (ctx : EvalCtx) (r : ResolvedProperty) :
    BSound P (noteOpenAccess ctx r) (fun _ _ => True) := by
  unfold noteOpenAccess
  split
  · refine BSound.bind (Q := fun _ _ => True) ?_ hm (fun _ => noteMemberAccess_bsound)
    generalize r.openAdmissions = admissions
    induction admissions with
    | nil => exact BSound.pure _ (fun _ _ => trivial)
    | cons x xs ih =>
      show BSound P (noteOpenAdmission ctx x >>= fun _ => xs.forM (noteOpenAdmission ctx)) _
      refine BSound.bind (Q := fun _ _ => True) ?_ hm (fun _ => ih.weaken (fun _ h => h.1))
      unfold noteOpenAdmission
      split
      · exact BSound.pure () (fun _ _ => trivial)
      · exact cellInputsStep_bsound
  · exact BSound.pure () (fun _ _ => trivial)

/-- **THE NOTED LEXICAL LOOKUP** from a bounded head and context: the state stays reached and the selection is
    bounded by the recorded activations. A lexical miss in the head reaches the enclosing levels and the opens. -/
theorem lookupNoted_bsound {P : EvalState → Prop} (hm : GMono P) {a : Algorithm} {name : Ident} {ctx : EvalCtx}
    (hp : ∀ s, P s → BAlg s.lexicalActivations.size a ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (lookupLexicalPropertyNoted a name ctx) (fun r s => bnd s.lexicalActivations.size r) := by
  unfold lookupLexicalPropertyNoted
  refine BSound.bind (Q := fun r s => bnd s.lexicalActivations.size r)
    (bsound_stateFree (MemberSettled.sf_lookupLexicalPropertyRaw a name ctx)
      (fun s ps => okPost_lexicalSelection (hp s ps).1 (hp s ps).2)) hm (fun r => ?_)
  have mr : GMono (fun s => P s ∧ bnd s.lexicalActivations.size r) :=
    hm.and (fun _ _ g h => Bnd.mono g.2 r h)
  refine BSound.bind (Q := fun _ _ => True) (noteOpenAccess_bsound mr ctx r) mr (fun _ => ?_)
  exact BSound.pure r (fun _ h => h.1.2)

end KatLang.HeapInsertionCellsBorn
