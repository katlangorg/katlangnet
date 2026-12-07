import KatLang

open KatLang

/-!
# The structural parent declaration search: one walk, two lookups (December 2026)

Before this refactor (HEAD `c474cfc4`, 2026-12-03) `lean/KatLang.lean` searched a declaring chain
for a property with two independent recursions. `lookupInParentsDirect` — the direct lookup behind
an `open` target's head (`resolveAlgForOpen`'s `.resolve` arm, and `lookupLexicalDirect`'s parent
step) — was well-founded on `sizeOf`, with its own `decreasing_by` over a named parent equation;
`lookupInParentsStructuralProperty` — the parent-chain half of the ownership-first chain
`lookupLexicalPropertyRaw` — was structural on the chain. Both asked every level the same question
(`lookupPropDefAny?`, or its algorithm projection `lookupPropAny`: the FIRST declaration of the name,
any visibility), from the given level outward, and both wired the member under the level that
declared it (`Algorithm.withParent`).

Now ONE structural walk, `parentProperty?`, returns the selected declaration TOGETHER WITH the
original level that owns it, and both lookups derive their results from that pair. The well-founded
recursion of `lookupInParentsDirect` (`termination_by sizeOf sc`, `decreasing_by` with
`ScopeCtx.sizeOf_lt_of_parent_eq`) and the structural lookup's own recursion are gone; the walk keeps
the structural lookup's termination argument. Unchanged: which level is searched first, which
declaration wins within a level, how the member is wired (a loaded module under the chain's root
level), and how the owner is rebuilt — the declaring level's own parent, parameters, opens,
properties, output and identity slot, never `Algorithm.forOpens`, which would add the level as a
parent of its own owner.

RESULTS.
1. The walk (§ 1): its unfolding through the scope accessors (`parentProperty?_equation`), a
   declaring level (`parentProperty?_of_declares`), a level that does not declare the name
   (`parentProperty?_of_absent`); the found declaration is the level's FIRST one of that name
   (`parentProperty?_declares`), and every property of the start level that passes from a level to
   its parent holds of the found level (`parentProperty?_level`) — the one induction the consumers'
   chain facts instantiate (`NavigationWiring`, `CallableIdentityProvenance`). The complete
   specification: the answer is the NEAREST declaring ancestor (`parentProperty?_eq_some_iff`), and
   there is none exactly when no ancestor declares the name (`parentProperty?_eq_none_iff`).
2. The derived lookups (§ 2): each result from the found pair (`lookupInParentsDirect_eq_some_iff`,
   `lookupInParentsStructuralProperty_eq_some_iff`, `lookupInParentsStructuralProperty_of_found`);
   the direct lookup's member IS the structural lookup's (`lookupInParentsDirect_eq_structural`);
   the rebuilt owner's scope is the declaring level's without its activation and branches
   (`lookupInParentsStructuralProperty_owner_scope`); the former recursive body of the structural
   lookup is an equation (`lookupInParentsStructuralProperty_equation`; the direct lookup's is
   `TotalLeaves.lookupInParentsDirect_equation`); and `lookupLexicalDirect` is the same walk started
   at the algorithm's own level (`lookupLexicalDirect_eq_walk`).
3. Old/new (§ 3): both former definitions, frozen verbatim (`legacy*`, the precedent of
   `BodyAdmission`), are EQUAL to the current ones on every input — any chain, depth, activation,
   branch list, identity slot (host tokens and module identities included), and any property lists,
   duplicate or absent names included (`lookupInParentsDirect_eq_legacy`,
   `lookupInParentsStructuralProperty_eq_legacy`).
4. The former searches agreed (§ 4): proved from the legacy definitions alone, without the new
   walk, the former direct lookup's member is the former structural lookup's on every input
   (`legacy_direct_is_structural`), so no input made the two searches select different declarations.

NOT MERGED, BY DESIGN. The opens pass (`lookupOpenPropertiesInParentChain`,
`lookupOpenPropertiesInChain`, with their target admissions, ledger R-1), open-target admission
(`resolveAlgForOpen`, `openStructure`), the alias chases, static exposure, the parameter owner walk
(`requiredParameterOwner?`) and the surface owner walk (`selectOwnedDeclaration`) keep their own
walks and contracts. Nor is the head level of `lookupLexicalPropertyRaw` this walk's first step: there
the head algorithm ITSELF is the owner and its member is wired in context (`childOfInContext`), which
this walk never does. Nothing here is about C#, whose `Evaluator.LookupInParentsDirect` and
`Evaluator.LookupInParentsDirectBinding` share one walk the same way (`Evaluator.TryFindParentProperty`).
Executable cases: `ParentPropertyLookupGuards.lean`.
-/

namespace KatLang.ParentPropertyLookup

/-! ## 1. The walk -/

/-- The walk through the scope accessors: a level that declares the name answers with its first
    declaration; otherwise the search continues at its parent, and a root level ends it. -/
theorem parentProperty?_equation (sc : ScopeCtx) (name : Ident) :
    parentProperty? sc name = match lookupPropDefAny? sc.props name with
      | some prop => some (sc, prop)
      | none => sc.parent.bind fun parent => parentProperty? parent name := by
  rw [parentProperty?.eq_def]
  cases lookupPropDefAny? sc.props name with
  | some prop => rfl
  | none =>
    obtain ⟨parent, _, _, _, _, _, _, _⟩ := sc
    cases parent <;> rfl

/-- A level that declares the name is the answer, with its first declaration of it. -/
theorem parentProperty?_of_declares {sc : ScopeCtx} {name : Ident} {prop : PropDef}
    (h : lookupPropDefAny? sc.props name = some prop) : parentProperty? sc name = some (sc, prop) := by
  rw [parentProperty?_equation, h]

/-- A level that does not declare the name hands the search to its parent; a root level ends it. -/
theorem parentProperty?_of_absent {sc : ScopeCtx} {name : Ident}
    (h : lookupPropDefAny? sc.props name = none) :
    parentProperty? sc name = sc.parent.bind fun parent => parentProperty? parent name := by
  rw [parentProperty?_equation, h]

/-- THE FOUND LEVEL IS A LEVEL OF THE CHAIN: whatever holds of the start level, and passes from a
    level to its parent, holds of the level the walk returns. -/
theorem parentProperty?_level {Q : ScopeCtx → Prop} (step : ∀ x p, Q x → x.parent = some p → Q p)
    {name : Ident} : ∀ {sc level : ScopeCtx} {prop : PropDef},
      Q sc → parentProperty? sc name = some (level, prop) → Q level
  | .mk parent ps op props out branches act id, level, prop, hq, h => by
      rw [parentProperty?_equation] at h
      cases hl : lookupPropDefAny? props name with
      | some found =>
        simp only [ScopeCtx.props, hl, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hq
      | none =>
        simp only [ScopeCtx.props, hl, ScopeCtx.parent] at h
        cases parent with
        | none => cases h
        | some p => exact parentProperty?_level step (step _ p hq rfl) h

/-- THE NEAREST DECLARING ANCESTOR. The walk answers `(level, prop)` exactly when `level` is the
    ancestor of `sc` at some depth `k` (depth `0` is `sc` itself), `prop` is that level's first
    declaration of the name, and no nearer level — no depth `j < k` — declares the name. -/
theorem parentProperty?_eq_some_iff (name : Ident) : ∀ (sc level : ScopeCtx) (prop : PropDef),
    parentProperty? sc name = some (level, prop) ↔
      ∃ k, sc.ancestor? k = some level ∧ lookupPropDefAny? level.props name = some prop ∧
        ∀ j < k, ∀ nearer, sc.ancestor? j = some nearer → lookupPropDefAny? nearer.props name = none
  | .mk parent ps op props out branches act id, level, prop => by
      rw [parentProperty?_equation]
      cases hl : lookupPropDefAny? props name with
      | some found =>
        simp only [ScopeCtx.props, hl, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨0, rfl, hl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        · rintro ⟨k, hk, hdecl, hnear⟩
          cases k with
          | zero =>
            simp only [ScopeCtx.ancestor?, Option.some.injEq] at hk
            subst hk
            simp only [hl, Option.some.injEq] at hdecl
            exact ⟨rfl, hdecl⟩
          | succ k =>
            have := hnear 0 (Nat.succ_pos k) _ rfl
            simp only [hl, reduceCtorEq] at this
      | none =>
        simp only [ScopeCtx.props, hl, ScopeCtx.parent]
        cases parent with
        | none =>
          simp only [Option.bind_none, reduceCtorEq, false_iff, not_exists, not_and]
          intro k hk hdecl
          cases k with
          | zero =>
            simp only [ScopeCtx.ancestor?, Option.some.injEq] at hk
            subst hk
            simp only [hl, reduceCtorEq] at hdecl
          | succ k => simp [ScopeCtx.ancestor?, ScopeCtx.parent] at hk
        | some p =>
          simp only [Option.bind_some]
          rw [parentProperty?_eq_some_iff name p level prop]
          constructor
          · rintro ⟨k, hk, hdecl, hnear⟩
            refine ⟨k + 1, by simpa [ScopeCtx.ancestor?, ScopeCtx.parent] using hk, hdecl, ?_⟩
            intro j hj nearer hn
            cases j with
            | zero =>
              simp only [ScopeCtx.ancestor?, Option.some.injEq] at hn
              subst hn
              exact hl
            | succ j =>
              exact hnear j (Nat.lt_of_succ_lt_succ hj) nearer
                (by simpa [ScopeCtx.ancestor?, ScopeCtx.parent] using hn)
          · rintro ⟨k, hk, hdecl, hnear⟩
            cases k with
            | zero =>
              simp only [ScopeCtx.ancestor?, Option.some.injEq] at hk
              subst hk
              simp only [hl, reduceCtorEq] at hdecl
            | succ k =>
              refine ⟨k, by simpa [ScopeCtx.ancestor?, ScopeCtx.parent] using hk, hdecl, ?_⟩
              intro j hj nearer hn
              exact hnear (j + 1) (Nat.succ_lt_succ hj) nearer
                (by simpa [ScopeCtx.ancestor?, ScopeCtx.parent] using hn)

/-- The answer is the first declaration of the name in the selected level. -/
theorem parentProperty?_declares {name : Ident} {sc level : ScopeCtx} {prop : PropDef}
    (h : parentProperty? sc name = some (level, prop)) : lookupPropDefAny? level.props name = some prop := by
  obtain ⟨_, _, hdecl, _⟩ := (parentProperty?_eq_some_iff name sc level prop).1 h
  exact hdecl

/-- The walk finds nothing exactly when no ancestor of `sc`, `sc` included, declares the name. -/
theorem parentProperty?_eq_none_iff (name : Ident) : ∀ (sc : ScopeCtx),
    parentProperty? sc name = none ↔
      ∀ k level, sc.ancestor? k = some level → lookupPropDefAny? level.props name = none
  | .mk parent ps op props out branches act id => by
      rw [parentProperty?_equation]
      cases hl : lookupPropDefAny? props name with
      | some found =>
        simp only [ScopeCtx.props, hl, reduceCtorEq, false_iff]
        intro hall
        have := hall 0 _ rfl
        simp only [hl, reduceCtorEq] at this
      | none =>
        simp only [ScopeCtx.props, hl, ScopeCtx.parent]
        cases parent with
        | none =>
          simp only [Option.bind_none, true_iff]
          intro k level hk
          cases k with
          | zero =>
            simp only [ScopeCtx.ancestor?, Option.some.injEq] at hk
            subst hk
            exact hl
          | succ k => simp [ScopeCtx.ancestor?, ScopeCtx.parent] at hk
        | some p =>
          simp only [Option.bind_some]
          rw [parentProperty?_eq_none_iff name p]
          constructor
          · intro hp k level hk
            cases k with
            | zero =>
              simp only [ScopeCtx.ancestor?, Option.some.injEq] at hk
              subst hk
              exact hl
            | succ k => exact hp k level (by simpa [ScopeCtx.ancestor?, ScopeCtx.parent] using hk)
          · intro hall k level hk
            exact hall (k + 1) level (by simpa [ScopeCtx.ancestor?, ScopeCtx.parent] using hk)

/-! ## 2. The lookups derived from the found level and declaration -/

/-- The direct lookup's member: the found declaration's algorithm wired under the found level. -/
theorem lookupInParentsDirect_eq_some_iff (sc : ScopeCtx) (name : Ident) (r : Algorithm) :
    lookupInParentsDirect sc name = some r ↔
      ∃ level prop, parentProperty? sc name = some (level, prop) ∧ r = prop.alg.withParent (some level) := by
  unfold lookupInParentsDirect
  cases parentProperty? sc name with
  | none => simp
  | some found =>
    obtain ⟨level, prop⟩ := found
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨level, prop, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
      rfl

/-- The structural lookup's result: the found binding, the owner rebuilt from the found level (its
    own parent, parameters, opens, properties, output and identity slot) and the found declaration's
    algorithm wired under the found level. -/
theorem lookupInParentsStructuralProperty_eq_some_iff (sc : ScopeCtx) (name : Ident) (r : ResolvedProperty) :
    lookupInParentsStructuralProperty sc name = some r ↔
      ∃ level prop, parentProperty? sc name = some (level, prop) ∧
        r = { owner := .mk level.parent (Algorithm.normalParameters level.params) level.opens level.props
                level.output level.declarationId,
              binding := prop,
              alg := prop.alg.withParent (some level) } := by
  unfold lookupInParentsStructuralProperty
  cases parentProperty? sc name with
  | none => simp
  | some found =>
    obtain ⟨⟨parent, ps, op, props, out, branches, act, id⟩, prop⟩ := found
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨_, prop, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
      rfl

/-- The structural lookup's result at a found level, written out. -/
theorem lookupInParentsStructuralProperty_of_found {sc : ScopeCtx} {name : Ident}
    {parent : Option ScopeCtx} {ps : List Ident} {op : List Expr} {props : List PropDef} {out : List Expr}
    {branches : List CondBranch} {act : Option Nat} {id : Option PropertyIdentity} {prop : PropDef}
    (h : parentProperty? sc name = some (.mk parent ps op props out branches act id, prop)) :
    lookupInParentsStructuralProperty sc name = some {
      owner := .mk parent (Algorithm.normalParameters ps) op props out id,
      binding := prop,
      alg := prop.alg.withParent (some (.mk parent ps op props out branches act id)) } := by
  unfold lookupInParentsStructuralProperty
  rw [h]
  rfl

/-- ONE SELECTION, ONE WIRING: the direct lookup's member IS the structural lookup's. -/
theorem lookupInParentsDirect_eq_structural (sc : ScopeCtx) (name : Ident) :
    lookupInParentsDirect sc name = (lookupInParentsStructuralProperty sc name).map (·.alg) := by
  unfold lookupInParentsDirect lookupInParentsStructuralProperty
  cases parentProperty? sc name with
  | none => rfl
  | some found => rfl

/-- The rebuilt owner declares the level's own parameter names. -/
theorem params_normalParameters (parent : Option ScopeCtx) (ps : List Ident) (op : List Expr)
    (props : List PropDef) (out : List Expr) (id : Option PropertyIdentity) :
    Algorithm.params (.mk parent (Algorithm.normalParameters ps) op props out id) = ps := by
  simp only [Algorithm.params, Algorithm.parameters, Algorithm.parameterPatterns,
    Algorithm.normalParameters, ParameterPattern.normalPatterns]
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [ParameterPattern.captures, ih]

/-- THE OWNER'S SCOPE. The rebuilt owner's scope is the declaring level itself with its own parent
    (never the level: no `forOpens` wrapper), parameters, opens, properties, output and identity slot;
    only the level's activation and branch list are not the owner's. This is the scope's construction.
    The property-cache key reads this scope only through its identity slot, `cacheScopeShape`,
    `hostChain` and `componentChain`, none of which reads the parameters
    (`KatLangArityLaws/ParentPropertyOwnerKey`). -/
theorem lookupInParentsStructuralProperty_owner_scope {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : lookupInParentsStructuralProperty sc name = some r) :
    ∃ level prop, parentProperty? sc name = some (level, prop) ∧
      r.owner.asScopeCtx =
        .mk level.parent level.params level.opens level.props level.output [] none level.declarationId := by
  obtain ⟨level, prop, hfound, rfl⟩ := (lookupInParentsStructuralProperty_eq_some_iff sc name r).1 h
  refine ⟨level, prop, hfound, ?_⟩
  simp only [Algorithm.asScopeCtx, Algorithm.parent, Algorithm.opens, Algorithm.props, Algorithm.output,
    Algorithm.branches, Algorithm.declarationId, params_normalParameters]

/-- The former recursive body of `lookupInParentsStructuralProperty` is an equation of the current
    definition. -/
theorem lookupInParentsStructuralProperty_equation (sc : ScopeCtx) (name : Ident) :
    lookupInParentsStructuralProperty sc name = match lookupPropDefAny? (ScopeCtx.props sc) name with
      | some prop =>
          let owner := match sc with
            | .mk parent params opens props output _ _ id =>
                Algorithm.mk parent (Algorithm.normalParameters params) opens props output id
          some {
            owner := owner,
            binding := prop,
            alg := Algorithm.withParent (some sc) prop.alg
          }
      | none =>
          match sc with
          | .mk (some sc') _ _ _ _ _ _ _ => lookupInParentsStructuralProperty sc' name
          | .mk none _ _ _ _ _ _ _       => none := by
  obtain ⟨parent, ps, op, props, out, branches, act, id⟩ := sc
  unfold lookupInParentsStructuralProperty
  rw [parentProperty?_equation]
  cases lookupPropDefAny? (ScopeCtx.props (.mk parent ps op props out branches act id)) name with
  | some prop => rfl
  | none => cases parent <;> rfl

/-- `lookupLexicalDirect` is the same walk started at the algorithm's own level: its local step is the
    walk's first level (`Algorithm.childOf` wires under `asScopeCtx`), its parent step the rest. -/
theorem lookupLexicalDirect_eq_walk (a : Algorithm) (name : Ident) :
    lookupLexicalDirect a name = lookupInParentsDirect a.asScopeCtx name := by
  unfold lookupLexicalDirect lookupInParentsDirect
  rw [parentProperty?_equation]
  simp only [Algorithm.lookupProp, lookupPropAny, Algorithm.childOf, Algorithm.asScopeCtx, ScopeCtx.props,
    ScopeCtx.parent]
  cases lookupPropDefAny? (Algorithm.props a) name with
  | some prop => rfl
  | none =>
    cases Algorithm.parent a with
    | none => rfl
    | some sc => rfl

/-! ## 3. The former definitions, frozen, and the old/new equations

The two definitions below are `lookupInParentsDirect` and `lookupInParentsStructuralProperty` at HEAD
`c474cfc4`, verbatim but for their names. -/

/-- `lookupInParentsDirect` before the refactor: well-founded on the finite parent chain. -/
def legacyLookupInParentsDirect (sc : ScopeCtx) (name : Ident) : Option Algorithm :=
  match lookupPropAny (ScopeCtx.props sc) name with
  | some child => some (Algorithm.withParent (some sc) child)
  | none =>
      match _h : ScopeCtx.parent sc with
      | some sc' => legacyLookupInParentsDirect sc' name
      | none     => none
termination_by sizeOf sc
decreasing_by exact ScopeCtx.sizeOf_lt_of_parent_eq _h

/-- `lookupInParentsStructuralProperty` before the refactor: structural on the chain. -/
def legacyLookupInParentsStructuralProperty (sc : ScopeCtx) (name : Ident)
    : Option ResolvedProperty :=
  match lookupPropDefAny? (ScopeCtx.props sc) name with
  | some prop =>
      -- The binding belongs to sc itself. `forOpens sc` is a lookup wrapper
      -- whose PARENT is sc; using it as owner adds a spurious scope level to
      -- the property key, splitting an ancestor read from a direct read.
      -- The owner rebuilt from the level carries the level's own parameters, so its
      -- `asScopeCtx` — the cache key's owner identity — equals the declaring
      -- algorithm's own.
      let owner := match sc with
        | .mk parent params opens props output _ _ id =>
            Algorithm.mk parent (Algorithm.normalParameters params) opens props output id
      some {
        owner := owner,
        binding := prop,
        alg := Algorithm.withParent (some sc) prop.alg
      }
  | none =>
      match sc with
      | .mk (some sc') _ _ _ _ _ _ _ => legacyLookupInParentsStructuralProperty sc' name
      | .mk none _ _ _ _ _ _ _       => none

/-- OLD = NEW for the direct lookup, on every chain and name. -/
theorem lookupInParentsDirect_eq_legacy : ∀ (sc : ScopeCtx) (name : Ident),
    lookupInParentsDirect sc name = legacyLookupInParentsDirect sc name
  | .mk parent ps op props out branches act id, name => by
      rw [legacyLookupInParentsDirect.eq_def]
      unfold lookupInParentsDirect
      rw [parentProperty?_equation]
      simp only [ScopeCtx.props, lookupPropAny, ScopeCtx.parent]
      cases lookupPropDefAny? props name with
      | some prop => rfl
      | none =>
        cases parent with
        | none => rfl
        | some p => exact lookupInParentsDirect_eq_legacy p name

/-- OLD = NEW for the structural lookup, on every chain and name: the same binding, the same owner,
    the same wired member, the same empty open fields. -/
theorem lookupInParentsStructuralProperty_eq_legacy : ∀ (sc : ScopeCtx) (name : Ident),
    lookupInParentsStructuralProperty sc name = legacyLookupInParentsStructuralProperty sc name
  | .mk parent ps op props out branches act id, name => by
      rw [legacyLookupInParentsStructuralProperty.eq_def, lookupInParentsStructuralProperty_equation]
      cases lookupPropDefAny? (ScopeCtx.props (.mk parent ps op props out branches act id)) name with
      | some prop => rfl
      | none =>
        cases parent with
        | none => rfl
        | some p => exact lookupInParentsStructuralProperty_eq_legacy p name

/-! ## 4. The former searches agreed

Proved over the two legacy definitions alone, without the walk: there is no input on which the
former direct lookup and the former structural lookup selected different declarations, or wired the
selected member differently. -/

/-- THE FORMER SEARCHES AGREED: the former direct lookup's member is the former structural lookup's,
    on every chain and name. -/
theorem legacy_direct_is_structural : ∀ (sc : ScopeCtx) (name : Ident),
    legacyLookupInParentsDirect sc name = (legacyLookupInParentsStructuralProperty sc name).map (·.alg)
  | .mk parent ps op props out branches act id, name => by
      rw [legacyLookupInParentsDirect.eq_def, legacyLookupInParentsStructuralProperty.eq_def]
      simp only [ScopeCtx.props, lookupPropAny, ScopeCtx.parent]
      cases lookupPropDefAny? props name with
      | some prop => rfl
      | none =>
        cases parent with
        | none => rfl
        | some p => exact legacy_direct_is_structural p name

end KatLang.ParentPropertyLookup
