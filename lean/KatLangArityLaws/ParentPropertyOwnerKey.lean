import KatLangArityLaws.ParentPropertyLookup

open KatLang

/-!
# The rebuilt owner's parameters and the zero-argument property cache key (December 2026)

SCOPE CONSTRUCTION. `lookupInParentsStructuralProperty` rebuilds the declaring OWNER of a parent-chain
selection from the level the structural walk returns (`parentProperty?`): the level's own parent,
parameters (as `Algorithm.normalParameters`), opens, properties, output and identity slot. The owner's
`asScopeCtx` is therefore the declaring level's scope without its activation and branches, parameters
included (`ParentPropertyLookup.lookupInParentsStructuralProperty_owner_scope`).

FIELDS THE KEY CONSUMES. The zero-argument property cache key (`zeroArgPropertyCacheKey`) does not read
every field of that scope. It reads the owner only through three functions of `owner.asScopeCtx`:
`propertyKeyOwner` (the identity slot and `cacheScopeShape`, which keeps the shapes of the parent,
opens and properties and erases the parameter list together with the output, branches, activation and identity
slot), `ScopeCtx.hostChain` and `ScopeCtx.componentChain` (the identity slots of the scope and of every
ancestor). None of the three reads the scope's own parameter list. Nor do they read an ancestor's:
`cacheScopeShape` erases the parameter list at every depth, and the two chains read identity slots only.

RESULTS (kernel theorems about the definitions of `lean/KatLang.lean`).
1. Each of the three components is unchanged when a scope's parameter list is replaced by `[]`
   (`cacheScopeShape_params_nil`, `hostChain_params_nil`, `componentChain_params_nil`), so the key is
   unchanged when the owner's parameter patterns are replaced by any others
   (`zeroArgPropertyCacheKey_params_irrelevant`).
2. The owner the lookup rebuilds and the owner of the `parent-lookup-owner-parameters` scratch mutation,
   which rebuilds it with no parameters (`paramlessOwner`), give the same key for every access kind,
   binding, context, environment, owner binding context and owning invocation, at every level
   (`mutant_owner_same_key`). The same holds for every owner the lookup returns, against the paramless
   owner of the level the walk found (`lookupInParentsStructuralProperty_key_params_free`).
3. Controls. The equality is not an equality of owners: for a level with a parameter the two owners are
   different algorithms with different scopes (`mutant_owner_differs`, `mutant_owner_scope_differs`). And
   the key is not constant in the identity slot: owners that differ only in their host-scope identity get
   different `hostOwners` (`key_separates_host_identities`), and the guard at the end checks two owners
   that differ only in a syntax identity, which only the `owner` string tells apart (a guard because
   `decide` does not reduce `reprStr`: it stops in `Std.Format.prettyM`).

EVALUATOR CONSUMERS (source inspection at `d12db4a1`, following mutation campaign section 12).
Four sites project the parent selection's `ResolvedProperty.owner`: `EvalBody.lookupLexicalValueProperty`,
`EvalBody.resolveAliasChase` (the last static binding), `EvalBody.evalDotStringReceiverValue` and
`EvalBody.writtenCalleeBinding?`. A binding terminal can supply its owner to a bare read through
`EvalBody.terminalAccess`, to a structural read through `AliasTerminal.ownerOr`, or to a zero-supply
invocation through `EvalBody.aliasOriginBinding?`. Some paths discard the owner. For example, an
invocation chase uses the terminal algorithm and discards its last binding. When the rebuilt owner is
used for a read or invocation, `EvalBody.evalZeroArgPropertyAccessCounted` passes it only to
`EvalBody.zeroArgPropertyPublication`, which uses it to form the key. Publication obtains the binding
context and owning invocation from the wired algorithm's parent and the evaluation state.
`lookupOpenProperties` also passes an owner to `admitMember?`. That owner comes from the open provider.

The theorems below cover key equality. `ParentPropertyOwnerAccess.lean` carries it through the
publication law, the access, the production evaluator and a static alias's terminal owner (December
8, 2026). Equivalence of whole program evaluations remains unproved.
The direct guard `parent_lookup_owner_is_declaring_level` in `scripts/LeanMutationWitnesses.lean`
observes the parameters of the returned owner itself and distinguishes the two records.
-/

namespace KatLang.ParentPropertyOwnerKey

/-! ## 1. The three key components ignore the scope's parameter list -/

/-- `cacheScopeShape` erases a scope's parameter list. -/
theorem cacheScopeShape_params_nil (parent : Option ScopeCtx) (ps : List Ident) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (branches : List CondBranch) (act : Option Nat)
    (id : Option PropertyIdentity) :
    cacheScopeShape (.mk parent ps opens props output branches act id) =
      cacheScopeShape (.mk parent [] opens props output branches act id) := by
  rw [cacheScopeShape, cacheScopeShape]

/-- The host chain reads identity slots only. -/
theorem hostChain_params_nil (parent : Option ScopeCtx) (ps : List Ident) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (branches : List CondBranch) (act : Option Nat)
    (id : Option PropertyIdentity) :
    (ScopeCtx.mk parent ps opens props output branches act id).hostChain =
      (ScopeCtx.mk parent [] opens props output branches act id).hostChain := by
  rw [ScopeCtx.hostChain.eq_def, ScopeCtx.hostChain.eq_def]

/-- The component chain reads identity slots only. -/
theorem componentChain_params_nil (parent : Option ScopeCtx) (ps : List Ident) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (branches : List CondBranch) (act : Option Nat)
    (id : Option PropertyIdentity) :
    (ScopeCtx.mk parent ps opens props output branches act id).componentChain =
      (ScopeCtx.mk parent [] opens props output branches act id).componentChain := by
  rw [ScopeCtx.componentChain.eq_def, ScopeCtx.componentChain.eq_def]

/-- The key of a user-algorithm owner does not depend on the owner's parameter patterns. -/
theorem zeroArgPropertyCacheKey_params_irrelevant (ak : ZeroArgPropertyAccessKind) (parent : Option ScopeCtx)
    (pp pp' : List ParameterPattern) (opens : List Expr) (props : List PropDef) (output : List Expr)
    (id : Option PropertyIdentity) (b : PropDef) (ctx : EvalCtx) (env : ValEnv) (obc oi : Option Nat) :
    zeroArgPropertyCacheKey ak (.mk parent pp opens props output id) b ctx env obc oi =
      zeroArgPropertyCacheKey ak (.mk parent pp' opens props output id) b ctx env obc oi := by
  simp only [zeroArgPropertyCacheKey, propertyKeyOwner, Algorithm.asScopeCtx, Algorithm.parent, Algorithm.opens,
    Algorithm.props, Algorithm.output, Algorithm.branches, Algorithm.declarationId]
  rw [cacheScopeShape_params_nil parent (Algorithm.params (.mk parent pp opens props output id)),
    cacheScopeShape_params_nil parent (Algorithm.params (.mk parent pp' opens props output id))]
  rw [hostChain_params_nil parent (Algorithm.params (.mk parent pp opens props output id)),
    hostChain_params_nil parent (Algorithm.params (.mk parent pp' opens props output id)),
    componentChain_params_nil parent (Algorithm.params (.mk parent pp opens props output id)),
    componentChain_params_nil parent (Algorithm.params (.mk parent pp' opens props output id))]
  rfl

/-! ## 2. The mutant's owner and the rebuilt owner -/

/-- The owner the `parent-lookup-owner-parameters` scratch mutation rebuilds from a level: the rebuilt
    owner of `lookupInParentsStructuralProperty` without the level's parameters. -/
def paramlessOwner : ScopeCtx → Algorithm
  | .mk parent _ opens props output _ _ id => .mk parent [] opens props output id

/-- The mutant's owner and the production owner give the same key, for every level. -/
theorem mutant_owner_same_key (ak : ZeroArgPropertyAccessKind) (parent : Option ScopeCtx) (params : List Ident)
    (opens : List Expr) (props : List PropDef) (output : List Expr) (id : Option PropertyIdentity)
    (b : PropDef) (ctx : EvalCtx) (env : ValEnv) (obc oi : Option Nat) :
    zeroArgPropertyCacheKey ak (.mk parent (Algorithm.normalParameters params) opens props output id) b ctx env obc oi =
      zeroArgPropertyCacheKey ak (.mk parent [] opens props output id) b ctx env obc oi :=
  zeroArgPropertyCacheKey_params_irrelevant ak parent _ [] opens props output id b ctx env obc oi

/-- Every owner a parent-chain selection returns gives the key of the paramless owner of the level the
    walk found. A statement about the key only: see the module note for the evaluator's consumers. -/
theorem lookupInParentsStructuralProperty_key_params_free {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : lookupInParentsStructuralProperty sc name = some r) :
    ∃ level prop, parentProperty? sc name = some (level, prop) ∧
      ∀ ak b ctx env obc oi, zeroArgPropertyCacheKey ak r.owner b ctx env obc oi =
        zeroArgPropertyCacheKey ak (paramlessOwner level) b ctx env obc oi := by
  obtain ⟨level, prop, hfound, rfl⟩ :=
    (ParentPropertyLookup.lookupInParentsStructuralProperty_eq_some_iff sc name r).1 h
  refine ⟨level, prop, hfound, fun ak b ctx env obc oi => ?_⟩
  cases level with
  | mk parent ps opens props output branches act id =>
    exact mutant_owner_same_key ak parent ps opens props output id b ctx env obc oi

/-! ## 3. Controls -/

/-- For a level with a parameter, the rebuilt owner and the mutant's are different algorithms. -/
theorem mutant_owner_differs (parent : Option ScopeCtx) (p : Ident) (ps : List Ident) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (id : Option PropertyIdentity) :
    Algorithm.mk parent (Algorithm.normalParameters (p :: ps)) opens props output id ≠
      paramlessOwner (.mk parent (p :: ps) opens props output [] none id) := by
  intro h
  simp [paramlessOwner, Algorithm.normalParameters, ParameterPattern.normalPatterns] at h

/-- For a level with a parameter, the two owners' scopes differ in their parameter lists. -/
theorem mutant_owner_scope_differs (parent : Option ScopeCtx) (p : Ident) (ps : List Ident) (opens : List Expr)
    (props : List PropDef) (output : List Expr) (id : Option PropertyIdentity) :
    (Algorithm.mk parent (Algorithm.normalParameters (p :: ps)) opens props output id).asScopeCtx ≠
      (paramlessOwner (.mk parent (p :: ps) opens props output [] none id)).asScopeCtx := by
  intro h
  have hp := congrArg ScopeCtx.params h
  simp only [Algorithm.asScopeCtx, ScopeCtx.params, ParentPropertyLookup.params_normalParameters,
    paramlessOwner] at hp
  simp [Algorithm.params, Algorithm.parameters, Algorithm.parameterPatterns] at hp

/-- The key separates declaration identities: two owners that differ only in their host-scope identity get
    different keys, whatever their parameters. -/
theorem key_separates_host_identities (ak : ZeroArgPropertyAccessKind) (parent : Option ScopeCtx)
    (pp : List ParameterPattern) (opens : List Expr) (props : List PropDef) (output : List Expr)
    {n m : Nat} (hnm : n ≠ m) (b : PropDef) (ctx : EvalCtx) (env : ValEnv) (obc oi : Option Nat) :
    zeroArgPropertyCacheKey ak (.mk parent pp opens props output (some (.host n))) b ctx env obc oi ≠
      zeroArgPropertyCacheKey ak (.mk parent pp opens props output (some (.host m))) b ctx env obc oi := by
  intro h
  have hk := congrArg ZeroArgPropertyCacheKey.hostOwners h
  simp only [zeroArgPropertyCacheKey] at hk
  rw [ScopeCtx.hostChain.eq_def, ScopeCtx.hostChain.eq_def] at hk
  simp [Algorithm.asScopeCtx, Algorithm.declarationId, PropertyIdentity.hostToken?, hostMarks] at hk
  exact hnm hk.1

-- The key separates two syntax declaration identities through its `owner` string (`propertyKeyOwner`).
#guard zeroArgPropertyCacheKey .lexical (.mk none [] [] [] [] (some (.syntax 1)))
    (privateProp "P" (alg [] [] [] [.num 1])) EvalCtx.empty [] none none !=
  zeroArgPropertyCacheKey .lexical (.mk none [] [] [] [] (some (.syntax 2)))
    (privateProp "P" (alg [] [] [] [.num 1])) EvalCtx.empty [] none none

-- With a parameter `x`, the rebuilt owner's key equals its paramless owner's key.
#guard zeroArgPropertyCacheKey .lexical (.mk none (Algorithm.normalParameters ["x"]) [] [] [] (some (.syntax 1)))
    (privateProp "P" (alg [] [] [] [.num 1])) EvalCtx.empty [] none none ==
  zeroArgPropertyCacheKey .lexical (paramlessOwner (.mk none ["x"] [] [] [] [] none (some (.syntax 1))))
    (privateProp "P" (alg [] [] [] [.num 1])) EvalCtx.empty [] none none

/-! ## 4. Axioms -/

/-- info: 'KatLang.ParentPropertyOwnerKey.mutant_owner_same_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mutant_owner_same_key

/-- info: 'KatLang.ParentPropertyOwnerKey.lookupInParentsStructuralProperty_key_params_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lookupInParentsStructuralProperty_key_params_free

end KatLang.ParentPropertyOwnerKey
