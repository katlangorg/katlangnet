import KatLangArityLaws.RuntimeAliasGuards
import KatLangArityLaws.NavigationRereadGuards
import CoreTests.HostScopeIdentity
import KatLangArityLaws.HostScopeIdentity

/-!
# The alias chase key: the whole activation chain (Lean) and the nearest activation (C#)

Standalone experiment file for revision `5f21ea3a`. The README's reproduction commands build the
imports in that revision's Lean project and run this file against them.

Lean keys a chase step by `aliasChaseKey`, whose activation component is the activation of EVERY
level of the declaring chain (`ScopeCtx.activationChain`). C# keys it by `AliasChaseVisit`: the
declaration, the structural identity of the declaring chain and the NEAREST activation of that
chain (`AliasMemoOwner` = `DeclaringActivation`). `chaseKeyWith` below is `aliasChaseKey` with the
activation component as a parameter (`chaseKeyWith_chain` is `rfl`). `nearestKey` puts C#'s choice
of that component into Lean's key. The rest of the key stays Lean's own, because the question here
is the activation component. How C# compares the rest by reference is a separate difference (README).
The host and component prefixes are written by `hostKeyPrefix`. `KatLang.lean` declared it at the
experiment's revision; later revisions define it in `KatLangArityLaws.HostScopeIdentity`, imported above.

Sections:
1. The two keys and the chase decision they drive.
2. The existing prepared-input fixtures: both keys decide alike on them.
3. The control. Change an outer activation under a fixed nearest activation: the keys then decide
   differently, but only on chains in which one activation id sits over two different outer chains.
4. Kernel-checked: on chains whose activations keep the chain they were minted over, the two
   activation components carry the same information wherever the shape component is equal.
-/

namespace AliasChaseKeyExperiment
open KatLang

/-! ## 1. The two keys -/

/-- C#'s `AliasMemoOwner` (`Evaluator.DeclaringActivation`): the activation of the nearest activated
    level of a declaring chain, the level itself first. -/
def nearestActivation : Option ScopeCtx → Option Nat
  | none => none
  | some (.mk _ _ _ _ _ _ (some k) _) => some k
  | some (.mk parent _ _ _ _ _ none _) => nearestActivation parent

/-- `aliasChaseKey` with its activation component printed by `activations`. -/
def chaseKeyWith (activations : Option ScopeCtx → String) (a : Algorithm) : String :=
  hostKeyPrefix (ScopeCtx.hostChainOf a.parent) ++
    (hostKeyPrefix (ScopeCtx.componentChainOf a.parent) ++
      (reprStr (PropertyIdentity.callableDeclaration a.declarationId) ++ "@" ++ reprStr (a.parent.map cacheScopeShape)
        ++ "@" ++ activations a.parent)) ++
    (match a.declarationId with
     | some _ => ""
     | none => "#" ++ reprStr (cacheAlgorithmShape a))

/-- The production key IS `chaseKeyWith` over the whole chain. -/
theorem chaseKeyWith_chain (a : Algorithm) :
    chaseKeyWith (fun p => reprStr (ScopeCtx.activationChain p)) a = aliasChaseKey a := rfl

/-- Lean's key (production). -/
def leanKey (a : Algorithm) : String := aliasChaseKey a

/-- C#'s activation component in Lean's key. -/
def nearestKey (a : Algorithm) : String := chaseKeyWith (fun p => reprStr (nearestActivation p)) a

/-- The chase's visited-set decision over a sequence of steps (`resolveAliasChase`): the position of
    the first step whose key an earlier step already holds (a CYCLE), or none when every step
    continues. -/
def firstCycle (key : Algorithm → String) (steps : List Algorithm) : Option Nat :=
  go steps [] 0
where
  go : List Algorithm → List String → Nat → Option Nat
    | [], _, _ => none
    | a :: rest, visited, i => if visited.contains (key a) then some i else go rest (key a :: visited) (i + 1)

/-- Both keys induce the same equality on every pair of `steps`. Every sequence over them then has the
    same visits, revisits and cycles under either key. -/
def samePartition (steps : List Algorithm) : Bool :=
  steps.all fun a => steps.all fun b => (leanKey a == leanKey b) == (nearestKey a == nearestKey b)

/-- The number of activated levels on an alias's declaring chain. -/
def activatedCount (a : Algorithm) : Nat := (ScopeCtx.activationChain a.parent).countP Option.isSome

/-- Every activated level of a chain, with the activations of the chain above it. -/
def activatedLevels : Option ScopeCtx → List (Nat × List (Option Nat))
  | none => []
  | some (.mk parent _ _ _ _ _ activation _) =>
      (match activation with
       | some k => [(k, ScopeCtx.activationChain parent)]
       | none => []) ++ activatedLevels parent

/-- No activation id sits over two different outer chains anywhere in `chains`. This is the
    executable form of one `MintedChain outer` (section 4) holding for all of them. -/
def mintConsistent (chains : List (Option ScopeCtx)) : Bool :=
  let levels := chains.flatMap activatedLevels
  levels.all fun (k, above) => levels.all fun (j, other) => k != j || above == other

/-! ## 2. The existing prepared-input fixtures -/

/-- `KatLangArityLaws/RuntimeAliasGuards.lean` §"THE KEY ITSELF": one declaration (`shared 7`) under
    one level, with both exposures, without an activation and under activations 0, 1 and 2, and
    under two declaring owners. -/
def keyedFixtures : List Algorithm :=
  let local_ : PropExposure := .localCapturedAncestorParams ["p"]
  [RuntimeAliasGuards.keyedAlias .exported none, RuntimeAliasGuards.keyedAlias .exported (some 0),
   RuntimeAliasGuards.keyedAlias .exported (some 1), RuntimeAliasGuards.keyedAlias .exported (some 2),
   RuntimeAliasGuards.keyedAlias local_ none, RuntimeAliasGuards.keyedAlias local_ (some 0),
   RuntimeAliasGuards.keyedAlias local_ (some 1), RuntimeAliasGuards.keyedAlias local_ (some 2),
   (RuntimeAliasGuards.keyedAlias .exported none).withParent (some (RuntimeAliasGuards.keyedOwner 20)),
   (RuntimeAliasGuards.keyedAlias .exported none).withParent (some (RuntimeAliasGuards.keyedOwner 21))]

/-- `CoreTests/HostScopeIdentity.lean` §4 and §9: the alias `A = R.Algorithm` (`shared 950`) under host
    levels, under a block level over two host ancestors, under two owned list views, and with a view
    identity of its own. -/
def hostFixtures : List Algorithm :=
  open KatLangTests.HostScopeIdentity in
  [aliasUnder (hostAt 1), aliasUnder (hostAt 2), aliasUnder (blockLevel (hostAt 1)), aliasUnder (blockLevel (hostAt 2)),
   aliasUnder (ownedView 1).asScopeCtx, aliasUnder (ownedView 2).asScopeCtx,
   aliasUnder ((ownedView 1).withDeclarationId (some (.sharedView 43 1))).asScopeCtx,
   (aliasUnder (hostAt 1)).withDeclarationId (some (.sharedView 950 1))]

/-- `KatLangArityLaws/NavigationRereadGuards.lean` §2: `Box = { V = 7 }`, `AB = Box`, `AB2 = AB`, wired as
    `runResultM` wires a program and selected by the evaluator's own lookup. -/
def chainFixtures : List Algorithm :=
  open KatLang.NavigationRereadGuards in
  [selected Chain.ctx "AB2", selected Chain.ctx "AB", selected Chain.ctx "Box"]

def fixtures : List Algorithm := keyedFixtures ++ hostFixtures ++ chainFixtures

-- Both keys partition the 21 fixtures alike, so no sequence over them can tell the keys apart …
#guard fixtures.length == 21
#guard samePartition fixtures
-- … because no fixture has more than one activated level: the nearest activation is the whole
-- activation content of its chain.
#guard fixtures.all (activatedCount · ≤ 1)
#guard (fixtures.map activatedCount) == [0, 1, 1, 1, 0, 1, 1, 1, 0, 0] ++ List.replicate 11 0
#guard mintConsistent (fixtures.map Algorithm.parent)
-- The pinned activation guard of RuntimeAliasGuards (line 451) holds for C#'s component too.
#guard nearestKey (RuntimeAliasGuards.keyedAlias (.localCapturedAncestorParams ["p"]) (some 0))
  != nearestKey (RuntimeAliasGuards.keyedAlias (.localCapturedAncestorParams ["p"]) (some 2))
-- A carrier passed from one call into the next and back: two steps, then a revisit, under either key.
def callsAndBack : List Algorithm :=
  [RuntimeAliasGuards.keyedAlias .exported none, RuntimeAliasGuards.keyedAlias .exported (some 0),
   RuntimeAliasGuards.keyedAlias .exported (some 1), RuntimeAliasGuards.keyedAlias .exported (some 0)]
#guard firstCycle leanKey callsAndBack == some 3 && firstCycle nearestKey callsAndBack == some 3
-- The chain `AB2 → AB → Box` has no cycle under either key, and a revisit of `AB` is one under both.
#guard firstCycle leanKey chainFixtures == none && firstCycle nearestKey chainFixtures == none
def chainAndBack : List Algorithm :=
  open KatLang.NavigationRereadGuards in chainFixtures ++ [selected Chain.ctx "AB"]
#guard firstCycle leanKey chainAndBack == some 3 && firstCycle nearestKey chainAndBack == some 3

/-! ## 3. The control: a changed outer activation -/

/-- An outer owner `F(x) = …` and an inner owner `G(y) = …` declared in it: the two levels a call of `F`
    and a call of `G` inside it activate, the alias declared in `G`'s body under the property of the
    keyed fixtures (`exposure`). -/
def outerLevel (activation : Option Nat) : ScopeCtx := .mk none ["x"] [] [] [] [] activation (some (.shared 30))

def innerLevel (exposure : PropExposure) (outer : ScopeCtx) (activation : Option Nat) : ScopeCtx :=
  .mk (some outer) ["y"] [] [RuntimeAliasGuards.keyedProp exposure] [] [] activation (some (.shared 31))

def nestedAlias (exposure : PropExposure) (outer inner : Option Nat) : Algorithm :=
  (RuntimeAliasGuards.keyedAlias exposure none).withParent (some (innerLevel exposure (outerLevel outer) inner))

/-- A static block level (`shared 32`) between the alias and the inner activated level. -/
def blockedAlias (exposure : PropExposure) (outer inner : Option Nat) : Algorithm :=
  (RuntimeAliasGuards.keyedAlias exposure none).withParent
    (some (.mk (some (innerLevel exposure (outerLevel outer) inner)) [] [] [] [] [] none (some (.shared 32))))

def exposures : List PropExposure := [.exported, .localCapturedAncestorParams ["p"]]

/-- The REACHABLE shape: two calls of `F`, each entering `G` once. The activations are fresh per call
    (0 over nothing, 1 over 0; 2 over nothing, 3 over 2). -/
def reachablePair (e : PropExposure) : List Algorithm := [nestedAlias e (some 0) (some 1), nestedAlias e (some 2) (some 3)]

/-- THE CONTROL: the same inner activation 1 over a CHANGED outer activation (0, then 2), and over an outer
    level without an activation. -/
def controlPair (e : PropExposure) : List Algorithm := [nestedAlias e (some 0) (some 1), nestedAlias e (some 2) (some 1)]
def controlUnactivated (e : PropExposure) : List Algorithm := [nestedAlias e none (some 1), nestedAlias e (some 0) (some 1)]
def controlBlocked (e : PropExposure) : List Algorithm := [blockedAlias e (some 0) (some 1), blockedAlias e (some 2) (some 1)]

-- The reachable pair: both keys separate the two calls, and a third step repeating the first call is a
-- revisit under both.
#guard exposures.all fun e => samePartition (reachablePair e)
#guard exposures.all fun e => firstCycle leanKey (reachablePair e) == none && firstCycle nearestKey (reachablePair e) == none
#guard exposures.all fun e =>
  let back := reachablePair e ++ (reachablePair e).take 1
  firstCycle leanKey back == some 2 && firstCycle nearestKey back == some 2
#guard exposures.all fun e => mintConsistent ((reachablePair e).map Algorithm.parent)
-- The controls: Lean's key separates the two steps, C#'s component merges them, and the chase decides
-- differently: Lean takes the second step, the nearest-activation key reports a cycle.
def splitByLeanMergedByNearest : List Algorithm → Bool
  | [a, b] => leanKey a != leanKey b && nearestKey a == nearestKey b
  | _ => false
#guard exposures.all fun e => [controlPair e, controlUnactivated e, controlBlocked e].all fun pair =>
  splitByLeanMergedByNearest pair && firstCycle leanKey pair == none && firstCycle nearestKey pair == some 1
-- Each control places activation 1 over two different outer chains, which no run produces (README,
-- "Input domain"; the census checks it on every visited step).
#guard exposures.all fun e => [controlPair e, controlUnactivated e, controlBlocked e].all fun pair =>
  !mintConsistent (pair.map Algorithm.parent)
-- Exposure takes no part in either activation component. The exported and the local-only property
-- give the same decisions (above). Their declaring shapes differ, so their keys never meet under
-- either key.
#guard (controlPair .exported).all fun a => (controlPair (.localCapturedAncestorParams ["p"])).all fun b =>
  leanKey a != leanKey b && nearestKey a != nearestKey b

/-! ## 4. The domain argument, kernel-checked

The production proof adapts this argument in `lean/KatLangArityLaws/ActivationChainMinting.lean`.
Ledger E-37 records the checked domain and the remaining production obligation. -/

/-- Every activated level `k` of the chain sits over the chain `outer k`. Both evaluators mint an
    activation once, over the chain it is entered in, and never re-parent an activated level (README,
    "Input domain"). That the run keeps one such `outer` for all chains is the open whole-run invariant. -/
def MintedChain (outer : Nat → List (Option Nat)) : Option ScopeCtx → Prop
  | none => True
  | some (.mk parent _ _ _ _ _ activation _) =>
      (∀ k, activation = some k → ScopeCtx.activationChain parent = outer k) ∧ MintedChain outer parent

/-- The part of a minted chain from its nearest activated level up. -/
def mintedTail (outer : Nat → List (Option Nat)) : Option Nat → List (Option Nat)
  | none => []
  | some k => some k :: outer k

/-- A minted chain is unactivated levels up to its nearest activation, then what that activation was minted over. -/
theorem activationChain_decompose (outer : Nat → List (Option Nat)) :
    ∀ c : Option ScopeCtx, MintedChain outer c →
      ∃ d, ScopeCtx.activationChain c = List.replicate d none ++ mintedTail outer (nearestActivation c)
  | none, _ => ⟨0, by simp [ScopeCtx.activationChain, nearestActivation, mintedTail]⟩
  | some (.mk parent _ _ _ _ _ none _), h => by
      simp only [MintedChain] at h
      obtain ⟨d, hd⟩ := activationChain_decompose outer parent h.2
      exact ⟨d + 1, by simp [ScopeCtx.activationChain, nearestActivation, hd, List.replicate_succ]⟩
  | some (.mk parent _ _ _ _ _ (some k) _), h => by
      simp only [MintedChain] at h
      exact ⟨0, by simp [ScopeCtx.activationChain, nearestActivation, mintedTail, h.1 k rfl]⟩

/-- The nearest activation is read off the chain: equal chains have equal nearest activations, always. -/
theorem nearestActivation_eq_findSome :
    ∀ c : Option ScopeCtx, nearestActivation c = (ScopeCtx.activationChain c).findSome? id
  | none => by simp [nearestActivation, ScopeCtx.activationChain]
  | some (.mk parent _ _ _ _ _ none _) => by
      simp [nearestActivation, ScopeCtx.activationChain, nearestActivation_eq_findSome parent]
  | some (.mk parent _ _ _ _ _ (some k) _) => by
      simp [nearestActivation, ScopeCtx.activationChain]

/-- The shape component determines the chain's length. -/
theorem cacheParentShape_eq_map (c : Option ScopeCtx) : cacheParentShape c = c.map cacheScopeShape := by
  cases c <;> simp [cacheParentShape]

theorem length_activationChain_shape :
    ∀ c : Option ScopeCtx, (ScopeCtx.activationChain (c.map cacheScopeShape)).length = (ScopeCtx.activationChain c).length
  | none => rfl
  | some (.mk parent _ _ _ _ _ _ _) => by
      simp only [Option.map_some, cacheScopeShape, ScopeCtx.activationChain, List.length_cons]
      rw [cacheParentShape_eq_map, length_activationChain_shape parent]

theorem length_eq_of_shape_eq {c₁ c₂ : Option ScopeCtx} (h : c₁.map cacheScopeShape = c₂.map cacheScopeShape) :
    (ScopeCtx.activationChain c₁).length = (ScopeCtx.activationChain c₂).length := by
  rw [← length_activationChain_shape c₁, ← length_activationChain_shape c₂, h]

/-- **THE DOMAIN ARGUMENT.** Take two declaring chains with the same shape component, which both keys
    contain, whose activated levels keep one minting `outer`. Their whole activation chains are equal
    exactly when their nearest activations are. So on such chains the two keys' activation components
    split and merge the same steps. -/
theorem activationChain_eq_iff_nearest (outer : Nat → List (Option Nat)) {c₁ c₂ : Option ScopeCtx}
    (h₁ : MintedChain outer c₁) (h₂ : MintedChain outer c₂)
    (hshape : c₁.map cacheScopeShape = c₂.map cacheScopeShape) :
    ScopeCtx.activationChain c₁ = ScopeCtx.activationChain c₂ ↔ nearestActivation c₁ = nearestActivation c₂ := by
  constructor
  · intro h
    rw [nearestActivation_eq_findSome, nearestActivation_eq_findSome, h]
  · intro hn
    have hlen := length_eq_of_shape_eq hshape
    obtain ⟨d₁, e₁⟩ := activationChain_decompose outer c₁ h₁
    obtain ⟨d₂, e₂⟩ := activationChain_decompose outer c₂ h₂
    rw [e₁, e₂, hn] at hlen ⊢
    have hd : d₁ = d₂ := by simpa [List.length_append, List.length_replicate] using hlen
    rw [hd]

/-- Without the minting hypothesis the implication from nearest to whole chain fails, on the control. -/
theorem nearest_does_not_determine_chain :
    ¬ ∀ c₁ c₂ : Option ScopeCtx, c₁.map cacheScopeShape = c₂.map cacheScopeShape →
      nearestActivation c₁ = nearestActivation c₂ → ScopeCtx.activationChain c₁ = ScopeCtx.activationChain c₂ := by
  intro h
  have := h (some (innerLevel .exported (outerLevel (some 0)) (some 1))) (some (innerLevel .exported (outerLevel (some 2)) (some 1)))
    (by simp [cacheScopeShape, cacheParentShape, innerLevel, outerLevel])
    (by simp [nearestActivation, innerLevel])
  simp [ScopeCtx.activationChain, innerLevel, outerLevel] at this

end AliasChaseKeyExperiment
