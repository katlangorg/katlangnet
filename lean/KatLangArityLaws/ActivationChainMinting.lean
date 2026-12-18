import KatLangArityLaws.NavigationWiring
import KatLangArityLaws.ValidationFrame
import KatLangArityLaws.BreakpointReplay

open KatLang KatLang.EvaluatorCore

/-!
# Activation chains observed in a public run (owner decision of 4 December 2026, option 2)

For a fixed alias declaration and declaring-chain shape, one association from activation indices
to outer chains suffices to decide repeats with either the nearest activation or the full chain.
The experiment at `docs/design/experiments/alias-chase-key/ActivationKey.lean` proved this
implication and exhibited two unrestricted scopes for which the decisions differ.

* §§ 1–3 adapt that argument to the production nearest-activation accessor. A world records the
  outer chains of indices below its bound. Extending a world preserves the association at every
  earlier index. Identification clears activations throughout the prepared tree.
* § 4 proves the local creation and wiring laws. Body entry and family dispatch install the fresh
  index over the algorithm's or family's parent chain. Anchoring preserves already activated levels.
* § 5 relates these laws to the production entry, need heap and evaluator bodies. The prepared
  public wrapper supplies a minted first request. The ordinary output reader passes its entered
  context and state to its row request. Establishing an alias binding cell and reading a published
  callable preserve their association. Three chase wrappers satisfy the ordered body contract.
* § 6 proves `public_chase_association` and `public_chase_repeat` from `DialogueBodyMinted`, which
  module `ActivationChainRest` proves for production (`dialogueBodyMinted_holds`); its
  `production_chase_association` and `production_chase_repeat` take only the program and its root-row
  inputs. One map works for every observed chase entry of the same prepared run,
  across all fuels. The observations are the evaluator's ordered recursive requests and their
  states. The proof uses the larger of two fuels to put any two observations in the same history.
  `cached_prefix_repeat` proves the component test separately for a finite invocation chase
  whose continuing steps reuse published callable identities, from a described state and inputs.

The production obligation is local to `EvaluatorDialogue.body`, and it is discharged body by body
(`ActivationChainDialogues.discharged_dialogue_minted` for 14 of the 80 `EvalCall` constructors, the
`ActivationChainBodies*` modules for the other 66). At each recursive request, exhibit an extension
describing the request and its entry state. Continue from every completed answer allowed by the
recursive contract. At each return, exhibit the corresponding state and result in an extension.
`DialogueBodyMinted.endpoints` yields the weaker `BodyMinted`
used by `public_minted` for final states. To pin an association to its creation, the local proof
must carry the installer's actual extension into later observations. An activation that has no
observed occurrence places no constraint on the map selected by `observed_mintedChain`.

Ledger E-37 records the domain. C# uses `Evaluator.AliasChaseVisit` and
`DeclaringActivation`. The experiment and matched regression fixtures supply finite C# evidence.
-/

namespace KatLang

/-- An optional restriction on the alias declarations carried by a tree. The activation
    proofs use the unrestricted instance. The birth proof also works with a fixed set
    of original declarations, so E-20 can instantiate it with public preparation. -/
class AliasDomain where
  restrict : Option (Option PropertyIdentity → Bool → Prop)

instance (priority := low) AliasDomain.unrestricted : AliasDomain := ⟨none⟩

namespace AliasDomain

variable [d : AliasDomain]

def allows (id : Option PropertyIdentity) (reference : Bool) : Prop :=
  match d.restrict with
  | none => True
  | some p => p id reference

/-- With no restriction, the alias case reduces to the original target predicate. -/
def row (id : Option PropertyIdentity) (reference : Bool) (target : Prop) : Prop :=
  match d.restrict with
  | none => target
  | some p => target ∧ p id reference

theorem row_iff {id r t} : row id r t ↔ t ∧ allows id r := by
  unfold row allows
  cases d.restrict <;> simp

theorem row_mono {id r t u} (h : row id r t) (f : t → u) : row id r u :=
  row_iff.mpr ⟨f (row_iff.mp h).1, (row_iff.mp h).2⟩

end AliasDomain
end KatLang

namespace KatLang.ActivationChainMinting

/-! ## 1. Nearest activation, minted chains and the key consequence -/

/-- C#'s `AliasMemoOwner` (`Evaluator.DeclaringActivation`): the activation of the nearest activated
    level of a declaring chain, the level itself first. -/
abbrev nearestActivation := KatLang.nearestActivation?

/-- Every activated level `k` of the chain sits over the chain `outer k`. -/
def MintedChain (outer : Nat → List (Option Nat)) : Option ScopeCtx → Prop
  | none => True
  | some (.mk parent _ _ _ _ _ activation _) =>
      (∀ k, activation = some k → ScopeCtx.activationChain parent = outer k) ∧ MintedChain outer parent

/-- The part of a minted chain from its nearest activated level up. -/
def mintedTail (outer : Nat → List (Option Nat)) : Option Nat → List (Option Nat)
  | none => []
  | some k => some k :: outer k

/-- A minted chain is unactivated levels up to its nearest activation, then what that activation was
    minted over. -/
theorem activationChain_decompose (outer : Nat → List (Option Nat)) :
    ∀ c : Option ScopeCtx, MintedChain outer c →
      ∃ d, ScopeCtx.activationChain c = List.replicate d none ++ mintedTail outer (nearestActivation c)
  | none, _ => ⟨0, by simp [ScopeCtx.activationChain, nearestActivation, nearestActivation?, mintedTail]⟩
  | some (.mk parent _ _ _ _ _ none _), h => by
      simp only [MintedChain] at h
      obtain ⟨d, hd⟩ := activationChain_decompose outer parent h.2
      exact ⟨d + 1, by simp [ScopeCtx.activationChain, nearestActivation, nearestActivation?, hd, List.replicate_succ]⟩
  | some (.mk parent _ _ _ _ _ (some k) _), h => by
      simp only [MintedChain] at h
      exact ⟨0, by simp [ScopeCtx.activationChain, nearestActivation, nearestActivation?, mintedTail, h.1 k rfl]⟩

/-- The nearest activation is read off the chain: equal chains have equal nearest activations. -/
theorem nearestActivation_eq_findSome :
    ∀ c : Option ScopeCtx, nearestActivation c = (ScopeCtx.activationChain c).findSome? id
  | none => by simp [nearestActivation, nearestActivation?, ScopeCtx.activationChain]
  | some (.mk parent _ _ _ _ _ none _) => by
      simpa [nearestActivation, nearestActivation?, ScopeCtx.activationChain] using nearestActivation_eq_findSome parent
  | some (.mk parent _ _ _ _ _ (some k) _) => by
      simp [nearestActivation, nearestActivation?, ScopeCtx.activationChain]

theorem cacheParentShape_eq_map (c : Option ScopeCtx) : cacheParentShape c = c.map cacheScopeShape := by
  cases c <;> simp [cacheParentShape]

/-- The shape component determines the chain's length. -/
theorem length_activationChain_shape :
    ∀ c : Option ScopeCtx, (ScopeCtx.activationChain (c.map cacheScopeShape)).length = (ScopeCtx.activationChain c).length
  | none => rfl
  | some (.mk parent _ _ _ _ _ _ _) => by
      simp only [Option.map_some, cacheScopeShape, ScopeCtx.activationChain, List.length_cons]
      rw [cacheParentShape_eq_map, length_activationChain_shape parent]

theorem length_eq_of_shape_eq {c₁ c₂ : Option ScopeCtx} (h : c₁.map cacheScopeShape = c₂.map cacheScopeShape) :
    (ScopeCtx.activationChain c₁).length = (ScopeCtx.activationChain c₂).length := by
  rw [← length_activationChain_shape c₁, ← length_activationChain_shape c₂, h]

/-- **THE KEY CONSEQUENCE.** Take two declaring chains with the same shape component, whose activated
    levels keep one minting map `outer`. Their whole activation chains are equal exactly when their
    nearest activations are. -/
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

/-- The control's outer level `F(x) = …`, under an activation or none. -/
def controlOuter (activation : Option Nat) : ScopeCtx := .mk none ["x"] [] [] [] [] activation (some (.shared 30))

/-- The control's inner level `G(y) = …` declared in `F`, over a given outer level. -/
def controlInner (outer : ScopeCtx) (activation : Option Nat) : ScopeCtx :=
  .mk (some outer) ["y"] [] [] [] [] activation (some (.shared 31))

/-- **THE CONTROL.** Without the minting hypothesis the implication from nearest activation to whole
    chain fails: inner activation 1 over outer activations 0 and 2. No world mints both chains
    (`control_outside_every_world`, § 6). -/
theorem nearest_does_not_determine_chain :
    ¬ ∀ c₁ c₂ : Option ScopeCtx, c₁.map cacheScopeShape = c₂.map cacheScopeShape →
      nearestActivation c₁ = nearestActivation c₂ → ScopeCtx.activationChain c₁ = ScopeCtx.activationChain c₂ := by
  intro h
  have := h (some (controlInner (controlOuter (some 0)) (some 1))) (some (controlInner (controlOuter (some 2)) (some 1)))
    (by simp [cacheScopeShape, cacheParentShape, controlInner, controlOuter])
    (by simp [nearestActivation, nearestActivation?, controlInner])
  simp [ScopeCtx.activationChain, controlInner, controlOuter] at this

/-! ## 2. A level condition at every depth -/

/-- What each scope level, given its parent and its activation, must satisfy. -/
abbrev LevelCond := Option ScopeCtx → Option Nat → Prop

section Deep
variable [AliasDomain]

mutual
  /-- The level condition holds of every scope level at every depth of the expression. -/
  def deepExpr (c : LevelCond) : Expr → Prop
    | .param _ => True
    | .num _ => True
    | .stringLiteral _ => True
    | .boolLiteral _ => True
    | .unary _ a => deepExpr c a
    | .binary _ a b => deepExpr c a ∧ deepExpr c b
    | .comparison f links => deepExpr c f ∧ deepLinks c links
    | .index a bs => deepExpr c a ∧ deepExprs c bs
    | .emptySequence => True
    | .sequenceSpread a => deepExpr c a
    | .listLiteral xs => deepExprs c xs
    | .resolve _ => True
    | .algorithmExpr a => deepAlg c a
    | .capture xs => deepExprs c xs
    | .call f xs => deepExpr c f ∧ deepExprs c xs
    | .dotMember o _ fb args => deepExpr c o ∧ deepExpr c fb ∧ deepOptExprs c args
  def deepExprs (c : LevelCond) : List Expr → Prop
    | [] => True
    | x :: xs => deepExpr c x ∧ deepExprs c xs
  def deepOptExprs (c : LevelCond) : Option (List Expr) → Prop
    | none => True
    | some xs => deepExprs c xs
  def deepLinks (c : LevelCond) : List ComparisonLink → Prop
    | [] => True
    | ⟨_, e⟩ :: ls => deepExpr c e ∧ deepLinks c ls
  def deepProp (c : LevelCond) : PropDef → Prop
    | ⟨_, a, _, _, _, _⟩ => deepAlg c a
  def deepProps (c : LevelCond) : List PropDef → Prop
    | [] => True
    | p :: ps => deepProp c p ∧ deepProps c ps
  def deepBranch (c : LevelCond) : CondBranch → Prop
    | ⟨_, b⟩ => deepAlg c b
  def deepBranches (c : LevelCond) : List CondBranch → Prop
    | [] => True
    | b :: bs => deepBranch c b ∧ deepBranches c bs
  /-- The level condition holds of every scope level at every depth of the algorithm: its parent
      chain and every expression, property and branch it holds. -/
  def deepAlg (c : LevelCond) : Algorithm → Prop
    | .mk parent _ opens props output _ => deepOptScope c parent ∧ deepExprs c opens ∧ deepProps c props ∧ deepExprs c output
    | .builtin _ => True
    | .conditional parent opens branches _ => deepOptScope c parent ∧ deepExprs c opens ∧ deepBranches c branches
    | .alias parent opens props target id r => deepOptScope c parent ∧ deepExprs c opens ∧ deepProps c props ∧
        AliasDomain.row id r (deepExpr c target)
  /-- The level condition holds of the level itself, of every level above it, and of every level
      inside the expressions, properties and branches each of them retains. -/
  def deepScope (c : LevelCond) : ScopeCtx → Prop
    | .mk parent _ opens props output branches activation _ =>
        deepOptScope c parent ∧ deepExprs c opens ∧ deepProps c props ∧ deepExprs c output ∧
          deepBranches c branches ∧ c parent activation
  def deepOptScope (c : LevelCond) : Option ScopeCtx → Prop
    | none => True
    | some s => deepScope c s
end

section Weakening
variable {c d : LevelCond}

mutual
  theorem deepExpr_mono (h : ∀ p a, c p a → d p a) : ∀ e : Expr, deepExpr c e → deepExpr d e
    | .param _, _ => trivial
    | .num _, _ => trivial
    | .stringLiteral _, _ => trivial
    | .boolLiteral _, _ => trivial
    | .unary _ a, hx => deepExpr_mono h a hx
    | .binary _ a b, hx => ⟨deepExpr_mono h a hx.1, deepExpr_mono h b hx.2⟩
    | .comparison f links, hx => ⟨deepExpr_mono h f hx.1, deepLinks_mono h links hx.2⟩
    | .index a bs, hx => ⟨deepExpr_mono h a hx.1, deepExprs_mono h bs hx.2⟩
    | .emptySequence, _ => trivial
    | .sequenceSpread a, hx => deepExpr_mono h a hx
    | .listLiteral xs, hx => deepExprs_mono h xs hx
    | .resolve _, _ => trivial
    | .algorithmExpr a, hx => deepAlg_mono h a hx
    | .capture xs, hx => deepExprs_mono h xs hx
    | .call f xs, hx => ⟨deepExpr_mono h f hx.1, deepExprs_mono h xs hx.2⟩
    | .dotMember o _ fb args, hx => ⟨deepExpr_mono h o hx.1, deepExpr_mono h fb hx.2.1, deepOptExprs_mono h args hx.2.2⟩
  theorem deepExprs_mono (h : ∀ p a, c p a → d p a) : ∀ xs : List Expr, deepExprs c xs → deepExprs d xs
    | [], _ => trivial
    | x :: xs, hx => ⟨deepExpr_mono h x hx.1, deepExprs_mono h xs hx.2⟩
  theorem deepOptExprs_mono (h : ∀ p a, c p a → d p a) :
      ∀ xs : Option (List Expr), deepOptExprs c xs → deepOptExprs d xs
    | none, _ => trivial
    | some xs, hx => deepExprs_mono h xs hx
  theorem deepLinks_mono (h : ∀ p a, c p a → d p a) : ∀ ls : List ComparisonLink, deepLinks c ls → deepLinks d ls
    | [], _ => trivial
    | ⟨_, e⟩ :: ls, hx => ⟨deepExpr_mono h e hx.1, deepLinks_mono h ls hx.2⟩
  theorem deepProp_mono (h : ∀ p a, c p a → d p a) : ∀ p : PropDef, deepProp c p → deepProp d p
    | ⟨_, a, _, _, _, _⟩, hx => deepAlg_mono h a hx
  theorem deepProps_mono (h : ∀ p a, c p a → d p a) : ∀ ps : List PropDef, deepProps c ps → deepProps d ps
    | [], _ => trivial
    | p :: ps, hx => ⟨deepProp_mono h p hx.1, deepProps_mono h ps hx.2⟩
  theorem deepBranch_mono (h : ∀ p a, c p a → d p a) : ∀ b : CondBranch, deepBranch c b → deepBranch d b
    | ⟨_, b⟩, hx => deepAlg_mono h b hx
  theorem deepBranches_mono (h : ∀ p a, c p a → d p a) :
      ∀ bs : List CondBranch, deepBranches c bs → deepBranches d bs
    | [], _ => trivial
    | b :: bs, hx => ⟨deepBranch_mono h b hx.1, deepBranches_mono h bs hx.2⟩
  theorem deepAlg_mono (h : ∀ p a, c p a → d p a) : ∀ a : Algorithm, deepAlg c a → deepAlg d a
    | .mk parent _ opens props output _, hx =>
        ⟨deepOptScope_mono h parent hx.1, deepExprs_mono h opens hx.2.1, deepProps_mono h props hx.2.2.1,
         deepExprs_mono h output hx.2.2.2⟩
    | .builtin _, _ => trivial
    | .conditional parent opens branches _, hx =>
        ⟨deepOptScope_mono h parent hx.1, deepExprs_mono h opens hx.2.1, deepBranches_mono h branches hx.2.2⟩
    | .alias parent opens props target _ _, hx =>
        ⟨deepOptScope_mono h parent hx.1, deepExprs_mono h opens hx.2.1, deepProps_mono h props hx.2.2.1,
         AliasDomain.row_mono hx.2.2.2 (deepExpr_mono h target)⟩
  theorem deepScope_mono (h : ∀ p a, c p a → d p a) : ∀ s : ScopeCtx, deepScope c s → deepScope d s
    | .mk parent _ opens props output branches _ _, hx =>
        ⟨deepOptScope_mono h parent hx.1, deepExprs_mono h opens hx.2.1, deepProps_mono h props hx.2.2.1,
         deepExprs_mono h output hx.2.2.2.1, deepBranches_mono h branches hx.2.2.2.2.1, h _ _ hx.2.2.2.2.2⟩
  theorem deepOptScope_mono (h : ∀ p a, c p a → d p a) : ∀ s : Option ScopeCtx, deepOptScope c s → deepOptScope d s
    | none, _ => trivial
    | some s, hx => deepScope_mono h s hx
end

end Weakening
end Deep

/-! ## 3. Worlds: one minting map that only extends -/

/-- A MINTING WORLD: the outer activation chain `outer k` each activation `k < bound` was minted
    over. Values of `outer` at or above `bound` mean nothing. -/
structure MintWorld where
  outer : Nat → List (Option Nat)
  bound : Nat

/-- `w'` EXTENDS `w`: it covers at least the same activations and keeps every one of their outer
    chains. The installation lemmas use this order. -/
def MintWorld.Le (w w' : MintWorld) : Prop :=
  w.bound ≤ w'.bound ∧ ∀ k, k < w.bound → w'.outer k = w.outer k

theorem MintWorld.Le.refl (w : MintWorld) : w.Le w := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem MintWorld.Le.trans {w₁ w₂ w₃ : MintWorld} (h₁ : w₁.Le w₂) (h₂ : w₂.Le w₃) : w₁.Le w₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun k hk => by rw [h₂.2 k (Nat.lt_of_lt_of_le hk h₁.1), h₁.2 k hk]⟩

/-- Minting the next activation, `w.bound`, over `chain`. -/
def MintWorld.mint (w : MintWorld) (chain : List (Option Nat)) : MintWorld :=
  { outer := fun k => if k = w.bound then chain else w.outer k, bound := w.bound + 1 }

theorem MintWorld.le_mint (w : MintWorld) (chain : List (Option Nat)) : w.Le (w.mint chain) :=
  ⟨Nat.le_succ _, fun k hk => by simp [MintWorld.mint, Nat.ne_of_lt hk]⟩

@[simp] theorem MintWorld.mint_bound (w : MintWorld) (chain : List (Option Nat)) :
    (w.mint chain).bound = w.bound + 1 := rfl

@[simp] theorem MintWorld.mint_outer_self (w : MintWorld) (chain : List (Option Nat)) :
    (w.mint chain).outer w.bound = chain := by simp [MintWorld.mint]

/-- **THE LEVEL CONDITION OF A WORLD.** An activated level names an activation the world covers and
    sits over the chain the world records for it. An unactivated level is unconstrained. -/
def mintedLevel (w : MintWorld) : LevelCond := fun parent activation =>
  ∀ k, activation = some k → k < w.bound ∧ ScopeCtx.activationChain parent = w.outer k

theorem mintedLevel_none (w : MintWorld) (parent : Option ScopeCtx) : mintedLevel w parent none :=
  fun _ h => by cases h

theorem mintedLevel_mono {w w' : MintWorld} (h : w.Le w') {parent : Option ScopeCtx} {activation : Option Nat}
    (hl : mintedLevel w parent activation) : mintedLevel w' parent activation := fun k hk =>
  let ⟨hlt, heq⟩ := hl k hk
  ⟨Nat.lt_of_lt_of_le hlt h.1, by rw [h.2 k hlt, heq]⟩

/-- Minted data, by kind. -/
abbrev MExpr (w : MintWorld) : Expr → Prop := deepExpr (mintedLevel w)
abbrev MExprs (w : MintWorld) : List Expr → Prop := deepExprs (mintedLevel w)
abbrev MProps (w : MintWorld) : List PropDef → Prop := deepProps (mintedLevel w)
abbrev MBranches (w : MintWorld) : List CondBranch → Prop := deepBranches (mintedLevel w)
abbrev MAlg (w : MintWorld) : Algorithm → Prop := deepAlg (mintedLevel w)
abbrev MScope (w : MintWorld) : ScopeCtx → Prop := deepScope (mintedLevel w)
abbrev MChain (w : MintWorld) : Option ScopeCtx → Prop := deepOptScope (mintedLevel w)

/-- A minted context: every algorithm of its call stack and its head scope. -/
def MCtx (w : MintWorld) (ctx : EvalCtx) : Prop :=
  (∀ a ∈ ctx.callStack, MAlg w a) ∧ MChain w ctx.headScope

/-- **REUSE.** Minted data stays minted in every extension of its world. -/
theorem MExpr.mono {w w' : MintWorld} (h : w.Le w') {e : Expr} (he : MExpr w e) : MExpr w' e :=
  deepExpr_mono (fun _ _ => mintedLevel_mono h) e he
theorem MExprs.mono {w w' : MintWorld} (h : w.Le w') {xs : List Expr} (hx : MExprs w xs) : MExprs w' xs :=
  deepExprs_mono (fun _ _ => mintedLevel_mono h) xs hx
theorem MAlg.mono {w w' : MintWorld} (h : w.Le w') {a : Algorithm} (ha : MAlg w a) : MAlg w' a :=
  deepAlg_mono (fun _ _ => mintedLevel_mono h) a ha
theorem MScope.mono {w w' : MintWorld} (h : w.Le w') {s : ScopeCtx} (hs : MScope w s) : MScope w' s :=
  deepScope_mono (fun _ _ => mintedLevel_mono h) s hs
theorem MChain.mono {w w' : MintWorld} (h : w.Le w') {c : Option ScopeCtx} (hc : MChain w c) : MChain w' c :=
  deepOptScope_mono (fun _ _ => mintedLevel_mono h) c hc
theorem MCtx.mono {w w' : MintWorld} (h : w.Le w') {ctx : EvalCtx} (hc : MCtx w ctx) : MCtx w' ctx :=
  ⟨fun a ha => (hc.1 a ha).mono h, hc.2.mono h⟩

/-- A minted chain is a `MintedChain` of the world's map on its spine. -/
theorem mintedChain_of_minted (w : MintWorld) : ∀ {c : Option ScopeCtx}, MChain w c → MintedChain w.outer c
  | none, _ => by simp only [MintedChain]
  | some (.mk parent _ _ _ _ _ activation _), h => by
      simp only [MintedChain]
      exact ⟨fun k hk => (h.2.2.2.2.2 k hk).2, mintedChain_of_minted w h.1⟩

/-- Every activation index on a minted chain is covered by the world. -/
theorem activationChain_lt_of_minted (w : MintWorld) :
    ∀ {c : Option ScopeCtx}, MChain w c → ∀ k, some k ∈ ScopeCtx.activationChain c → k < w.bound
  | none, _, _, hk => by simp [ScopeCtx.activationChain] at hk
  | some (.mk parent _ _ _ _ _ activation _), h, k, hk => by
      simp only [ScopeCtx.activationChain, List.mem_cons] at hk
      rcases hk with hk | hk
      · exact (h.2.2.2.2.2 k hk.symm).1
      · exact activationChain_lt_of_minted w h.1 k hk

/-! ### An activation-free tree is minted in every world -/

section NoAct
open KatLang.NavigationWiring

mutual
  theorem minted_of_noActExpr (w : MintWorld) : ∀ e : Expr, noActExpr e = true → MExpr w e
    | .param _, _ => trivial
    | .num _, _ => trivial
    | .stringLiteral _, _ => trivial
    | .boolLiteral _, _ => trivial
    | .resolve _, _ => trivial
    | .emptySequence, _ => trivial
    | .unary _ a, h => minted_of_noActExpr w a (by simpa [noActExpr] using h)
    | .binary _ a b, h => by
        simp only [noActExpr, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w a h.1, minted_of_noActExpr w b h.2⟩
    | .comparison f links, h => by
        simp only [noActExpr, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w f h.1, minted_of_noActLinks w links h.2⟩
    | .index a bs, h => by
        simp only [noActExpr, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w a h.1, minted_of_noActExprs w bs h.2⟩
    | .sequenceSpread a, h => minted_of_noActExpr w a (by simpa [noActExpr] using h)
    | .listLiteral xs, h => minted_of_noActExprs w xs (by simpa [noActExpr] using h)
    | .algorithmExpr a, h => minted_of_noActAlg w a (by simpa [noActExpr] using h)
    | .capture xs, h => minted_of_noActExprs w xs (by simpa [noActExpr] using h)
    | .call f xs, h => by
        simp only [noActExpr, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w f h.1, minted_of_noActExprs w xs h.2⟩
    | .dotMember o _ fb none, h => by
        simp only [noActExpr, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w o h.1, minted_of_noActExpr w fb h.2, trivial⟩
    | .dotMember o _ fb (some args), h => by
        simp only [noActExpr, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w o h.1.1, minted_of_noActExpr w fb h.1.2, minted_of_noActExprs w args h.2⟩
  theorem minted_of_noActExprs (w : MintWorld) : ∀ xs : List Expr, noActExprs xs = true → MExprs w xs
    | [], _ => trivial
    | x :: xs, h => by
        simp only [noActExprs, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w x h.1, minted_of_noActExprs w xs h.2⟩
  theorem minted_of_noActLinks (w : MintWorld) :
      ∀ ls : List ComparisonLink, noActLinks ls = true → deepLinks (mintedLevel w) ls
    | [], _ => trivial
    | ⟨_, e⟩ :: ls, h => by
        simp only [noActLinks, Bool.and_eq_true] at h
        exact ⟨minted_of_noActExpr w e h.1, minted_of_noActLinks w ls h.2⟩
  theorem minted_of_noActAlg (w : MintWorld) : ∀ a : Algorithm, noActAlg a = true → MAlg w a
    | .builtin _, _ => trivial
    | .mk parent _ opens props output _, h => by
        simp only [noActAlg, Bool.and_eq_true] at h
        exact ⟨minted_of_noActParent w parent h.1.1.1, minted_of_noActExprs w opens h.1.1.2,
          minted_of_noActProps w props h.1.2, minted_of_noActExprs w output h.2⟩
    | .conditional parent opens branches _, h => by
        simp only [noActAlg, Bool.and_eq_true] at h
        exact ⟨minted_of_noActParent w parent h.1.1, minted_of_noActExprs w opens h.1.2,
          minted_of_noActBranches w branches h.2⟩
    | .alias parent opens props target _ _, h => by
        simp only [noActAlg, Bool.and_eq_true] at h
        exact ⟨minted_of_noActParent w parent h.1.1.1, minted_of_noActExprs w opens h.1.1.2,
          minted_of_noActProps w props h.1.2, minted_of_noActExpr w target h.2⟩
  theorem minted_of_noActProps (w : MintWorld) : ∀ ps : List PropDef, noActProps ps = true → MProps w ps
    | [], _ => trivial
    | ⟨_, a, _, _, _, _⟩ :: ps, h => by
        simp only [noActProps, Bool.and_eq_true] at h
        exact ⟨minted_of_noActAlg w a h.1, minted_of_noActProps w ps h.2⟩
  theorem minted_of_noActBranches (w : MintWorld) : ∀ bs : List CondBranch, noActBranches bs = true → MBranches w bs
    | [], _ => trivial
    | ⟨_, b⟩ :: bs, h => by
        simp only [noActBranches, Bool.and_eq_true] at h
        exact ⟨minted_of_noActAlg w b h.1, minted_of_noActBranches w bs h.2⟩
  theorem minted_of_noActParent (w : MintWorld) : ∀ c : Option ScopeCtx, noActParent c = true → MChain w c
    | none, _ => trivial
    | some s, h => minted_of_noActScope w s (by simpa [noActParent] using h)
  theorem minted_of_noActScope (w : MintWorld) : ∀ s : ScopeCtx, noActScope s = true → MScope w s
    | .mk parent _ opens props output branches activation _, h => by
        simp only [noActScope, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨ha, hp⟩, ho⟩, hpr⟩, hout⟩, hb⟩ := h
        have : activation = none := Option.isNone_iff_eq_none.mp ha
        subst this
        exact ⟨minted_of_noActParent w parent hp, minted_of_noActExprs w opens ho, minted_of_noActProps w props hpr,
          minted_of_noActExprs w output hout, minted_of_noActBranches w branches hb, mintedLevel_none w parent⟩
end

/-- **THE PREPARED PROGRAM.** The tree `runResultM` evaluates is minted in EVERY world, whatever
    activation indices a host put into it (`NavigationWiring.identify_noAct`). -/
theorem identified_minted (w : MintWorld) (e : Expr) (n : Nat) : MExpr w ((identifyPropertyExpr e).run' n) :=
  minted_of_noActExpr w _ (identify_noAct e n)

end NoAct

/-! ## 4. The writers -/

/-! ### Accessors and static wiring -/

theorem MAlg.parent {w : MintWorld} {a : Algorithm} (h : MAlg w a) : MChain w a.parent := by
  cases a <;> first | exact trivial | exact h.1
theorem MAlg.opens {w : MintWorld} {a : Algorithm} (h : MAlg w a) : MExprs w a.opens := by
  cases a <;> first | exact trivial | exact h.2.1
theorem MAlg.props {w : MintWorld} {a : Algorithm} (h : MAlg w a) : MProps w a.props := by
  cases a with
  | mk => exact h.2.2.1
  | builtin => exact trivial
  | conditional => exact trivial
  | alias => exact h.2.2.1
theorem MAlg.output {w : MintWorld} {a : Algorithm} (h : MAlg w a) : MExprs w a.output := by
  cases a with
  | mk => exact h.2.2.2
  | builtin => exact trivial
  | conditional => exact trivial
  | alias => exact ⟨h.2.2.2, trivial⟩
theorem MAlg.branches {w : MintWorld} {a : Algorithm} (h : MAlg w a) : MBranches w a.branches := by
  cases a with
  | conditional => exact h.2.2
  | _ => exact trivial

/-- A level built from a minted algorithm, unactivated. -/
theorem asScopeCtx_minted {w : MintWorld} {a : Algorithm} (h : MAlg w a) : MScope w a.asScopeCtx :=
  ⟨h.parent, h.opens, h.props, h.output, h.branches, mintedLevel_none w _⟩

/-- `chainRoot` returns a level of the chain it is given, unchanged. -/
theorem chainRoot_deep [AliasDomain] {c : LevelCond} : ∀ s : ScopeCtx, deepScope c s → deepScope c s.chainRoot
  | .mk none _ _ _ _ _ _ _, h => h
  | .mk (some p) _ _ _ _ _ _ _, h => chainRoot_deep p h.1

theorem withParent_deep [AliasDomain] {c : LevelCond} {p : Option ScopeCtx} {a : Algorithm} (hp : deepOptScope c p)
    (ha : deepAlg c a) : deepAlg c (a.withParent p) := by
  have hroot : deepOptScope c (p.map ScopeCtx.chainRoot) := by
    cases p with
    | none => trivial
    | some s => exact chainRoot_deep s hp
  unfold Algorithm.withParent
  split
  all_goals first
    | exact trivial
    | exact ⟨hroot, ha.2.1, ha.2.2.1, ha.2.2.2⟩
    | exact ⟨hp, ha.2.1, ha.2.2.1, ha.2.2.2⟩
    | exact ⟨hp, ha.2.1, ha.2.2⟩

theorem withParent_minted {w : MintWorld} {p : Option ScopeCtx} {a : Algorithm} (hp : MChain w p) (ha : MAlg w a) :
    MAlg w (a.withParent p) := withParent_deep hp ha

theorem withDeclarationId_minted {w : MintWorld} {a : Algorithm} (id : Option PropertyIdentity) (ha : MAlg w a) :
    MAlg w (a.withDeclarationId id) := by
  cases a <;> first | exact trivial | exact ha

theorem childOf_minted {w : MintWorld} {a child : Algorithm} (ha : MAlg w a) (hc : MAlg w child) :
    MAlg w (a.childOf child) := withParent_minted (asScopeCtx_minted ha) hc

theorem aliasPropertyView_minted {w : MintWorld} {a : Algorithm} (ha : MAlg w a) : MAlg w a.aliasPropertyView := by
  cases a with
  | alias => exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, trivial⟩
  | _ => exact ha

/-! ### Anchoring: in-context wiring keeps the world -/

/-- `activeDeclaration?` returns a level of the chain it walks, rebuilt identically. -/
theorem activeDeclaration?_minted {w : MintWorld} (required : ScopeCtx) :
    ∀ {level : Option ScopeCtx}, MChain w level → ∀ x, activeDeclaration? required level = some x → MScope w x
  | none, _, _, hx => by simp [activeDeclaration?] at hx
  | some (.mk parent ps op props out branches activation id), h, x, hx => by
      simp only [activeDeclaration?] at hx
      split at hx
      · cases hx; exact h
      · exact activeDeclaration?_minted required h.1 x hx

/-- `activatedDeclaration?` returns a level of the chain it walks, rebuilt identically. -/
theorem activatedDeclaration?_minted {w : MintWorld} (required : ScopeCtx) :
    ∀ {level : Option ScopeCtx}, MChain w level → ∀ x, activatedDeclaration? required level = some x → MScope w x
  | none, _, _, hx => by simp [activatedDeclaration?] at hx
  | some (.mk parent ps op props out branches activation id), h, x, hx => by
      simp only [activatedDeclaration?] at hx
      split at hx
      · cases hx; exact h
      · exact activatedDeclaration?_minted required h.1 x hx

/-- **ANCHORING.** `anchorChain` keeps an activated level with everything above it, replaces a static
    level by an activated level of the site chain, or re-parents a static level: the result is minted
    in the world of the chain and the site. -/
theorem anchorChain_minted {w : MintWorld} {site : Option ScopeCtx} (hsite : MChain w site) :
    ∀ {chain : Option ScopeCtx}, MChain w chain → MChain w (anchorChain site chain)
  | none, _ => by rw [anchorChain]; exact trivial
  | some (.mk parent ps op props out branches activation id), h => by
      unfold anchorChain
      split
      · exact h
      · rename_i hkeep
        split
        · rename_i active hact
          exact activatedDeclaration?_minted _ hsite active hact
        · have hnone : activation = none := by
            cases activation with
            | none => rfl
            | some _ => simp at hkeep
          subst hnone
          exact ⟨anchorChain_minted hsite h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, mintedLevel_none w _⟩

theorem siteScope?_minted {w : MintWorld} {ctx : EvalCtx} (hc : MCtx w ctx) : MChain w (siteScope? ctx) := by
  unfold siteScope?
  cases hh : ctx.headScope with
  | some s => have := hc.2; rw [hh] at this; exact this
  | none =>
    simp only [Option.orElse]
    cases hs : ctx.callStack with
    | nil => simp only [EvalCtx.head?, hs, List.head?_nil, Option.map_none]; exact trivial
    | cons a rest =>
      simp only [EvalCtx.head?, hs, List.head?_cons, Option.map_some]
      exact asScopeCtx_minted (hc.1 a (by rw [hs]; exact List.mem_cons_self))

/-- **THE DECLARING SCOPE IN CONTEXT** is minted in the world of the algorithm and the context. -/
theorem scopeInContext_minted {w : MintWorld} {a : Algorithm} {ctx : EvalCtx} (ha : MAlg w a) (hc : MCtx w ctx) :
    MScope w (scopeInContext a ctx) := by
  unfold scopeInContext
  simp only
  split
  · exact asScopeCtx_minted ha
  · split
    · rename_i active hact
      exact activeDeclaration?_minted _ (siteScope?_minted hc) active hact
    · exact ⟨anchorChain_minted (siteScope?_minted hc) ha.parent, ha.opens, ha.props, ha.output, ha.branches,
        mintedLevel_none w _⟩

theorem childOfInContext_minted {w : MintWorld} {parent child : Algorithm} {ctx : EvalCtx} (hp : MAlg w parent)
    (hch : MAlg w child) (hc : MCtx w ctx) : MAlg w (childOfInContext parent child ctx) :=
  withParent_minted (scopeInContext_minted hp hc) hch

theorem wireToCaller_minted {w : MintWorld} {ctx : EvalCtx} {a : Algorithm} (hc : MCtx w ctx) (ha : MAlg w a) :
    MAlg w (wireToCaller ctx a) := by
  unfold wireToCaller
  split
  · rename_i caller hcaller
    have hmem : caller ∈ ctx.callStack := by
      cases hs : ctx.callStack with
      | nil => rw [hs] at hcaller; simp at hcaller
      | cons x rest => rw [hs] at hcaller; simp at hcaller; subst hcaller; exact List.mem_cons_self
    exact childOfInContext_minted (hc.1 caller hmem) ha hc
  · exact ha

/-- `push` puts a minted algorithm on the stack and clears the head scope. -/
theorem push_minted {w : MintWorld} {a : Algorithm} {ctx : EvalCtx} (ha : MAlg w a) (hc : MCtx w ctx) :
    MCtx w (ctx.push a) := by
  refine ⟨fun x hx => ?_, trivial⟩
  simp only [EvalCtx.push, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ha
  · exact hc.1 x hx

/-- The context `lookupOpenProperties` resolves an open target in: the head's declaring scope in
    context, installed as head scope. -/
theorem openContext_minted {w : MintWorld} {a : Algorithm} {ctx : EvalCtx} (ha : MAlg w a) (hc : MCtx w ctx) :
    MCtx w { ctx.push a with headScope := some (scopeInContext a ctx) } :=
  ⟨(push_minted ha hc).1, scopeInContext_minted ha hc⟩

/-! ### Creation and installation -/

/-- The level body entry installs for activation `id`: the algorithm's own level, activated. -/
theorem installed_minted {w : MintWorld} {a : Algorithm} (ha : MAlg w a) :
    MScope (w.mint (ScopeCtx.activationChain a.parent)) (a.asScopeCtx.withActivation w.bound) := by
  have hle := w.le_mint (ScopeCtx.activationChain a.parent)
  have hs := asScopeCtx_minted (ha.mono hle)
  unfold Algorithm.asScopeCtx at hs ⊢
  simp only [ScopeCtx.withActivation]
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun k hk => ?_⟩
  cases hk
  exact ⟨by simp, by simp⟩

/-- **INSTALLATION AT BODY ENTRY.** From a state whose activation count is the world's bound, a body
    entry that records an activation mints exactly the index `w.bound`, over the algorithm's own
    parent chain, and returns a context minted in the world extended at that index; one that records
    none changes neither the state nor the world. In both cases the exit state's activation count is
    the exit world's bound. -/
theorem enterAlgorithmBody_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (w : MintWorld) (s : EvalState)
    (hb : w.bound = s.lexicalActivations.size) (ha : MAlg w a) (hc : MCtx w ctx) :
    ∃ w', w.Le w' ∧ w'.bound = ((enterAlgorithmBody a ctx env).runState s).2.lexicalActivations.size ∧
      (w' = w ∨ w' = w.mint (ScopeCtx.activationChain a.parent)) ∧
      ∀ ctx', ((enterAlgorithmBody a ctx env).runState s).1 = .ok ctx' → MCtx w' ctx' := by
  unfold enterAlgorithmBody
  split
  · refine ⟨w, MintWorld.Le.refl w, hb, Or.inl rfl, fun ctx' h => ?_⟩
    cases h
    exact push_minted ha hc
  · refine ⟨w.mint (ScopeCtx.activationChain a.parent), w.le_mint _, ?_, Or.inr rfl, fun ctx' h => ?_⟩
    · show w.bound + 1 = (s.lexicalActivations.push _).size
      simp [hb]
    · have hrun := OwnerContextStability.recordParameterActivation_run a.params
        { ctx with bindingContext := bodyBindingContext a ctx s } env s
      simp only [EvalM.bind_runState, EvaluatorCacheLaws.get_runState, hrun] at h
      cases h
      refine ⟨(push_minted (ha.mono (w.le_mint _)) (hc.mono (w.le_mint _))).1, ?_⟩
      show MScope _ (a.asScopeCtx.withActivation s.lexicalActivations.size)
      rw [← hb]
      exact installed_minted ha

/-- The property-style body entry is `enterAlgorithmBody` with another binding context. -/
theorem enterPropertyOwnerBody_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (bc : Nat) (w : MintWorld)
    (s : EvalState) (hb : w.bound = s.lexicalActivations.size) (ha : MAlg w a) (hc : MCtx w ctx) :
    ∃ w', w.Le w' ∧ w'.bound = ((enterPropertyOwnerBody a ctx env bc).runState s).2.lexicalActivations.size ∧
      (w' = w ∨ w' = w.mint (ScopeCtx.activationChain a.parent)) ∧
      ∀ ctx', ((enterPropertyOwnerBody a ctx env bc).runState s).1 = .ok ctx' → MCtx w' ctx' := by
  have hc' : MCtx w { ctx with bindingContext := bc, enteringInvocation := false } := hc
  obtain ⟨w', hle, hbound, hw, hres⟩ := enterAlgorithmBody_minted a
    { ctx with bindingContext := bc, enteringInvocation := false } env w s hb ha hc'
  unfold enterPropertyOwnerBody
  simp only [EvalM.bind_runState]
  revert hbound hres
  cases (enterAlgorithmBody a { ctx with bindingContext := bc, enteringInvocation := false } env).runState s with
  | mk out t =>
    intro hbound hres
    cases out with
    | error e => exact ⟨w', hle, hbound, hw, fun _ h => by cases h⟩
    | ok entered =>
      refine ⟨w', hle, hbound, hw, fun ctx' h => ?_⟩
      cases h
      exact hres entered rfl
    | incomplete => exact ⟨w', hle, hbound, hw, fun _ h => by cases h⟩

/-- **INSTALLATION AT FAMILY DISPATCH.** A selected clause body is wired under its family's level,
    activated with the index minted there (`w.bound`), over the family's own parent chain. -/
theorem wireSelectedBranchBody_minted (callee body : Algorithm) (names : List Ident) (ctx : EvalCtx) (env : ValEnv)
    (w : MintWorld) (s : EvalState) (hb : w.bound = s.lexicalActivations.size) (hcal : MAlg w callee)
    (hbody : MAlg w body) :
    let w' := w.mint (ScopeCtx.activationChain callee.parent)
    w.Le w' ∧ w'.bound = ((wireSelectedBranchBody callee body names ctx env).runState s).2.lexicalActivations.size ∧
      ∀ r, ((wireSelectedBranchBody callee body names ctx env).runState s).1 = .ok r → MAlg w' r := by
  intro w'
  have hle : w.Le w' := w.le_mint _
  have hrun := OwnerContextStability.recordParameterActivation_run names { ctx with enteringInvocation := true } env s
  unfold wireSelectedBranchBody
  simp only [EvalM.bind_runState, hrun]
  refine ⟨hle, by simp [w', hb], fun r h => ?_⟩
  cases h
  refine withParent_minted ?_ (hbody.mono hle)
  have hc := hcal.mono hle
  refine ⟨hc.parent, hc.opens, hc.props, hc.output, hc.branches, fun k hk => ?_⟩
  cases hk
  rw [← hb]
  exact ⟨by simp [w'], by simp [w']⟩

/-! ## 5. Stored cells, recursive requests and the public entry -/

/-- **MINTED DATA, BY TYPE**: every scope level at every depth of every expression, algorithm, scope
    and context a value holds satisfies the world's level condition; a type that holds none is
    trivially minted. Each instance keeps its fact in every extension. -/
class Minted (α : Type) where
  minted : MintWorld → α → Prop
  mono : ∀ {w w' : MintWorld}, w.Le w' → ∀ x, minted w x → minted w' x

export Minted (minted)

/-- Only explicitly scope-free payloads receive the trivial contract. A new request result
    type must select its own contract when the call table is elaborated. -/
private abbrev scopeFree (α : Type) : Minted α := ⟨fun _ _ => True, fun _ _ h => h⟩
instance : Minted Nat := scopeFree Nat
instance : Minted String := scopeFree String
instance : Minted Bool := scopeFree Bool
instance : Minted Unit := scopeFree Unit
instance : Minted Result := scopeFree Result
instance : Minted PreparedAlgorithmOutput := scopeFree PreparedAlgorithmOutput

instance instMintedExpr : Minted Expr := ⟨MExpr, fun h _ hx => hx.mono h⟩
instance instMintedAlgorithm : Minted Algorithm := ⟨MAlg, fun h _ hx => hx.mono h⟩
instance instMintedScope : Minted ScopeCtx := ⟨MScope, fun h _ hx => hx.mono h⟩
instance instMintedPropDef : Minted PropDef :=
  ⟨fun w p => deepProp (mintedLevel w) p, fun h p hx => deepProp_mono (fun _ _ => mintedLevel_mono h) p hx⟩
instance instMintedCondBranch : Minted CondBranch :=
  ⟨fun w b => deepBranch (mintedLevel w) b, fun h b hx => deepBranch_mono (fun _ _ => mintedLevel_mono h) b hx⟩
instance instMintedLink : Minted ComparisonLink := ⟨fun w l => MExpr w l.operand, fun h _ hx => hx.mono h⟩
instance instMintedCtx : Minted EvalCtx := ⟨MCtx, fun h _ hx => hx.mono h⟩

instance instMintedProd {α β : Type} [Minted α] [Minted β] : Minted (α × β) :=
  ⟨fun w p => minted w p.1 ∧ minted w p.2, fun h p hx => ⟨Minted.mono h p.1 hx.1, Minted.mono h p.2 hx.2⟩⟩
instance instMintedList {α : Type} [Minted α] : Minted (List α) :=
  ⟨fun w xs => ∀ x ∈ xs, minted w x, fun h _ hx x hm => Minted.mono h x (hx x hm)⟩
instance instMintedOption {α : Type} [Minted α] : Minted (Option α) :=
  ⟨fun w o => ∀ x, o = some x → minted w x, fun h _ hx x he => Minted.mono h x (hx x he)⟩
instance instMintedExcept {α : Type} [Minted α] : Minted (Except Error α) :=
  ⟨fun w o => ∀ x, o = .ok x → minted w x, fun h _ hx x he => Minted.mono h x (hx x he)⟩

/-- A stored suspension: an expression with the caller context it captured, a deferred application's
    callee, written cells and caller. A collector and a Ready payload hold values only. -/
def mintedSusp (w : MintWorld) : NeedSuspension → Prop
  | .expression source caller _ => minted w source ∧ minted w caller
  | .collector _ => True
  | .ready _ => True
  | .applied callee cells caller _ _ => minted w callee ∧ minted w cells ∧ minted w caller
instance instMintedSusp : Minted NeedSuspension :=
  ⟨mintedSusp, fun h x hx => by
    cases x with
    | expression source caller _ => exact ⟨Minted.mono h source hx.1, Minted.mono h caller hx.2⟩
    | collector => trivial
    | ready => trivial
    | applied callee cells caller _ _ =>
      exact ⟨Minted.mono h callee hx.1, Minted.mono h cells hx.2.1, Minted.mono h caller hx.2.2⟩⟩

/-- A published CALLABLE identity. -/
def mintedCallable (w : MintWorld) : NeedCallableState → Prop
  | .projected outcome => minted w outcome
  | _ => True
instance instMintedCallable : Minted NeedCallableState :=
  ⟨mintedCallable, fun h x hx => by
    cases x with
    | projected o => exact Minted.mono (α := Except Error (Option Algorithm)) h o hx
    | _ => trivial⟩

/-- A prepared invocation supply: its written cells. -/
def mintedPlan (w : MintWorld) : NeedPlanSupply → Prop
  | .prepared outcome => minted w outcome
  | _ => True
instance instMintedPlan : Minted NeedPlanSupply :=
  ⟨mintedPlan, fun h x hx => by
    cases x with
    | prepared o => exact Minted.mono (α := Except Error (List (Nat × Option Expr))) h o hx
    | _ => trivial⟩

/-- A stored need cell: its suspension, its published CALLABLE identity and its prepared supply. Its
    VALUE outcome, route and recorded callee and receiver addresses hold no scope. -/
instance instMintedCell : Minted NeedCell :=
  ⟨fun w c => minted w c.suspension ∧ minted w c.callable ∧ minted w c.plan,
   fun h _ hx => ⟨Minted.mono h _ hx.1, Minted.mono h _ hx.2.1, Minted.mono h _ hx.2.2⟩⟩

instance instMintedArg : Minted ResolvedArgumentAlgorithm :=
  ⟨fun w a => minted w a.source?, fun h _ hx => Minted.mono h _ hx⟩

instance instMintedItem : Minted CallableCallItem :=
  ⟨fun w i => minted w i.source? ∧ minted w i.callable?,
   fun h _ hx => ⟨Minted.mono h _ hx.1, Minted.mono h _ hx.2⟩⟩

def mintedSuffix (w : MintWorld) : PreparedSequenceBuiltinSuffixArg → Prop
  | .deferred item => minted w item
  | _ => True
instance instMintedSuffix : Minted PreparedSequenceBuiltinSuffixArg :=
  ⟨mintedSuffix, fun h x hx => by
    cases x with
    | deferred i => exact Minted.mono h i hx
    | _ => trivial⟩

def mintedBound (w : MintWorld) : BoundSequenceBuiltinArguments → Prop
  | .ordinary _ controls => minted w controls
  | .argumentView _ => True
  | .retainedSlice _ controls => minted w controls
  | .pendingCandidates _ controls => minted w controls
instance instMintedBound : Minted BoundSequenceBuiltinArguments :=
  ⟨mintedBound, fun h x hx => by
    cases x with
    | ordinary _ c => exact Minted.mono h c hx
    | argumentView => trivial
    | retainedSlice _ c => exact Minted.mono h c hx
    | pendingCandidates _ c => exact Minted.mono h c hx⟩

def mintedSpread (w : MintWorld) : SpreadSupply → Prop
  | .items _ => True
  | .cells cells => minted w cells
instance instMintedSpread : Minted SpreadSupply :=
  ⟨mintedSpread, fun h x hx => by
    cases x with
    | items => trivial
    | cells c => exact Minted.mono h c hx⟩

def mintedOrigin (w : MintWorld) : CalleeOrigin → Prop
  | .written callee caller => minted w callee ∧ minted w caller
  | .bound owner binding => minted w owner ∧ minted w binding
  | _ => True
instance instMintedOrigin : Minted CalleeOrigin :=
  ⟨mintedOrigin, fun h x hx => by
    cases x with
    | written e c => exact ⟨Minted.mono h e hx.1, Minted.mono h c hx.2⟩
    | bound o b => exact ⟨Minted.mono h o hx.1, Minted.mono h b hx.2⟩
    | _ => trivial⟩

instance instMintedResolved : Minted ResolvedProperty :=
  ⟨fun w r => minted w r.owner ∧ minted w r.binding ∧ minted w r.alg,
   fun h _ hx => ⟨Minted.mono h _ hx.1, Minted.mono h _ hx.2.1, Minted.mono h _ hx.2.2⟩⟩

def mintedChaseEnd (w : MintWorld) : AliasChaseEnd → Prop
  | .identity alg last => minted w alg ∧ minted w last
  | .valueView a => minted w a
  | .runtime a => minted w a
instance instMintedChaseEnd : Minted AliasChaseEnd :=
  ⟨mintedChaseEnd, fun h x hx => by
    cases x with
    | identity a l => exact ⟨Minted.mono h a hx.1, Minted.mono h l hx.2⟩
    | valueView a => exact Minted.mono h a hx
    | runtime a => exact Minted.mono h a hx⟩

def mintedTerminal (w : MintWorld) : AliasTerminal → Prop
  | .plain alg _ => minted w alg
  | .binding owner binding alg _ => minted w owner ∧ minted w binding ∧ minted w alg
  | .runtime a _ => minted w a
instance instMintedTerminal : Minted AliasTerminal :=
  ⟨mintedTerminal, fun h x hx => by
    cases x with
    | plain a => exact Minted.mono h a hx
    | binding o b a => exact ⟨Minted.mono h o hx.1, Minted.mono h b hx.2.1, Minted.mono h a hx.2.2⟩
    | runtime a => exact Minted.mono h a hx⟩

/-- A visited chase key is the key of an alias minted in the world: what one chase compares are the
    keys of aliases of ONE association. -/
instance instMintedChaseKey : Minted AliasChaseKey :=
  ⟨fun w k => ∃ b, k = aliasChaseKey b ∧ MAlg w b, fun h _ ⟨b, hk, hb⟩ => ⟨b, hk, hb.mono h⟩⟩

/-! ### The state invariant and the world-indexed triple -/

/-- **THE STATE INVARIANT.** The world covers exactly the activations the state has recorded, and
    every stored need cell is minted in it. No other state component holds a scope level: the
    property cache and its active keys and the alias cells hold printed keys, values and addresses;
    an activation record holds values and addresses. -/
structure MInv (w : MintWorld) (s : EvalState) : Prop where
  bound : w.bound = s.lexicalActivations.size
  cells : ∀ (a : Nat) (c : NeedCell), s.needs[a]? = some c → minted w c

/-- The empty world: nothing minted. -/
def MintWorld.empty : MintWorld := ⟨fun _ => [], 0⟩

theorem minv_empty : MInv MintWorld.empty EvalState.empty :=
  ⟨rfl, fun _ _ h => by simp [EvalState.empty] at h⟩

/-- **THE WORLD-INDEXED TRIPLE.** From every state the world `w` describes, every outcome of `m` —
    success, ordinary failure, the incomplete outcome — ends in a state described by an EXTENSION
    `w'` of `w`, and a success satisfies `Q` in `w'`. -/
def MSound {α : Type} (w : MintWorld) (m : EvalM α) (Q : MintWorld → α → Prop) : Prop :=
  ∀ s, MInv w s → ∃ w', w.Le w' ∧ MInv w' (m.runState s).2 ∧ ∀ x, (m.runState s).1 = .ok x → Q w' x

theorem MSound.bind {α β : Type} {w : MintWorld} {m : EvalM α} {f : α → EvalM β}
    {Q : MintWorld → α → Prop} {R : MintWorld → β → Prop}
    (hm : MSound w m Q) (hf : ∀ w' a, w.Le w' → Q w' a → MSound w' (f a) R) : MSound w (m >>= f) R := by
  intro s vs
  rw [EvalM.bind_runState]
  obtain ⟨w₁, h₁, vt, rt⟩ := hm s vs
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at vt rt
    cases out with
    | error e => exact ⟨w₁, h₁, vt, fun _ h => by cases h⟩
    | ok a =>
      obtain ⟨w₂, h₂, vu, ru⟩ := hf w₁ a h₁ (rt a rfl) t vt
      exact ⟨w₂, h₁.trans h₂, vu, ru⟩
    | incomplete => exact ⟨w₁, h₁, vt, fun _ h => by cases h⟩

theorem MSound.pure {α : Type} {w : MintWorld} {Q : MintWorld → α → Prop} (x : α) (h : Q w x) :
    MSound w (Pure.pure x : EvalM α) Q :=
  fun _ vs => ⟨w, MintWorld.Le.refl w, vs, fun y hy => by cases hy; exact h⟩

theorem MSound.conseq {α : Type} {w : MintWorld} {m : EvalM α} {Q R : MintWorld → α → Prop}
    (hm : MSound w m Q) (hq : ∀ w' x, w.Le w' → Q w' x → R w' x) : MSound w m R :=
  fun s vs => let ⟨w', hle, v, r⟩ := hm s vs; ⟨w', hle, v, fun x hx => hq _ _ hle (r x hx)⟩

theorem MSound.error {α : Type} {w : MintWorld} {Q : MintWorld → α → Prop} (e : Error) :
    MSound w (EvalM.error e : EvalM α) Q :=
  fun _ vs => ⟨w, MintWorld.Le.refl w, vs, fun _ h => by cases h⟩

theorem MSound.of_run {α : Type} {w : MintWorld} {m m' : EvalM α} {Q : MintWorld → α → Prop}
    (heq : ∀ s, m.runState s = m'.runState s) (h : MSound w m' Q) : MSound w m Q := by
  intro s vs
  rw [heq s]
  exact h s vs

/-- The installers in triple form: body entry, from every state the world describes. -/
theorem enterAlgorithmBody_msound {w : MintWorld} {a : Algorithm} {ctx : EvalCtx} (env : ValEnv)
    (ha : MAlg w a) (hc : MCtx w ctx) :
    MSound w (enterAlgorithmBody a ctx env) (fun w' ctx' => MCtx w' ctx') := by
  intro s vs
  obtain ⟨w', hle, hb, hw, hres⟩ := enterAlgorithmBody_minted a ctx env w s vs.bound ha hc
  refine ⟨w', hle, ⟨hb, ?_⟩, hres⟩
  have hneeds : ((enterAlgorithmBody a ctx env).runState s).2.needs = s.needs :=
    EvaluatorDiscipline.needs_enterAlgorithmBody a ctx env s
  intro i c hc'
  rw [hneeds] at hc'
  exact Minted.mono hle c (vs.cells i c hc')

/-- The property-style body entry in triple form: `enterAlgorithmBody` with another binding context. -/
theorem enterPropertyOwnerBody_msound {w : MintWorld} {a : Algorithm} {ctx : EvalCtx} (env : ValEnv) (bc : Nat)
    (ha : MAlg w a) (hc : MCtx w ctx) :
    MSound w (enterPropertyOwnerBody a ctx env bc) (fun w' ctx' => MCtx w' ctx') := by
  unfold enterPropertyOwnerBody
  exact MSound.bind (enterAlgorithmBody_msound env ha
      (ctx := { ctx with bindingContext := bc, enteringInvocation := false }) hc)
    (fun _ _ _ hentered => MSound.pure _ hentered)

/-- The entry of a binding cell's row in triple form. The entry of an exported calculation keeps the call
    stack, the declaring chain, the heap and the activations, so only the body entry mints. -/
theorem enterAliasCellRow_msound {w : MintWorld} {a : Algorithm} {ctx : EvalCtx} (state : EvalState)
    (ha : MAlg w a) (hc : MCtx w ctx) :
    MSound w (enterAliasCellRow a ctx state) (fun w' ctx' => MCtx w' ctx') := by
  unfold enterAliasCellRow
  split
  · exact enterAlgorithmBody_msound [] ha (by exact hc)
  split
  · refine MSound.bind (Q := fun w' ctx' => MCtx w' ctx') (fun s vs => ⟨w, .refl _, ⟨vs.bound, vs.cells⟩,
      fun entered h => ?_⟩) (fun w' rowCtx hle hrow => ?_)
    · cases h
      exact hc
    · split
      · exact enterAlgorithmBody_msound [] (ha.mono hle) hrow
      · exact enterPropertyOwnerBody_msound [] _ (ha.mono hle) hrow
  · exact enterAlgorithmBody_msound [] ha hc

/-- Family dispatch in triple form. -/
theorem wireSelectedBranchBody_msound {w : MintWorld} {callee body : Algorithm} (names : List Ident) (ctx : EvalCtx)
    (env : ValEnv) (hcal : MAlg w callee) (hbody : MAlg w body) :
    MSound w (wireSelectedBranchBody callee body names ctx env) (fun w' r => MAlg w' r) := by
  intro s vs
  obtain ⟨hle, hb, hres⟩ := wireSelectedBranchBody_minted callee body names ctx env w s vs.bound hcal hbody
  refine ⟨_, hle, ⟨hb, ?_⟩, hres⟩
  have hrun := OwnerContextStability.recordParameterActivation_run names { ctx with enteringInvocation := true } env s
  have hneeds : ((wireSelectedBranchBody callee body names ctx env).runState s).2.needs = s.needs := by
    unfold wireSelectedBranchBody
    simp only [EvalM.bind_runState, hrun]
    rfl
  intro i c hc'
  rw [hneeds] at hc'
  exact Minted.mono hle c (vs.cells i c hc')

/-! ### The cell supplying a runtime chase step -/

private theorem MInv.pushCell {w : MintWorld} {s : EvalState} (hs : MInv w s)
    {cell : NeedCell} (hc : minted w cell) : MInv w {s with needs := s.needs.push cell} := by
  refine ⟨hs.bound, fun i c h => ?_⟩
  change (s.needs.push cell)[i]? = some c at h
  rw [Array.getElem?_push] at h
  split at h
  · cases h; exact hc
  · exact hs.cells i c h

/-- Forming the binding cell preserves the association, including on a first use that enters
    the alias body and stores the target and its entered context in a fresh suspension. -/
theorem aliasBindingCell_msound {w : MintWorld} {a : Algorithm} {target : Expr} {ctx : EvalCtx}
    (ha : MAlg w a) (ht : MExpr w target) (hc : MCtx w ctx) :
    MSound w (aliasBindingCell a target ctx) (fun _ _ => True) := by
  intro s hs
  by_cases hp : ∃ n, target = .param n
  · obtain ⟨n, rfl⟩ := hp
    let caller := ctx.push a
    change ∃ _, _ ∧ MInv _ ((supplyNeed (.param n) caller []).runState s).2 ∧ _
    rcases NeedControl.Allocation.captured_outcome n caller s with herr | ⟨act, t, hr, hframe, _⟩
    · rw [NeedControl.Allocation.supply_param_refused _ _ _ _ _ herr]
      exact ⟨w, .refl _, hs, fun _ _ => trivial⟩
    · have hstate : MInv w t := by rw [hframe]; exact ⟨hs.bound, hs.cells⟩
      cases hfind : lookupAssoc n (act.map ParameterActivation.needs |>.getD caller.needEnv) with
      | some addr =>
        rw [NeedControl.Allocation.supply_param_transports _ _ _ _ _ _ _ hr hfind]
        exact ⟨w, .refl _, hstate, fun _ _ => trivial⟩
      | none =>
        rw [NeedControl.Allocation.supply_unbound_param _ _ _ _ _ _ hr hfind]
        exact ⟨w, .refl _, hstate.pushCell ⟨⟨ht, push_minted ha hc⟩, trivial, trivial⟩, fun _ _ => trivial⟩
  · have hnp : ∀ n, target ≠ .param n := fun n h => hp ⟨n, h⟩
    cases hl : lookupAliasCell (aliasBindingCellKey a ctx s) s.aliasCells with
    | some addr =>
      rw [RuntimeAliasLaws.aliasBindingCell_recorded _ _ _ _ _ hnp hl]
      exact ⟨w, .refl _, hs, fun _ _ => trivial⟩
    | none =>
      obtain ⟨entered, u, he, _, _, _, hrun⟩ := RuntimeAliasLaws.aliasBindingCell_establishes _ _ _ _ hnp hl
      obtain ⟨w', hle, hu, hentered⟩ := enterAliasCellRow_msound s ha hc s hs
      rw [he] at hu hentered
      rw [hrun]
      have hcell := hu.pushCell (cell := { suspension := .expression target entered [] })
        ⟨⟨ht.mono hle, hentered entered rfl⟩, trivial, trivial⟩
      exact ⟨w', hle, ⟨hcell.bound, hcell.cells⟩, fun _ _ => trivial⟩

/-- The projection of a cell that already holds a projected identity returns that identity in the state
    it found (`MemoLinks.projectNeedCallable_projected`), so the identity is minted. The runtime chase
    step reads it so, with no reuse judgment, since the owner decision of 2026-12-12 (option B). -/
theorem projected_minted {w : MintWorld} {s t : EvalState} {addr : Nat}
    {cell : NeedCell} {found next : Algorithm} (hs : MInv w s) (hcell : s.needs[addr]? = some cell)
    (hpub : cell.callable = .projected (.ok (some found)))
    (hrun : (projectNeedCallable addr).runState s = (.ok (some next), t)) :
    next = found ∧ MInv w t ∧ MAlg w next := by
  have hfound := (hs.cells addr cell hcell).2.1
  change mintedCallable w cell.callable at hfound
  rw [hpub] at hfound
  have hm : MAlg w found := hfound _ rfl _ rfl
  rw [MemoLinks.projectNeedCallable_projected addr s cell _ hcell hpub] at hrun
  cases hrun
  exact ⟨rfl, hs, hm⟩

/-! ### The call contract and the per-body obligation -/

/-- **THE CALL PRECONDITION**: every scope-carrying argument of the request is minted in the world.
    Values, environments, names, counts and addresses are unconstrained. -/
def CallPreM (w : MintWorld) : EvalCall → Prop
  | .whileLoop step ctx _ _ cells => minted w step ∧ minted w ctx ∧ minted w cells
  | .aliasStepIsRuntime step target ctx visited => minted w step ∧ minted w target ∧ minted w ctx ∧ minted w visited
  | .aliasValue wired ctx _ => minted w wired ∧ minted w ctx
  | .resolveAliasChase _ _ a ctx visited last => minted w a ∧ minted w ctx ∧ minted w visited ∧ minted w last
  | .resolveAliasTarget a ctx => minted w a ∧ minted w ctx
  | .resolveAliasStructure a ctx => minted w a ∧ minted w ctx
  | .resolveAliasValueTarget a ctx => minted w a ∧ minted w ctx
  | .aliasOriginBinding? a ctx => minted w a ∧ minted w ctx
  | .lookupLexicalProperty a _ ctx => minted w a ∧ minted w ctx
  | .lookupLexicalValueProperty a _ ctx => minted w a ∧ minted w ctx
  | .needPlanNormalizeCallee callee ctx => minted w callee ∧ minted w ctx
  | .resolveAlg e ctx => minted w e ∧ minted w ctx
  | .projectNeedCallable _ => True
  | .projectNeedWrittenAt _ source caller => minted w source ∧ minted w caller
  | .linkCallable _ => True
  | .projectParameterCallable _ ctx => minted w ctx
  | .projectNeedWritten source caller => minted w source ∧ minted w caller
  | .projectNeedStructuralMember source ctx => minted w source ∧ minted w ctx
  | .resolveCalleeAlg f ctx => minted w f ∧ minted w ctx
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg _ _ args _ => minted w args
  | .resolveDotReceiver? e ctx => minted w e ∧ minted w ctx
  | .resolveDotReceiver e ctx => minted w e ∧ minted w ctx
  | .algorithmIntrinsicRoute receiver ctx => minted w receiver ∧ minted w ctx
  | .demandNeedRecursive _ => True
  | .evalSuppliedAt _ e ctx _ => minted w e ∧ minted w ctx
  | .linkValue _ => True
  | .algorithmOfValue _ argsOpt ctx _ => minted w argsOpt ∧ minted w ctx
  | .capturedCallee _ => True
  | .referenceReceiverValue target targetAlg ctx _ => minted w target ∧ minted w targetAlg ∧ minted w ctx
  | .algorithmCalleeOf receiver ctx _ => minted w receiver ∧ minted w ctx
  | .evalSuppliedCallCounted origin callee cells ctx _ _ =>
      minted w origin ∧ minted w callee ∧ minted w cells ∧ minted w ctx
  | .evalNeedUserSupply callee _ ctx _ => minted w callee ∧ minted w ctx
  | .evalNeedFamilySupply callee _ ctx _ _ => minted w callee ∧ minted w ctx
  | .invokeNeed arg => minted w arg
  | .runNeedStepSlots step ctx _ cells _ => minted w step ∧ minted w ctx ∧ minted w cells
  | .runNeedWhileRound step ctx _ cells _ => minted w step ∧ minted w ctx ∧ minted w cells
  | .evalAlgOutputSlots a ctx _ => minted w a ∧ minted w ctx
  | .formOutputRow ctx _ e => minted w ctx ∧ minted w e
  | .whileVerdictSlots a ctx _ => minted w a ∧ minted w ctx
  | .evalAlgOutputPreparedCore a ctx _ => minted w a ∧ minted w ctx
  | .evalOutputRowsPreparedCore rows rowCtx _ => minted w rows ∧ minted w rowCtx
  | .evalAlgOutputCountedCore a ctx _ => minted w a ∧ minted w ctx
  | .evalZeroArgumentDemandOutputCounted a ctx _ => minted w a ∧ minted w ctx
  | .evalArgumentValueCounted arg => minted w arg
  | .evalZeroArgPropertyAccessCounted owner binding resolvedAlgorithm ctx _ _ =>
      minted w owner ∧ minted w binding ∧ minted w resolvedAlgorithm ∧ minted w ctx
  | .evalConditionalCallbackCallCounted callee _ ctx _ _ => minted w callee ∧ minted w ctx
  | .evalUserCallbackCallCounted callee _ ctx _ => minted w callee ∧ minted w ctx
  | .evalResolvedCallbackCallCounted callee _ ctx _ _ => minted w callee ∧ minted w ctx
  | .demandSequenceBuiltinCallItemValue item ctx => minted w item ∧ minted w ctx
  | .bindSequenceBuiltinArguments _ _ args ctx => minted w args ∧ minted w ctx
  | .evalReduceCounted _ stepAlg start ctx _ => minted w stepAlg ∧ minted w start ∧ minted w ctx
  | .evalFilterCounted _ _ predicateAlg ctx _ => minted w predicateAlg ∧ minted w ctx
  | .evalMapCounted _ transformAlg ctx _ => minted w transformAlg ∧ minted w ctx
  | .applyBuiltinCountedSequence _ _ args ctx _ => minted w args ∧ minted w ctx
  | .applyBuiltinCounted _ args ctx _ => minted w args ∧ minted w ctx
  | .evalExplicitSequenceValueItems a ctx _ => minted w a ∧ minted w ctx
  | .evalExplicitSequenceValueRowSlots rows rowCtx _ => minted w rows ∧ minted w rowCtx
  | .evalExplicitSequenceValueExprSlots expr ctx _ => minted w expr ∧ minted w ctx
  | .evalUserCallCounted callee args ctx _ => minted w callee ∧ minted w args ∧ minted w ctx
  | .evalConditionalCallCounted callee args ctx _ _ => minted w callee ∧ minted w args ∧ minted w ctx
  | .evalResolvedCallCounted callee args ctx _ _ origin =>
      minted w callee ∧ minted w args ∧ minted w ctx ∧ minted w origin
  | .evalCallCountedExpr f args ctx _ => minted w f ∧ minted w args ∧ minted w ctx
  | .callLexicalWithReceiverCounted _ receiver fallback extraArgs ctx _ =>
      minted w receiver ∧ minted w fallback ∧ minted w extraArgs ∧ minted w ctx
  | .rejectDotStringIntrinsicArguments argsOpt ctx _ => minted w argsOpt ∧ minted w ctx
  | .evalDotStringReceiverValue target targetAlg ctx _ => minted w target ∧ minted w targetAlg ∧ minted w ctx
  | .evalDotCallCounted target _ fallback argsOpt ctx _ =>
      minted w target ∧ minted w fallback ∧ minted w argsOpt ∧ minted w ctx
  | .rejectInvokeIntrinsicArguments argsOpt ctx _ => minted w argsOpt ∧ minted w ctx
  | .invokeCallReferenceValue _ => True
  | .argumentViewCells _ => True
  | .evalArgumentViewBuiltin _ _ => True
  | .evalSequenceSpreadOperandValue e ctx _ => minted w e ∧ minted w ctx
  | .evalRunValue e ctx _ => minted w e ∧ minted w ctx
  | .evalSequenceSpreadCounted e ctx _ => minted w e ∧ minted w ctx
  | .evalSupplySpread e ctx _ => minted w e ∧ minted w ctx
  | .evalListLiteralCounted elements ctx _ => minted w elements ∧ minted w ctx
  | .evalUnaryCounted _ operand ctx _ => minted w operand ∧ minted w ctx
  | .evalBinaryCounted _ a b ctx _ => minted w a ∧ minted w b ∧ minted w ctx
  | .evalComparisonCounted first links ctx _ => minted w first ∧ minted w links ∧ minted w ctx
  | .evalComparisonLinksCounted previousExpr _ _ links ctx _ =>
      minted w previousExpr ∧ minted w links ∧ minted w ctx
  | .evalCounted e ctx _ => minted w e ∧ minted w ctx

/-- **THE CALL POSTCONDITION**: the result is minted in the exit world (type-directed). -/
def CallPostM (w : MintWorld) : (c : EvalCall) → c.Ret → Prop
  | .whileLoop .., r => minted w r
  | .aliasStepIsRuntime .., r => minted w r
  | .aliasValue .., r => minted w r
  | .resolveAliasChase .., r => minted w r
  | .resolveAliasTarget .., r => minted w r
  | .resolveAliasStructure .., r => minted w r
  | .resolveAliasValueTarget .., r => minted w r
  | .aliasOriginBinding? .., r => minted w r
  | .lookupLexicalProperty .., r => minted w r
  | .lookupLexicalValueProperty .., r => minted w r
  | .needPlanNormalizeCallee .., r => minted w r
  | .resolveAlg .., r => minted w r
  | .projectNeedCallable .., r => minted w r
  | .projectNeedWrittenAt .., r => minted w r
  | .linkCallable .., r => minted w r
  | .projectParameterCallable .., r => minted w r
  | .projectNeedWritten .., r => minted w r
  | .projectNeedStructuralMember .., r => minted w r
  | .resolveCalleeAlg .., r => minted w r
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg .., r => minted w r
  | .resolveDotReceiver? .., r => minted w r
  | .resolveDotReceiver .., r => minted w r
  | .algorithmIntrinsicRoute .., r => minted w r
  | .demandNeedRecursive .., r => minted w r
  | .evalSuppliedAt .., r => minted w r
  | .linkValue .., r => minted w r
  | .algorithmOfValue .., r => minted w r
  | .capturedCallee .., r => minted w r
  | .referenceReceiverValue .., r => minted w r
  | .algorithmCalleeOf .., r => minted w r
  | .evalSuppliedCallCounted .., r => minted w r
  | .evalNeedUserSupply .., r => minted w r
  | .evalNeedFamilySupply .., r => minted w r
  | .invokeNeed .., r => minted w r
  | .runNeedStepSlots .., r => minted w r
  | .runNeedWhileRound .., r => minted w r
  | .evalAlgOutputSlots .., r => minted w r
  | .formOutputRow .., r => minted w r
  | .whileVerdictSlots .., r => minted w r
  | .evalAlgOutputPreparedCore .., r => minted w r
  | .evalOutputRowsPreparedCore .., r => minted w r
  | .evalAlgOutputCountedCore .., r => minted w r
  | .evalZeroArgumentDemandOutputCounted .., r => minted w r
  | .evalArgumentValueCounted .., r => minted w r
  | .evalZeroArgPropertyAccessCounted .., r => minted w r
  | .evalConditionalCallbackCallCounted .., r => minted w r
  | .evalUserCallbackCallCounted .., r => minted w r
  | .evalResolvedCallbackCallCounted .., r => minted w r
  | .demandSequenceBuiltinCallItemValue .., r => minted w r
  | .bindSequenceBuiltinArguments .., r => minted w r
  | .evalReduceCounted .., r => minted w r
  | .evalFilterCounted .., r => minted w r
  | .evalMapCounted .., r => minted w r
  | .applyBuiltinCountedSequence .., r => minted w r
  | .applyBuiltinCounted .., r => minted w r
  | .evalExplicitSequenceValueItems .., r => minted w r
  | .evalExplicitSequenceValueRowSlots .., r => minted w r
  | .evalExplicitSequenceValueExprSlots .., r => minted w r
  | .evalUserCallCounted .., r => minted w r
  | .evalConditionalCallCounted .., r => minted w r
  | .evalResolvedCallCounted .., r => minted w r
  | .evalCallCountedExpr .., r => minted w r
  | .callLexicalWithReceiverCounted .., r => minted w r
  | .rejectDotStringIntrinsicArguments .., r => minted w r
  | .evalDotStringReceiverValue .., r => minted w r
  | .evalDotCallCounted .., r => minted w r
  | .rejectInvokeIntrinsicArguments .., r => minted w r
  | .invokeCallReferenceValue .., r => minted w r
  | .argumentViewCells .., r => minted w r
  | .evalArgumentViewBuiltin .., r => minted w r
  | .evalSequenceSpreadOperandValue .., r => minted w r
  | .evalRunValue .., r => minted w r
  | .evalSequenceSpreadCounted .., r => minted w r
  | .evalSupplySpread .., r => minted w r
  | .evalListLiteralCounted .., r => minted w r
  | .evalUnaryCounted .., r => minted w r
  | .evalBinaryCounted .., r => minted w r
  | .evalComparisonCounted .., r => minted w r
  | .evalComparisonLinksCounted .., r => minted w r
  | .evalCounted .., r => minted w r

/-- The contract every call of an answer `rec` keeps, in every world. -/
def RecMinted (rec : EvalRec) : Prop :=
  ∀ (c : EvalCall) (w : MintWorld), CallPreM w c → MSound w (rec c) (fun w' r => CallPostM w' c r)

/-- Endpoint contract for the evaluator bodies. The stronger request-by-request obligation
    `DialogueBodyMinted` implies this contract (`DialogueBodyMinted.endpoints`). -/
def BodyMinted : Prop := ∀ rec : EvalRec, RecMinted rec → RecMinted (evalStep rec)

open EvaluatorDialogue

/-- Local world obligations at the leaves and recursive requests of one evaluator body. A
    continuation must accept any completed recursive answer satisfying its call contract.
    Intermediate requests and their states are checked before the answer is available. -/
def DialogueMinted {α : Type} (Q : MintWorld → α → Prop) (w : MintWorld) : Dialogue α → Prop
  | .done (out, s) => ∃ v, w.Le v ∧ MInv v s ∧ ∀ x, out = .ok x → Q v x
  | .ask c s k => ∃ v, w.Le v ∧ MInv v s ∧ CallPreM v c ∧
      ∀ u (r : Answer c.Ret), v.Le u → MInv u r.2 → r.1.isIncomplete = false →
        (∀ x, r.1 = .ok x → CallPostM u c x) → DialogueMinted Q u (k r)

/-- Proof obligation over the production dialogue built from each evaluator body, proved by
    `dialogueBodyMinted_holds` (module `ActivationChainRest`). -/
def DialogueBodyMinted : Prop :=
  ∀ c w s, MInv w s → CallPreM w c → DialogueMinted (fun v x => CallPostM v c x) w (body c s)

private theorem empty_chase {w a ctx} (ha : MAlg w a) (hc : MCtx w ctx) (fc pr : Bool) :
    CallPreM w (.resolveAliasChase fc pr a ctx [] none) :=
  ⟨ha, hc, by simp [minted], by simp [minted]⟩

private theorem MExprs.member {w : MintWorld} :
    ∀ {xs : List Expr}, MExprs w xs → ∀ e ∈ xs, MExpr w e
  | [], _, _, h => by cases h
  | x :: xs, hx, e, h => by
    rcases List.mem_cons.1 h with rfl | he
    · exact hx.1
    · exact MExprs.member hx.2 e he

/-- The ordinary body reader either refuses before entry or calls the row evaluator in exactly
    the installer's state and world. Quantification over the recursive oracle pins that call
    boundary, including the parent's activation chain when a fresh index is installed. -/
theorem prepared_output_entry {a ctx env w s} (hs : MInv w s)
    (hc : CallPreM w (.evalAlgOutputPreparedCore a ctx env)) :
    (∃ err : Error, ∀ rec, (evalStep rec (.evalAlgOutputPreparedCore a ctx env)).runState s = (.error err, s)) ∨
    ∃ v entered t, (enterAlgorithmBody a ctx env).runState s = (.ok entered, t) ∧ w.Le v ∧
      (v = w ∨ v = w.mint (ScopeCtx.activationChain a.parent)) ∧ MInv v t ∧
      CallPreM v (.evalOutputRowsPreparedCore a.output entered env) ∧
      ∀ rec, (evalStep rec (.evalAlgOutputPreparedCore a ctx env)).runState s =
        (rec (.evalOutputRowsPreparedCore a.output entered env)).runState t := by
  by_cases hb : ∃ b, a = .builtin b
  · obtain ⟨b, rfl⟩ := hb
    exact .inl ⟨_, fun _ => rfl⟩
  have eqn (rec : EvalRec) : evalStep rec (.evalAlgOutputPreparedCore a ctx env) =
      (ActivatedBody.check a >>= fun _ => enterAlgorithmBody a ctx env >>= fun c =>
        rec (.evalOutputRowsPreparedCore a.output c env)) := by
    cases a <;> first | rfl | exact False.elim (hb ⟨_, rfl⟩)
  cases hadm : ActivatedBody.admissionError? a with
  | some err =>
    exact .inl ⟨err, fun rec => by rw [eqn, ActivatedBody.check, hadm]; rfl⟩
  | none =>
    have he := WhileRoundProduction.enter_run a ctx env s
    obtain ⟨v, hle, bound, which, hctx⟩ := enterAlgorithmBody_minted a ctx env w s hs.bound hc.1 hc.2
    have heap := EvaluatorDiscipline.needs_enterAlgorithmBody a ctx env s
    rw [he] at bound hctx heap
    refine .inr ⟨v, _, _, he, hle, which, ⟨bound, ?_⟩, ⟨(MAlg.mono hle hc.1).output.member, hctx _ rfl⟩, ?_⟩
    · intro i cell hcell
      dsimp only at heap
      rw [heap] at hcell
      exact Minted.mono hle cell (hs.cells i cell hcell)
    · intro rec
      rw [eqn, ActivatedBody.check, hadm, EvalM.pure_bind, EvalM.bind_runState, he]

/-- The invocation wrapper issues its first chase with an empty history, then projects the
    terminal in the world returned by that chase. This is one actual body dialogue case. -/
theorem invocation_dialogue_minted {a ctx w s} (hs : MInv w s)
    (hc : CallPreM w (.resolveAliasTarget a ctx)) :
    DialogueMinted (fun v x => CallPostM v (.resolveAliasTarget a ctx) x) w
      (body (.resolveAliasTarget a ctx) s) := by
  change ∃ v, w.Le v ∧ MInv v s ∧ CallPreM v (.resolveAliasChase true true a ctx [] none) ∧ _
  refine ⟨w, .refl _, hs, empty_chase hc.1 hc.2 _ _, ?_⟩
  rintro u ⟨out, t⟩ _ ht _ post
  cases out with
  | error e => exact ⟨u, .refl _, ht, fun _ h => by cases h⟩
  | ok result =>
    have hres := post result rfl
    cases result with
    | identity alg last => exact ⟨u, .refl _, ht, fun _ h => by cases h; exact hres.1⟩
    | valueView alg | runtime alg => exact ⟨u, .refl _, ht, fun _ h => by cases h; exact aliasPropertyView_minted hres⟩
  | incomplete => exact ⟨u, .refl _, ht, fun _ h => by cases h⟩

/-- Structural projection uses the same initial world and returns a projected algorithm or absence. -/
theorem structure_dialogue_minted {a ctx w s} (hs : MInv w s)
    (hc : CallPreM w (.resolveAliasStructure a ctx)) :
    DialogueMinted (fun v x => CallPostM v (.resolveAliasStructure a ctx) x) w
      (body (.resolveAliasStructure a ctx) s) := by
  change ∃ v, w.Le v ∧ MInv v s ∧ CallPreM v (.resolveAliasChase false true a ctx [] none) ∧ _
  refine ⟨w, .refl _, hs, empty_chase hc.1 hc.2 _ _, ?_⟩
  rintro u ⟨out, t⟩ _ ht _ post
  cases out with
  | error e => exact ⟨u, .refl _, ht, fun _ h => by cases h⟩
  | ok result =>
    have hres := post result rfl
    cases result with
    | identity alg last => exact ⟨u, .refl _, ht, fun _ h _ he => by cases h; cases he; exact hres.1⟩
    | valueView alg | runtime alg => exact ⟨u, .refl _, ht, fun _ h _ he => by cases h; cases he⟩
  | incomplete => exact ⟨u, .refl _, ht, fun _ h => by cases h⟩

/-- The value wrapper keeps the first chase's terminal while a second, static chase runs.
    Its terminal binding therefore uses the first answer weakened into the second exit world. -/
theorem value_dialogue_minted {a ctx w s} (hs : MInv w s)
    (hc : CallPreM w (.resolveAliasValueTarget a ctx)) :
    DialogueMinted (fun v x => CallPostM v (.resolveAliasValueTarget a ctx) x) w
      (body (.resolveAliasValueTarget a ctx) s) := by
  change ∃ v, w.Le v ∧ MInv v s ∧ CallPreM v (.resolveAliasChase true false a ctx [] none) ∧ _
  refine ⟨w, .refl _, hs, empty_chase hc.1 hc.2 _ _, ?_⟩
  rintro u ⟨out, t⟩ hwu ht _ post
  cases out with
  | error e => exact ⟨u, .refl _, ht, fun _ h => by cases h⟩
  | ok result =>
    change ∃ v, u.Le v ∧ MInv v t ∧ CallPreM v (.resolveAliasChase false false a ctx [] none) ∧ _
    refine ⟨u, .refl _, ht, empty_chase (MAlg.mono hwu hc.1) (MCtx.mono hwu hc.2) _ _, ?_⟩
    rintro v ⟨out, z⟩ huv hz _ _
    cases out with
    | error e => exact ⟨v, .refl _, hz, fun _ h => by cases h⟩
    | ok static =>
      have hres := Minted.mono huv result (post result rfl)
      cases result with
      | identity alg last =>
        cases last with
        | none => exact ⟨v, .refl _, hz, fun _ h => by cases h; exact hres.1⟩
        | some pair =>
          obtain ⟨owner, binding⟩ := pair
          have hpair := hres.2 _ rfl
          exact ⟨v, .refl _, hz, fun _ h => by cases h; exact ⟨hpair.1, hpair.2, hres.1⟩⟩
      | valueView alg | runtime alg => exact ⟨v, .refl _, hz, fun _ h => by cases h; exact hres⟩
    | incomplete => exact ⟨v, .refl _, hz, fun _ h => by cases h⟩
  | incomplete => exact ⟨u, .refl _, ht, fun _ h => by cases h⟩

private theorem DialogueMinted.run {α : Type} {Q : MintWorld → α → Prop} {w : MintWorld}
    {d : Dialogue α} (hd : DialogueMinted Q w d) (rec : EvalRec) (hr : RecMinted rec) :
    ∃ v, w.Le v ∧ MInv v (d.run rec).2 ∧ ∀ x, (d.run rec).1 = .ok x → Q v x := by
  induction d generalizing w with
  | done r => cases r; exact hd
  | ask c s k ih =>
    obtain ⟨v, hle, hs, hc, hk⟩ := hd
    obtain ⟨u, hv, hu, hp⟩ := hr c v hc s hs
    simp only [Dialogue.run]
    split
    · exact ⟨u, hle.trans hv, hu, fun _ h => by cases h⟩
    · rename_i h
      have hnext := hk u _ hv hu (Bool.eq_false_iff.mpr h) hp
      obtain ⟨z, hz, ht, hq⟩ := ih _ hnext
      exact ⟨z, (hle.trans hv).trans hz, ht, hq⟩

/-- The dialogue of a single production body suffices for that body's endpoint contract. -/
theorem body_endpoint_of_dialogue {c : EvalCall} {w : MintWorld}
    (h : ∀ s, MInv w s → DialogueMinted (fun v x => CallPostM v c x) w (body c s))
    (rec : EvalRec) (hr : RecMinted rec) : MSound w (evalStep rec c) (fun v x => CallPostM v c x) := by
  intro s hs
  rw [← body_run]
  exact (h s hs).run rec hr

theorem DialogueBodyMinted.endpoints (h : DialogueBodyMinted) : BodyMinted :=
  fun rec hr c w hc => body_endpoint_of_dialogue (fun s hs => h c w s hs hc) rec hr

/-- Worlds for an ordered list of actual entries. Each later world retains every earlier
    index, including when a later request no longer holds the earlier algorithm. -/
inductive EntryWorlds : MintWorld → List Entry → MintWorld → Prop where
  | nil {w v} : w.Le v → EntryWorlds w [] v
  | cons {w u v e es} : w.Le u → MInv u e.state → CallPreM u e.call →
      EntryWorlds u es v → EntryWorlds w (e :: es) v

theorem EntryWorlds.le {w es v} (h : EntryWorlds w es v) : w.Le v := by
  induction h with
  | nil h => exact h
  | cons h _ _ _ ih => exact h.trans ih

private theorem EntryWorlds.earlier {w u v es} (h : EntryWorlds u es v) (hw : w.Le u) : EntryWorlds w es v := by
  cases h with
  | nil h => exact .nil (hw.trans h)
  | cons h hs hc ht => exact .cons (hw.trans h) hs hc ht

private theorem EntryWorlds.append {w u v xs ys} (hx : EntryWorlds w xs u) (hy : EntryWorlds u ys v) :
    EntryWorlds w (xs ++ ys) v := by
  induction hx with
  | nil h => exact hy.earlier h
  | cons h hs hc _ ih => exact .cons h hs hc (ih hy)

/-- A fuel-exhausted history still records the entries it reached. Its normalized answer
    discards the state. Only a completed answer supplies a postcondition on the returned state. -/
def HistoryMinted {α : Type} (Q : MintWorld → α → Prop) (w : MintWorld) (h : History α) : Prop :=
  ∃ v, EntryWorlds w h.entries v ∧ (h.answer.1.isIncomplete = false →
    MInv v h.answer.2 ∧ ∀ x, h.answer.1 = .ok x → Q v x)

private theorem DialogueMinted.walk {α : Type} {Q : MintWorld → α → Prop} {w : MintWorld}
    {d : Dialogue α} (hd : DialogueMinted Q w d) (child : (c : EvalCall) → EvalState → History c.Ret)
    (hchild : ∀ c v s, MInv v s → CallPreM v c → HistoryMinted (fun u x => CallPostM u c x) v (child c s)) :
    HistoryMinted Q w (d.walk child) := by
  induction d generalizing w with
  | done r =>
    cases r
    obtain ⟨v, hv, hs, hp⟩ := hd
    exact ⟨v, .nil hv, fun _ => ⟨hs, hp⟩⟩
  | ask c s k ih =>
    obtain ⟨v, hle, hs, hc, hk⟩ := hd
    obtain ⟨u, es, post⟩ := hchild c v s hs hc
    unfold Dialogue.walk History.continueWith
    split
    · exact ⟨u, es.earlier hle, by simp [EvalOutcome.isIncomplete]⟩
    · rename_i h
      have complete := Bool.eq_false_iff.mpr h
      obtain ⟨hu, hp⟩ := post complete
      obtain ⟨z, tail, hz⟩ := ih _ (hk u _ es.le hu complete hp)
      exact ⟨z, (es.earlier hle).append tail, hz⟩

/-- A single extending sequence of worlds for *all* entries made at this fuel, including the
    entries made before an incomplete result. `BreakpointReplay.ordinary_history_answer`
    identifies this history's outcome and state with the production fuel evaluator. -/
theorem history_minted (hbody : DialogueBodyMinted) (n : Nat) (c : EvalCall) (w : MintWorld)
    (s : EvalState) (hs : MInv w s) (hc : CallPreM w c) :
    HistoryMinted (fun v x => CallPostM v c x) w (history (fun _ _ => false) n c s) := by
  induction n generalizing c w s with
  | zero => exact ⟨w, .nil (.refl _), by simp [history, EvalOutcome.isIncomplete]⟩
  | succ n ih =>
    obtain ⟨v, entries, post⟩ := (hbody c w s hs hc).walk (history (fun _ _ => false) n)
      (fun c w s hs hc => ih c w s hs hc)
    simp only [history, Bool.false_eq_true, ↓reduceIte, History.enter, HistoryMinted]
    refine ⟨v, .cons (.refl _) hs hc entries, ?_⟩
    split
    · simp [EvalOutcome.isIncomplete]
    · exact post

/-- Increasing fuel retains every earlier call and entry state. The remaining fuel recorded on
    the entry itself changes. A child truncated at lower fuel has no continuation there. -/
private def CoversEntries (lower upper : List Entry) : Prop :=
  ∀ e ∈ lower, ∃ fuel, { e with fuel := fuel } ∈ upper

private theorem walk_covers {α : Type} (d : Dialogue α) (lo hi : (c : EvalCall) → EvalState → History c.Ret)
    (covers : ∀ c s, CoversEntries (lo c s).entries (hi c s).entries)
    (agrees : ∀ c s, (lo c s).answer.1.isIncomplete = false → (lo c s).answer = (hi c s).answer) :
    CoversEntries (d.walk lo).entries (d.walk hi).entries := by
  induction d with
  | done r => intro _ h; cases h
  | ask c s k ih =>
    unfold Dialogue.walk History.continueWith
    by_cases h : (lo c s).answer.1.isIncomplete = true
    · rw [ite_eq_left h]
      split
      · exact covers c s
      · intro e he
        obtain ⟨fuel, hf⟩ := covers c s e he
        exact ⟨fuel, List.mem_append_left _ hf⟩
    · have hdone := Bool.eq_false_iff.mpr h
      have heq := agrees c s hdone
      simp only [← heq, hdone, Bool.false_eq_true, ↓reduceIte]
      intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨f, hf⟩ := covers c s e he
        exact ⟨f, List.mem_append_left _ hf⟩
      · obtain ⟨f, hf⟩ := ih _ e he
        exact ⟨f, List.mem_append_right _ hf⟩

private theorem history_covers {n m : Nat} (h : n ≤ m) (c : EvalCall) (s : EvalState) :
    CoversEntries (history (fun _ _ => false) n c s).entries (history (fun _ _ => false) m c s).entries := by
  induction n generalizing m c s with
  | zero => intro _ h; cases h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hnm : n ≤ m := Nat.le_of_succ_le_succ h
      have hwalk := walk_covers (body c s) (history (fun _ _ => false) n) (history (fun _ _ => false) m)
        (ih hnm) (fun c' s' hdone => by
          rw [BreakpointReplay.ordinary_history_answer] at hdone ⊢
          rw [BreakpointReplay.ordinary_history_answer]
          apply (completed_stable hnm c' s' _).symm
          exact (evalFuel_completes_iff _ _ _).2 (fun he => by rw [he] at hdone; cases hdone))
      simp only [history, Bool.false_eq_true, ↓reduceIte, History.enter]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨m + 1, List.mem_cons_self⟩
      · obtain ⟨f, hf⟩ := hwalk e he
        exact ⟨f, List.mem_cons_of_mem _ hf⟩

/-- An ordinary request reached at lower evaluator fuel is reached with the same call and
    full entry state at higher fuel. Its remaining evaluator fuel may change. -/
theorem history_entry_of_le {n m : Nat} (h : n ≤ m) (c : EvalCall) (s : EvalState) :
    ∀ e ∈ (history (fun _ _ => false) n c s).entries,
      ∃ fuel, { e with fuel := fuel } ∈ (history (fun _ _ => false) m c s).entries :=
  history_covers h c s

/-- The completed part of fuel `n` keeps the contract. -/
theorem completedPart_minted (n : Nat)
    (ih : ∀ c s w, Completes (evalFuel n c) s → MInv w s → CallPreM w c →
      ∃ w', w.Le w' ∧ MInv w' ((evalFuel n c).runState s).2 ∧
        ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPostM w' c x) :
    RecMinted (completedPart n) := by
  intro c w pc s vs
  by_cases hc : Completes (evalFuel n c) s
  · simp only [completedPart, ite_eq_left hc]
    exact ih c s w hc vs pc
  · simp only [completedPart, ite_eq_right hc]
    exact ⟨w, MintWorld.Le.refl w, vs, fun _ h => by cases h⟩

/-- **TRANSFER (completed fuel runs).** Under the per-body obligation, every completed run of the
    total core at every fuel, from a state of world `w` and a request minted in `w`, ends in a state
    of an extension of `w` with a result minted there. -/
theorem minted_transfer (hbody : BodyMinted) :
    ∀ n c s w, Completes (evalFuel n c) s → MInv w s → CallPreM w c →
      ∃ w', w.Le w' ∧ MInv w' ((evalFuel n c).runState s).2 ∧
        ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPostM w' c x := by
  intro n
  induction n with
  | zero => intro c s w hc; exact absurd rfl hc
  | succ n ih =>
    intro c s w hc vs pc
    have hpart := completedPart_minted n ih
    have hstep := evalStep_monotone _ _ (evalFuel_approx_completedPart n) c s
    have hne := (evalFuel_completes_iff (n + 1) c s).1 hc
    rw [evalFuel_succ] at hne ⊢
    by_cases hraw : ((evalStep (evalFuel n) c).runState s).1 = .incomplete
    · rw [normalize_of_incomplete _ s hraw] at hne; exact absurd rfl hne
    · rw [normalize_of_complete _ s hraw]
      rcases hstep with hi | he
      · exfalso; apply hraw; unfold EvalM.IsIncompleteAt at hi; rw [hi]
      · rw [he]; exact hbody _ hpart c w pc s vs

/-- **PRODUCTION.** Under the per-body obligation, every production operation keeps the contract on
    EVERY outcome. -/
theorem production_minted (hbody : BodyMinted) (c : EvalCall) (w : MintWorld) (pc : CallPreM w c) :
    MSound w (evalUnbounded c) (fun w' r => CallPostM w' c r) := by
  intro s vs
  by_cases hc : ProductionCompletes (evalUnbounded c) s
  · obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
    rw [← hr]
    exact minted_transfer hbody m c s w hm vs pc
  · rw [production_incomplete_state c s hc]
    exact ⟨w, MintWorld.Le.refl w, vs, fun _ h => by cases h⟩

theorem production_recMinted (hbody : BodyMinted) : RecMinted evalUnbounded :=
  fun c w pc => production_minted hbody c w pc

/-! ### The public run -/

/-- The prelude holds no activation: it is minted in every world. -/
theorem prelude_minted (w : MintWorld) : MAlg w preludeAlg :=
  minted_of_noActAlg w preludeAlg (by decide)

/-- The public entry context — the prelude on the call stack, no head scope — is minted in every
    world. -/
theorem entry_ctx_minted (w : MintWorld) : MCtx w { callStack := [preludeAlg] } :=
  ⟨fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact prelude_minted w, trivial⟩

/-- A state-preserving operation keeps every world. -/
theorem MSound.of_state_eq {α : Type} {w : MintWorld} {m : EvalM α} (h : ∀ s, (m.runState s).2 = s) :
    MSound w m (fun _ _ => True) :=
  fun s vs => ⟨w, MintWorld.Le.refl w, by rw [h s]; exact vs, fun _ _ => trivial⟩

/-- The run-result boundary keeps the state. -/
theorem exportRunValue_msound {w : MintWorld} (value : Result) :
    MSound w (exportRunValue value) (fun _ _ => True) :=
  MSound.of_state_eq fun s => by
    unfold exportRunValue requireCallRefFree
    split <;> rfl

theorem MExprs.take {w : MintWorld} : ∀ (xs : List Expr) (n : Nat), MExprs w xs → MExprs w (xs.take n)
  | [], n, _ => by rw [List.take_nil]; exact trivial
  | _ :: _, 0, _ => trivial
  | _ :: xs, .succ n, h => ⟨h.1, MExprs.take xs n h.2⟩

theorem withOutput_minted {w : MintWorld} {rows : List Expr} {a : Algorithm} (ha : MAlg w a) (hr : MExprs w rows) :
    MAlg w (a.withOutput rows) := by
  cases a with
  | mk => exact ⟨ha.1, ha.2.1, ha.2.2.1, hr⟩
  | _ => exact ha

/-- The rows the root row gate keeps are rows of the root. -/
theorem rootRowGate?_minted {w : MintWorld} {wired : Algorithm} {rootRows : RootRowInputs}
    {earlier : List Expr} {names : List Ident} (hw : MAlg w wired)
    (h : rootRowGate? wired rootRows = some (earlier, names)) : MExprs w earlier := by
  unfold rootRowGate? at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨index, names'⟩, _, heq⟩ := h
    injection heq with h₁ _
    subst h₁
    exact MExprs.take _ _ hw.output

/-- The public wrapper either reports an error directly or issues one minted request from its
    entry state. The continuation preserves the state returned by that request. Quantifying over
    the evaluator answer pins the request before any nested evaluator body is run. -/
def MintedEntry (w : MintWorld) (entry : EvalRec → EvalM Result) : Prop :=
  (∃ err : Error, ∀ rec s, (entry rec).runState s = (.error err, s)) ∨
    ∃ (c : EvalCall) (k : c.Ret → EvalM Result), CallPreM w c ∧
      (∀ r s, ((k r).runState s).2 = s) ∧ ∀ rec s, (entry rec).runState s = (rec c >>= k).runState s

private theorem missingRootInputs_entry (w : MintWorld) (wired : Algorithm) (rows : RootRowInputs)
    (hw : MAlg w wired) :
    MintedEntry w (fun rec => missingRootInputsWith
      (fun a => EvalRec.evalAlgOutputCountedCore rec a { callStack := [preludeAlg] } []) wired rows) := by
  unfold missingRootInputsWith
  generalize he : rootRowGate? wired rows = gate
  cases gate with
  | none => exact .inl ⟨_, fun _ _ => rfl⟩
  | some pair =>
    obtain ⟨earlier, names⟩ := pair
    cases earlier with
    | nil => exact .inl ⟨_, fun _ _ => rfl⟩
    | cons row rest =>
      exact .inr ⟨.evalAlgOutputCountedCore (wired.withOutput (row :: rest)) { callStack := [preludeAlg] } [],
        fun _ => .error (.unresolvedImplicitParams names),
        ⟨withOutput_minted hw (rootRowGate?_minted hw he), entry_ctx_minted w⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Without a per-body premise, identify the first request (if any) at the prepared public entry.
    This covers admission failures, the root row gate, and normal evaluation. -/
theorem public_entry_minted (e : Expr) (rows : RootRowInputs) (w : MintWorld) :
    MintedEntry w (fun rec => PublicRunBridge.runResultWith rec e rows) := by
  unfold MintedEntry
  simp only [ValidationFrame.runResultWith_split_pure]
  have hid := identified_minted w e 0
  generalize (identifyPropertyExpr e).run' 0 = prepared at hid ⊢
  cases ValidationFrame.admitReceived e with
  | error v => exact .inl ⟨v.toError, fun _ _ => rfl⟩
  | ok admitted =>
    cases admitted
    have hrun (x : Expr) (hx : MExpr w x) : MintedEntry w (fun rec =>
        EvalRec.evalRunValue rec x { callStack := [preludeAlg] } [] >>= exportRunValue) :=
      .inr ⟨.evalRunValue x { callStack := [preludeAlg] } [], exportRunValue, ⟨hx, entry_ctx_minted w⟩,
        fun r s => by unfold exportRunValue requireCallRefFree; split <;> rfl, fun _ _ => rfl⟩
    simp only [PublicRunBridge.rootRun]
    cases prepared with
    | algorithmExpr a =>
      dsimp only
      split
      · exact hrun _ hid
      · exact missingRootInputs_entry w _ rows (wireToCaller_minted (entry_ctx_minted w) hid)
    | _ => exact hrun _ hid

/-- From a described state the public outcome has an extension world, conditional on
    `BodyMinted`, which follows from `dialogueBodyMinted_holds` (module `ActivationChainRest`) through
    `DialogueBodyMinted.endpoints`. This is a postcondition on the returned state. -/
theorem public_minted (hbody : BodyMinted) (e : Expr) (rows : RootRowInputs) (w : MintWorld) :
    MSound w (runResultM e rows) (fun _ _ => True) := by
  intro s hs
  rw [PublicRunBridge.runResultM_is_production]
  rcases public_entry_minted e rows w with ⟨err, he⟩ | ⟨c, k, hc, hk, he⟩
  · rw [he]; exact ⟨w, .refl _, hs, fun _ _ => trivial⟩
  · rw [he]
    exact MSound.bind (production_minted hbody c w hc)
      (fun _ r _ _ => MSound.of_state_eq (hk r)) s hs

/-- The public run from its actual entry state: the final state — on every outcome — is described by
    a world. -/
theorem public_minted_from_empty (hbody : BodyMinted) (e : Expr) (rootRows : RootRowInputs) :
    ∃ w, MInv w ((runResultM e rootRows).runState EvalState.empty).2 :=
  let ⟨w, _, hw, _⟩ := public_minted hbody e rootRows MintWorld.empty EvalState.empty minv_empty
  ⟨w, hw⟩

/-! ## 6. The corollary: one repeat-visit decision -/

/-- The activation-qualified part of Lean's chase key (`aliasCellShapeKey`): the alias's
    declaration, the shape of its declaring chain and EVERY activation of that chain. -/
def chainComponent (a : Algorithm) : Option PropertyIdentity × Option ScopeCtx × List (Option Nat) :=
  (a.declarationId, a.parent.map cacheScopeShape, ScopeCtx.activationChain a.parent)

/-- The same part with C#'s activation component: the NEAREST activation of the declaring chain
    (`Evaluator.AliasChaseVisit` over `DeclaringActivation`). -/
def nearestComponent (a : Algorithm) : Option PropertyIdentity × Option ScopeCtx × Option Nat :=
  (a.declarationId, a.parent.map cacheScopeShape, nearestActivation a.parent)

/-- **FIXED DECLARATION AND SHAPE.** For two aliases minted in ONE world whose declaring chains have
    one shape, whole activation chains are equal exactly when nearest activations are. -/
theorem minted_chain_eq_iff_nearest {w : MintWorld} {a b : Algorithm} (ha : MAlg w a) (hb : MAlg w b)
    (hshape : a.parent.map cacheScopeShape = b.parent.map cacheScopeShape) :
    ScopeCtx.activationChain a.parent = ScopeCtx.activationChain b.parent ↔
      nearestActivation a.parent = nearestActivation b.parent :=
  activationChain_eq_iff_nearest w.outer (mintedChain_of_minted w ha.parent) (mintedChain_of_minted w hb.parent) hshape

/-- The two components identify the same pairs of aliases minted in one world. -/
theorem minted_component_iff {w : MintWorld} {a b : Algorithm} (ha : MAlg w a) (hb : MAlg w b) :
    chainComponent a = chainComponent b ↔ nearestComponent a = nearestComponent b := by
  simp only [chainComponent, nearestComponent, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, (minted_chain_eq_iff_nearest ha hb h₂).1 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, (minted_chain_eq_iff_nearest ha hb h₂).2 h₃⟩

/-- The chase's repeat-visit decision over a sequence of steps (`EvalBody.resolveAliasChase`, its
    `visited.contains key` test) under a key: the position of the first step whose key an earlier
    step already holds, or none. A specification (membership is decided classically: a scope shape
    has no decidable equality). -/
noncomputable def firstRepeat {κ : Type} (key : Algorithm → κ) (steps : List Algorithm) : Option Nat :=
  go steps [] 0
where
  go : List Algorithm → List κ → Nat → Option Nat
    | [], _, _ => none
    | a :: rest, visited, i =>
        haveI := Classical.propDecidable (key a ∈ visited)
        if key a ∈ visited then some i else go rest (key a :: visited) (i + 1)

theorem mem_component_iff {w : MintWorld} {a : Algorithm} (ha : MAlg w a) (hist : List Algorithm)
    (hh : ∀ b ∈ hist, MAlg w b) :
    chainComponent a ∈ hist.map chainComponent ↔ nearestComponent a ∈ hist.map nearestComponent := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    exact ⟨b, hb, (minted_component_iff (hh b hb) ha).1 he⟩
  · rintro ⟨b, hb, he⟩
    exact ⟨b, hb, (minted_component_iff (hh b hb) ha).2 he⟩

theorem firstRepeat_go_eq {w : MintWorld} :
    ∀ (steps hist : List Algorithm) (i : Nat), (∀ a ∈ steps, MAlg w a) → (∀ b ∈ hist, MAlg w b) →
      firstRepeat.go chainComponent steps (hist.map chainComponent) i =
        firstRepeat.go nearestComponent steps (hist.map nearestComponent) i
  | [], _, _, _, _ => rfl
  | a :: rest, hist, i, hs, hh => by
      have ha : MAlg w a := hs a (List.mem_cons_self ..)
      have hiff := mem_component_iff ha hist hh
      unfold firstRepeat.go
      by_cases h : chainComponent a ∈ hist.map chainComponent
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]
        have := firstRepeat_go_eq rest (a :: hist) (i + 1) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
          (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ha
            · exact hh x hx)
        simpa only [List.map_cons] using this

/-- The first repeat in any supplied sequence of algorithms minted in a common world.
    The public-run specialization for observed requests is `public_chase_repeat`. -/
theorem chase_decision_agrees {w : MintWorld} (steps : List Algorithm) (hs : ∀ a ∈ steps, MAlg w a) :
    firstRepeat chainComponent steps = firstRepeat nearestComponent steps :=
  firstRepeat_go_eq steps [] 0 hs (fun _ h => by cases h)

/-- The nominal key's non-activation part: host marks, component marks and the host-built shape
    suffix. -/
def restComponent (a : Algorithm) : List (Nat × Nat) × List (Nat × Nat) × String :=
  (hostMarks 0 (ScopeCtx.hostChainOf a.parent), hostMarks 0 (ScopeCtx.componentChainOf a.parent),
    match a.declarationId with
    | some _ => ""
    | none => "#" ++ reprStr (cacheAlgorithmShape a))

/-- Lean's nominal chase key is a function of the non-activation part and `chainComponent`. -/
def keyOf (rest : List (Nat × Nat) × List (Nat × Nat) × String)
    (comp : Option PropertyIdentity × Option ScopeCtx × List (Option Nat)) : AliasChaseKey :=
  { hostMarks := rest.1, componentMarks := rest.2.1,
    remainder := reprStr comp.1 ++ "@" ++ reprStr comp.2.1 ++ "@" ++ reprStr comp.2.2 ++ rest.2.2 }

theorem aliasChaseKey_eq_keyOf (a : Algorithm) : aliasChaseKey a = keyOf (restComponent a) (chainComponent a) := rfl

/-- **ONE DIRECTION ON THE PRINTED KEY.** For aliases minted in one world with equal non-activation
    part, equal C# components give equal Lean keys. The converse would need injectivity of the
    opaque printed remainder (`reprStr`), which the kernel cannot see (ledger E-35); this module states
    the agreement over components (`chase_decision_agrees`), and the printed-key decision stays
    outside it. -/
theorem aliasChaseKey_eq_of_nearest {w : MintWorld} {a b : Algorithm} (ha : MAlg w a) (hb : MAlg w b)
    (hrest : restComponent a = restComponent b) (hn : nearestComponent a = nearestComponent b) :
    aliasChaseKey a = aliasChaseKey b := by
  rw [aliasChaseKey_eq_keyOf, aliasChaseKey_eq_keyOf, hrest, (minted_component_iff ha hb).2 hn]

/-- **AT A CHASE REQUEST.** Every key a minted chase request has already visited is the key of an
    alias minted in the request's world, and the component decision for the alias being chased
    against it is the same under either activation component. -/
theorem chase_request_components {w : MintWorld} {fc pr : Bool} {a : Algorithm} {ctx : EvalCtx}
    {visited : List AliasChaseKey} {last : Option (Algorithm × PropDef)}
    (h : CallPreM w (.resolveAliasChase fc pr a ctx visited last)) :
    MAlg w a ∧ ∀ k ∈ visited, ∃ b, k = aliasChaseKey b ∧ MAlg w b ∧
      (chainComponent a = chainComponent b ↔ nearestComponent a = nearestComponent b) := by
  obtain ⟨ha, _, hv, _⟩ := h
  refine ⟨ha, fun k hk => ?_⟩
  obtain ⟨b, hkb, hb⟩ := hv k hk
  exact ⟨b, hkb, hb, minted_component_iff ha hb⟩

/-! ### One association across every fuel observation of the public root request -/

/-- A concrete activated level on a spine, with its actual outer chain. -/
def OccursOver (id : Nat) (tail : List (Option Nat)) : Option ScopeCtx → Prop
  | none => False
  | some (.mk p _ _ _ _ _ act _) =>
      (act = some id ∧ ScopeCtx.activationChain p = tail) ∨ OccursOver id tail p

private theorem MintedChain.lookup {outer : Nat → List (Option Nat)} {id tail} :
    ∀ {p}, MintedChain outer p → OccursOver id tail p → outer id = tail
  | none, _, h => by simp [OccursOver] at h
  | some (.mk _ _ _ _ _ _ _ _), hm, h => by
    rw [MintedChain] at hm
    rw [OccursOver] at h
    rcases h with ⟨hact, htail⟩ | hin
    · exact (hm.1 id hact).symm.trans htail
    · exact MintedChain.lookup hm.2 hin

private theorem MintedChain.of_lookup {outer : Nat → List (Option Nat)} :
    ∀ p, (∀ id tail, OccursOver id tail p → outer id = tail) → MintedChain outer p
  | none, _ => by simp [MintedChain]
  | some (.mk parent _ _ _ _ _ _ _), h => by
    simp only [OccursOver] at h
    rw [MintedChain]
    exact ⟨fun id hact => (h id _ (.inl ⟨hact, rfl⟩)).symm,
      MintedChain.of_lookup parent (fun id tail hin => h id tail (.inr hin))⟩

/-- A recursive entry observed at some positive remaining fuel in an ordinary run of the
    root call. The relation mentions no world and no activation property. -/
def ObservedAt (root : EvalCall) (start : EvalState) (c : EvalCall) (s : EvalState) : Prop :=
  ∃ n f, ⟨f, c, s⟩ ∈ (history (fun _ _ => false) n root start).entries

/-- The spines accounted for by a call's input and heap contract. In particular every
    `resolveAliasChase` entry accounts for its current algorithm's parent spine. -/
def EntrySpine (c : EvalCall) (s : EvalState) (p : Option ScopeCtx) : Prop :=
  ∀ w, MInv w s → CallPreM w c → MChain w p

private theorem EntryWorlds.spine {w v entries} (he : EntryWorlds w entries v) {f c s}
    (hm : ⟨f, c, s⟩ ∈ entries) {p} (hp : EntrySpine c s p) : MChain v p := by
  induction he with
  | nil => cases hm
  | cons _ hs hc tail ih =>
    rcases List.mem_cons.1 hm with heq | hm
    · cases heq; exact (hp _ hs hc).mono tail.le
    · exact ih hm

/-- Under the body dialogue obligation, all observed spines share ONE map, simultaneously for
    every fuel. Two observations at different fuels both occur at their maximum fuel. Minting
    along that finite history makes the outer chain at a common index unique. -/
theorem observed_mintedChain (hbody : DialogueBodyMinted) {root w start} (hw : MInv w start)
    (hr : CallPreM w root) :
    ∃ outer, ∀ c s p, ObservedAt root start c s → EntrySpine c s p → MintedChain outer p := by
  classical
  let seen := fun id tail => ∃ c s p, ObservedAt root start c s ∧ EntrySpine c s p ∧ OccursOver id tail p
  have unique {id x y} (hx : seen id x) (hy : seen id y) : x = y := by
    obtain ⟨c, s, p, ⟨n, f, he⟩, hp, hx⟩ := hx
    obtain ⟨d, t, q, ⟨m, g, hd⟩, hq, hy⟩ := hy
    obtain ⟨_, h1⟩ := history_covers (Nat.le_max_left n m) root start _ he
    obtain ⟨_, h2⟩ := history_covers (Nat.le_max_right n m) root start _ hd
    obtain ⟨v, table, _⟩ := history_minted hbody (max n m) root w start hw hr
    have hpx := mintedChain_of_minted v (table.spine h1 hp)
    have hqy := mintedChain_of_minted v (table.spine h2 hq)
    exact (hpx.lookup hx).symm.trans (hqy.lookup hy)
  let outer := fun id => if h : ∃ tail, seen id tail then h.choose else []
  refine ⟨outer, fun c s p obs spine => MintedChain.of_lookup p (fun id tail occ => ?_)⟩
  have ht : seen id tail := ⟨c, s, p, obs, spine, occ⟩
  have hex : ∃ t, seen id t := ⟨tail, ht⟩
  exact (dite_eq_left hex).trans (unique hex.choose_spec ht)

/-- Public preparation supplies the initial call contract. For that root call, a single map
    covers the current alias spine at every nested chase entry at every fuel. A completed
    production root has a finite history with exactly its outcome and final state. -/
theorem public_chase_association (hbody : DialogueBodyMinted) (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result) (outer : Nat → List (Option Nat)),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      (ProductionCompletes (evalUnbounded root) EvalState.empty → ∃ n,
        (history (fun _ _ => false) n root EvalState.empty).answer =
          (evalUnbounded root).runState EvalState.empty) ∧
      ∀ fc pr a ctx keys last s,
        ObservedAt root EvalState.empty (.resolveAliasChase fc pr a ctx keys last) s → MintedChain outer a.parent := by
  rcases public_entry_minted program rows MintWorld.empty with ⟨err, he⟩ | ⟨root, k, hr, _, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  · obtain ⟨outer, allSpines⟩ := observed_mintedChain hbody minv_empty hr
    refine .inr ⟨root, k, outer, fun rec => he rec _, ?_, fun _ _ _ _ _ _ s obs => ?_⟩
    · intro hdone
      obtain ⟨n, hn, _⟩ := (production_completes_iff root EvalState.empty _).1 ⟨rfl, hdone⟩
      exact ⟨n, (BreakpointReplay.ordinary_history_answer n root _).trans hn⟩
    · exact allSpines _ s _ obs (fun _ _ hpre => MAlg.parent hpre.1)

/-- The algorithm actually supplied as the current alias-chase request, in any chase mode.
    All arguments and states are taken from the ordered history. -/
def ObservedChaseAlgorithm (root : EvalCall) (a : Algorithm) : Prop :=
  ∃ fc pr ctx keys last s, ObservedAt root EvalState.empty (.resolveAliasChase fc pr a ctx keys last) s

/-- For the same public run, comparing the current algorithm with earlier observed algorithms
    gives the same component membership test. Each equality uses the declaration and shape in
    the component before comparing activations. The printed key is outside this statement. -/
theorem public_chase_repeat (hbody : DialogueBodyMinted) (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ a (past : List Algorithm), ObservedChaseAlgorithm root a → (∀ b ∈ past, ObservedChaseAlgorithm root b) →
        (chainComponent a ∈ past.map chainComponent ↔ nearestComponent a ∈ past.map nearestComponent) := by
  rcases public_chase_association hbody program rows with err | ⟨root, k, outer, he, _, hchain⟩
  · exact .inl err
  · have hm {a} (h : ObservedChaseAlgorithm root a) : MintedChain outer a.parent := by
      obtain ⟨fc, pr, ctx, keys, last, s, h⟩ := h
      exact hchain fc pr a ctx keys last s h
    refine .inr ⟨root, k, he, fun a past ha hp => ?_⟩
    simp only [List.mem_map, chainComponent, nearestComponent, Prod.mk.injEq]
    constructor <;> rintro ⟨b, hb, hd, hs, hcmp⟩
    · exact ⟨b, hb, hd, hs, (activationChain_eq_iff_nearest outer (hm (hp b hb)) (hm ha) hs).1 hcmp⟩
    · exact ⟨b, hb, hd, hs, (activationChain_eq_iff_nearest outer (hm (hp b hb)) (hm ha) hs).2 hcmp⟩

/-! ### Intermediate requests during an invocation chase that reuses published identities -/

/-- One continuing runtime arm of the production invocation chase. The route test is required
    to succeed in its entry state, the binding cell must already hold a projected identity when
    consulted, and its projection must succeed (no reuse is judged since the owner decision of
    2026-12-12). All premises are observations of the evaluator. -/
inductive CachedHop (ctx : EvalCtx) (visited : List AliasChaseKey) :
    Algorithm → EvalState → Algorithm → EvalState → Prop where
  | next {parent opens props target id reference s u t addr cell found next}
      (fresh : visited.contains (aliasChaseKey (.alias parent opens props target id reference)) = false)
      (route : (aliasStepIsRuntime (.alias parent opens props target id reference) target ctx []).runState s =
        (.ok true, s))
      (binding : (aliasBindingCell (.alias parent opens props target id reference) target ctx).runState s =
        (.ok addr, u))
      (read : u.needs[addr]? = some cell) (published : cell.callable = .projected (.ok (some found)))
      (project : (projectNeedCallable addr).runState u = (.ok (some next), t)) :
      CachedHop ctx visited (.alias parent opens props target id reference) s next t

/-- Operational link to the real body, including its recursive request and visited list.
    For a completed production request, `production_unfolds` identifies this body with its run. -/
theorem CachedHop.unfold_chase {ctx visited a s next t} (hop : CachedHop ctx visited a s next t)
    (last : Option (Algorithm × PropDef)) :
    (EvalBody.resolveAliasChase evalUnbounded true true a ctx visited last).runState s =
      (resolveAliasChase true true next ctx (aliasChaseKey a :: visited) none).runState t := by
  cases hop with
  | next fresh route binding _ _ project =>
    simp only [EvalBody.resolveAliasChase, fresh, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, Bool.false_and, EvalM.bind_runState, aliasStructureContext]
    change (EvalRec.aliasStepIsRuntime evalUnbounded _ _ _ []).runState _ = _ at route
    rw [route]
    simp only [↓reduceIte, runtimeAliasStepWith, EvalM.bind_runState, binding]
    change (EvalRec.projectNeedCallable evalUnbounded _).runState _ = _ at project
    rw [project]
    rfl

/-- The next alias and the state at its recursive call are minted in an extension of the entry
    world. Its chain is recovered from the actual cell. No per-body or trace premise is needed. -/
theorem CachedHop.minted {ctx visited a s next t} {w : MintWorld}
    (hop : CachedHop ctx visited a s next t) (hs : MInv w s) (ha : MAlg w a) (hc : MCtx w ctx) :
    ∃ w', w.Le w' ∧ MInv w' t ∧ MAlg w' next := by
  cases hop with
  | next _ _ binding read published project =>
    obtain ⟨w', hle, hu, _⟩ := aliasBindingCell_msound ha ha.2.2.2 hc s hs
    rw [binding] at hu
    obtain ⟨_, ht, hn⟩ := projected_minted hu read published project
    exact ⟨w', hle, ht, hn⟩

/-- A finite prefix of those invocation-chase hops. The history contains the actual algorithms
    that passed the visit test, in order. The endpoint is the next recursive request. -/
inductive CachedChasePrefix (ctx : EvalCtx) : List AliasChaseKey → Algorithm → EvalState →
    List Algorithm → Algorithm → EvalState → Prop where
  | here {visited a s} : CachedChasePrefix ctx visited a s [] a s
  | step {visited a s next u past last t} : CachedHop ctx visited a s next u →
      CachedChasePrefix ctx (aliasChaseKey a :: visited) next u past last t →
      CachedChasePrefix ctx visited a s (a :: past) last t

/-- In a completed production chase the endpoint is the actual remaining calculation, with
    the whole prefix in its visited list and the state left by the last projection. -/
theorem CachedChasePrefix.production_run {ctx visited a s past last t}
    (path : CachedChasePrefix ctx visited a s past last t)
    (hdone : ProductionCompletes (resolveAliasChase true true a ctx visited none) s) :
    (resolveAliasChase true true a ctx visited none).runState s =
      (resolveAliasChase true true last ctx (past.reverse.map aliasChaseKey ++ visited) none).runState t := by
  induction path with
  | here => rfl
  | step hop _ ih =>
    have hstep := (production_unfolds _ _ hdone).symm.trans (hop.unfold_chase none)
    have htail := ih (fun he => hdone ((congrArg Prod.fst hstep).trans he))
    rw [List.reverse_cons, List.map_append, List.append_assoc]
    exact hstep.trans htail

/-- One association for every visited alias and the next request, even when earlier bindings
    have left the active scopes. The induction obtains each next world from the observed hop. -/
theorem CachedChasePrefix.common_world {ctx visited a s past last t} {w : MintWorld}
    (path : CachedChasePrefix ctx visited a s past last t) (hs : MInv w s) (ha : MAlg w a) (hc : MCtx w ctx) :
    ∃ final, w.Le final ∧ MInv final t ∧ MAlg final last ∧ ∀ b ∈ past, MAlg final b := by
  induction path generalizing w with
  | here => exact ⟨w, .refl _, hs, ha, by simp⟩
  | step hop _ ih =>
    obtain ⟨mid, hm, hu, hn⟩ := hop.minted hs ha hc
    obtain ⟨final, hf, ht, hl, hhist⟩ := ih hu hn (hc.mono hm)
    refine ⟨final, hm.trans hf, ht, hl, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha.mono (hm.trans hf)
    · exact hhist b hb

/-- At the endpoint the two component tests agree against the actual earlier aliases. Starting
    with an empty visited list makes these all prior hops of this invocation chase. -/
theorem cached_prefix_repeat {ctx a s past last t} {w : MintWorld}
    (path : CachedChasePrefix ctx [] a s past last t) (hs : MInv w s) (ha : MAlg w a) (hc : MCtx w ctx) :
    chainComponent last ∈ past.map chainComponent ↔ nearestComponent last ∈ past.map nearestComponent := by
  obtain ⟨_, _, _, hl, hhist⟩ := path.common_world hs ha hc
  exact mem_component_iff hl past hhist

/-- **THE CONTROL IS OUTSIDE EVERY WORLD.** No world mints both chains of
    `nearest_does_not_determine_chain`: activation 1 would sit over the outer chain `[some 0]` and
    over `[some 2]`. -/
theorem control_outside_every_world (w : MintWorld) :
    ¬ (MChain w (some (controlInner (controlOuter (some 0)) (some 1))) ∧
       MChain w (some (controlInner (controlOuter (some 2)) (some 1)))) := by
  rintro ⟨h₁, h₂⟩
  have l₁ : mintedLevel w (some (controlOuter (some 0))) (some 1) := h₁.2.2.2.2.2
  have l₂ : mintedLevel w (some (controlOuter (some 2))) (some 1) := h₂.2.2.2.2.2
  have e := (l₁ 1 rfl).2.trans (l₂ 1 rfl).2.symm
  simp [ScopeCtx.activationChain, controlOuter] at e

end KatLang.ActivationChainMinting
