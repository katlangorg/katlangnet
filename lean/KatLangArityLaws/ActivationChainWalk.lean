import KatLangArityLaws.ActivationChainDialogues
import KatLangArityLaws.ActivationChainWalkAttr

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: walking the actual body dialogues (ledger E-37, December 2026)

`ActivationChainDialogues` discharges fourteen of the 80 evaluator bodies by hand and leaves the other 66 in
`DialogueBodyMintedRest`. This module supplies a procedure that walks the actual witness of a body (the
dialogue `EvaluatorDialogue.evalStep_sequential` builds from its definition) against the minting contract, so
that the remaining bodies are proved request by request, every request and every intermediate state included.
`ActivationChainSpecs` and `ActivationChainBinder` add the contracts of the helpers the bodies call, the
`ActivationChainBodies*` modules prove the 66 bodies with it (one theorem `body_<constructor>_minted` each),
and `ActivationChainRest` assembles them (`dialogueBodyMintedRest_holds`).

* § 1 gives the contract of the intermediate values a body binds (`Minted` instances).
* § 2 restates the state operations of `EvalM` as world-indexed triples (`MSound`): reads, the inert
  writes, need-cell pushes and field writes. The two installers keep their own contracts
  (`ActivationChainMinting.enterAlgorithmBody_msound`, `wireSelectedBranchBody_msound`).
* § 3 is the procedure. `ms_tac` executes a recursion-free computation symbolically; `dm_tac` walks a
  dialogue: a recursive request is checked in the world of its entry state, every completed answer that
  satisfies its contract is accepted in every extension, and each bound value carries the contract of its
  type (`Minted`). Leaves are closed by a head-indexed backward search (`mint_lemmas`), forward facts
  (`mint_fwd`) and the destructuring of constructed values. Case splits follow the evaluator's own matches: a
  match stuck at a variable is split on it (on the major premise of the recursor the match stops at, when
  there is one), and a match whose discriminants already select an alternative is opened by `dm_norm'`, which
  keeps a match folded only while it is stuck at its own discriminants. The procedure builds an ordinary proof
  term: every fact it uses is a kernel-checked lemma.
* The options `dm.profile`, `dm.trace` (diagnosis only) and `dm.eqRounds` are declared in
  `ActivationChainWalkAttr`.
-/

namespace KatLang.ActivationChainWalk

/-! ## 1. The contract of intermediate values -/

section Values

/-- A value that holds no scope level. -/
abbrev trivialMinted (α : Type) : Minted α := ⟨fun _ _ => True, fun _ _ h => h⟩

instance instMintedParamAct : Minted ParameterActivation := trivialMinted _
instance instMintedNeedState : Minted NeedState := trivialMinted _
instance instMintedBindState : Minted NeedBindState := trivialMinted _
instance instMintedNeedPattern : Minted NeedPattern := trivialMinted _
instance instMintedRequest : Minted ZeroArgPropertyRequest := trivialMinted _
instance instMintedPlanRoute : Minted PlanRoute := trivialMinted _
instance instMintedError : Minted Error := trivialMinted _
instance instMintedInt : Minted Int := trivialMinted _
instance instMintedRole : Minted NeedInvocationRole := trivialMinted _

/-- A loop step's carried value. -/
instance instMintedForIn {α : Type} [Minted α] : Minted (ForInStep α) :=
  ⟨fun w s => match s with | .done b => minted w b | .yield b => minted w b,
   fun h s hs => by cases s <;> exact Minted.mono h _ hs⟩

/-- The form of a written invocation: a dot form's receiver and fallback. -/
instance instMintedCallForm : Minted NeedPlan.CallForm :=
  ⟨fun w f => match f with | .call => True | .dot r _ fb => minted w r ∧ minted w fb,
   fun h f hf => by
    cases f with
    | call => trivial
    | dot r _ fb => exact ⟨Minted.mono h r hf.1, Minted.mono h fb hf.2⟩⟩

/-- A written invocation's shape: its callee, arguments, caller and form. -/
instance instMintedCallShape : Minted NeedPlan.CallShape :=
  ⟨fun w s => minted w s.callee ∧ minted w s.args ∧ minted w s.caller ∧ minted w s.form,
   fun h _ hs => ⟨Minted.mono h _ hs.1, Minted.mono h _ hs.2.1, Minted.mono h _ hs.2.2.1, Minted.mono h _ hs.2.2.2⟩⟩

/-- A choice between two values: the value it holds. -/
instance instMintedSum {α β : Type} [Minted α] [Minted β] : Minted (α ⊕ β) :=
  ⟨fun w x => match x with | .inl a => minted w a | .inr b => minted w b,
   fun h x hx => by cases x <;> exact Minted.mono h _ hx⟩

/-- A runtime chase step: the identity it continues with. -/
instance instMintedRuntimeStep : Minted RuntimeAliasStep :=
  ⟨fun w r => match r with | .terminal => True | .continue a => minted w a,
   fun h r hr => by
    cases r
    · trivial
    · exact Minted.mono h _ hr⟩

/-- A dot selection: the member it selected, with the algorithm that declares it. A miss holds no scope. -/
def mintedDotSel (w : MintWorld) : DotSelection → Prop
  | .member targetAlg p _ => minted w targetAlg ∧ minted w p
  | .miss _ => True

instance instMintedDotSel : Minted DotSelection :=
  ⟨mintedDotSel, fun h x hx => by
    cases x with
    | member a p _ => exact ⟨Minted.mono h a hx.1, Minted.mono h p hx.2⟩
    | miss => trivial⟩

end Values

/-! ## 2. The state operations as world-indexed triples -/

section Triples
variable {α β : Type} {w : MintWorld}

/-- The state invariant's cell half, which every extension keeps for an EARLIER state. -/
def CellsMinted (w : MintWorld) (s : EvalState) : Prop :=
  ∀ (a : Nat) (c : NeedCell), s.needs[a]? = some c → minted w c

theorem CellsMinted.mono {w v : MintWorld} (h : w.Le v) {s : EvalState} (hc : CellsMinted w s) : CellsMinted v s :=
  fun a c hac => Minted.mono h c (hc a c hac)

theorem MInv.cellsMinted {s : EvalState} (h : MInv w s) : CellsMinted w s := h.cells

/-- A state with the same heap and activations. -/
theorem MInv.of_fields {s t : EvalState} (h : MInv w s) (hn : t.needs = s.needs)
    (ha : t.lexicalActivations = s.lexicalActivations) : MInv w t :=
  ⟨by rw [ha]; exact h.bound, fun i c hc => h.cells i c (by rw [← hn]; exact hc)⟩

/-- A cell pushed onto the heap. -/
theorem MInv.push {s : EvalState} (h : MInv w s) {c : NeedCell} (hc : minted w c) :
    MInv w { s with needs := s.needs.push c } :=
  minv_pushCell h hc

/-- A field write of one cell that keeps every cell minted. -/
theorem MInv.modify {s : EvalState} (h : MInv w s) (a : Nat) {g : NeedCell → NeedCell}
    (hg : ∀ c, minted w c → minted w (g c)) : MInv w { s with needs := s.needs.modify a g } := by
  refine ⟨h.bound, fun i c hc => ?_⟩
  change (s.needs.modify a g)[i]? = some c at hc
  rw [Array.getElem?_modify] at hc
  split at hc
  · cases hs : s.needs[i]? with
    | none => rw [hs] at hc; cases hc
    | some c0 => rw [hs] at hc; cases hc; exact hg c0 (h.cells i c0 hs)
  · exact h.cells i c hc

theorem MSound.get' : MSound w (get : EvalM EvalState) (fun v x => MInv v x) :=
  fun s hs => ⟨w, .refl _, hs, fun x hx => by cases hx; exact hs⟩

theorem MSound.getThe' : MSound w (getThe EvalState : EvalM EvalState) (fun v x => MInv v x) :=
  fun s hs => ⟨w, .refl _, hs, fun x hx => by cases hx; exact hs⟩

theorem MSound.set' {t : EvalState} {Q : MintWorld → PUnit → Prop} (ht : MInv w t) (hq : Q w ⟨⟩) :
    MSound w (set t : EvalM PUnit) Q :=
  fun _ _ => ⟨w, .refl _, ht, fun x hx => by cases hx; exact hq⟩

theorem MSound.modify' {f : EvalState → EvalState} {Q : MintWorld → PUnit → Prop}
    (hf : ∀ s, MInv w s → MInv w (f s)) (hq : Q w ⟨⟩) : MSound w (modify f : EvalM PUnit) Q :=
  fun s hs => ⟨w, .refl _, hf s hs, fun x hx => by cases hx; exact hq⟩

theorem MSound.modifyGet' {f : EvalState → α × EvalState} {Q : MintWorld → α → Prop}
    (hf : ∀ s, MInv w s → MInv w (f s).2 ∧ Q w (f s).1) : MSound w (modifyGet f : EvalM α) Q := by
  intro s hs
  obtain ⟨h1, h2⟩ := hf s hs
  refine ⟨w, .refl _, ?_, fun x hx => ?_⟩
  · change MInv w (match f s with | (a, next) => ((EvalOutcome.ok a : EvalOutcome α), next)).2
    revert h1; cases f s; exact id
  · change (match f s with | (a, next) => ((EvalOutcome.ok a : EvalOutcome α), next)).1 = .ok x at hx
    revert h2 hx; cases f s; intro h2 hx; cases hx; exact h2

theorem MSound.throw' {Q : MintWorld → α → Prop} (e : Error) : MSound w (throw e : EvalM α) Q :=
  fun _ hs => ⟨w, .refl _, hs, fun _ h => by cases h⟩

theorem MSound.throwThe' {Q : MintWorld → α → Prop} (e : Error) : MSound w (throwThe Error e : EvalM α) Q :=
  fun _ hs => ⟨w, .refl _, hs, fun _ h => by cases h⟩

theorem MSound.lift' {Q : MintWorld → α → Prop} (o : Except Error α) (hq : ∀ x, o = .ok x → Q w x) :
    MSound w (monadLift o : EvalM α) Q := by
  intro s hs
  refine ⟨w, .refl _, hs, fun x hx => ?_⟩
  change EvalOutcome.ofExcept o = .ok x at hx
  cases o with
  | ok y => cases hx; exact hq _ rfl
  | error e => cases hx

theorem MSound.pure_bind' {a : α} {f : α → EvalM β} {Q : MintWorld → β → Prop} (h : MSound w (f a) Q) :
    MSound w (pure a >>= f) Q := h

theorem MSound.bind_assoc' {m : EvalM α} {f : α → EvalM β} {g : β → EvalM γ} {Q : MintWorld → γ → Prop}
    (h : MSound w (m >>= fun a => f a >>= g) Q) : MSound w ((m >>= f) >>= g) Q := by
  rw [EvalM.bind_assoc]; exact h

theorem MSound.map' {f : α → β} {m : EvalM α} {R : MintWorld → α → Prop} {Q : MintWorld → β → Prop}
    (hm : MSound w m R) (hq : ∀ v x, w.Le v → R v x → Q v (f x)) : MSound w (f <$> m) Q :=
  MSound.bind hm (fun v x hle hr => MSound.pure _ (hq v x hle hr))

theorem MSound.attempt' {m : EvalM α} {R : MintWorld → α → Prop} {Q : MintWorld → Except Error α → Prop}
    (hm : MSound w m R) (hq : ∀ v (o : Except Error α), w.Le v → (∀ x, o = .ok x → R v x) → Q v o) :
    MSound w (evalAttempt m) Q := by
  intro s hs
  obtain ⟨v, hle, hv, hr⟩ := hm s hs
  refine ⟨v, hle, ?_, fun o ho => ?_⟩
  · change MInv v (match m.runState s with
      | (.ok value, next) => ((EvalOutcome.ok (Except.ok value) : EvalOutcome (Except Error α)), next)
      | (.error err, next) => (.ok (.error err), next)
      | (.incomplete, next) => (.incomplete, next)).2
    revert hv; cases m.runState s with | mk out t => cases out <;> exact id
  · change (match m.runState s with
      | (.ok value, next) => ((EvalOutcome.ok (Except.ok value) : EvalOutcome (Except Error α)), next)
      | (.error err, next) => (.ok (.error err), next)
      | (.incomplete, next) => (.incomplete, next)).1 = .ok o at ho
    revert hr ho; cases m.runState s with
    | mk out t =>
      cases out with
      | ok y => intro hr ho; cases ho; exact hq v _ hle (fun x hx => by cases hx; exact hr y rfl)
      | error e => intro _ ho; cases ho; exact hq v _ hle (fun x hx => by cases hx)
      | incomplete => intro _ ho; cases ho

theorem MSound.tryCatch' {m : EvalM α} {h : Error → EvalM α} {Q : MintWorld → α → Prop}
    (hm : MSound w m Q) (hh : ∀ v e, w.Le v → MSound v (h e) Q) : MSound w (tryCatch m h) Q := by
  intro s hs
  obtain ⟨v, hle, hv, hr⟩ := hm s hs
  change ∃ w', w.Le w' ∧ MInv w' (match m.runState s with
      | (.error err, next) => (h err).runState next
      | (.ok a, next) => (.ok a, next)
      | (.incomplete, next) => (.incomplete, next)).2 ∧ ∀ x, (match m.runState s with
      | (.error err, next) => (h err).runState next
      | (.ok a, next) => (.ok a, next)
      | (.incomplete, next) => (.incomplete, next)).1 = .ok x → Q w' x
  revert hv hr; cases m.runState s with
  | mk out t =>
    cases out with
    | ok y => intro hv hr; exact ⟨v, hle, hv, fun x hx => by cases hx; exact hr y rfl⟩
    | error e =>
      intro hv _
      obtain ⟨u, hle', hu, hq⟩ := hh v e hle t hv
      exact ⟨u, hle.trans hle', hu, hq⟩
    | incomplete => intro hv _; exact ⟨v, hle, hv, fun x hx => by cases hx⟩

theorem MSound.tryCatchThe' {m : EvalM α} {h : Error → EvalM α} {Q : MintWorld → α → Prop}
    (hm : MSound w m Q) (hh : ∀ v e, w.Le v → MSound v (h e) Q) : MSound w (tryCatchThe Error m h) Q :=
  MSound.tryCatch' hm hh

/-- A step that keeps the heap and the activations keeps the world. -/
theorem MSound.inert' {m : EvalM α} (hk : HeapInsertionProbeSettles.Inert m) {Q : MintWorld → α → Prop}
    (hq : ∀ s x, MInv w s → (m.runState s).1 = .ok x → Q w x) : MSound w m Q := by
  intro s hs
  obtain ⟨v, hle, hv, hw⟩ := inert_msound hk w s hs
  exact ⟨v, hle, hv, fun x hx => by have e := hw x hx; subst e; exact hq s x hs hx⟩

/-- A conditional computation. -/
theorem MSound.ite' {p : Prop} [Decidable p] {x y : EvalM α} {Q : MintWorld → α → Prop}
    (h1 : p → MSound w x Q) (h2 : ¬ p → MSound w y Q) : MSound w (if p then x else y) Q := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact h1 h
  · simp only [h, ↓reduceIte]; exact h2 h

theorem MSound.dite' {p : Prop} [Decidable p] {x : p → EvalM α} {y : ¬ p → EvalM α} {Q : MintWorld → α → Prop}
    (h1 : ∀ h, MSound w (x h) Q) (h2 : ∀ h, MSound w (y h) Q) : MSound w (if h : p then x h else y h) Q := by
  by_cases h : p
  · simp only [h, ↓reduceDIte]; exact h1 h
  · simp only [h, ↓reduceDIte]; exact h2 h

end Triples

/-! ## 3. The procedure -/

section Transport
variable {w v : MintWorld}

/-- World transport of each fact form the procedure keeps. Every lemma takes the extension first. -/
theorem minted_wmono {α : Type} [Minted α] (h : w.Le v) {x : α} (hx : minted w x) : minted v x :=
  Minted.mono h x hx
theorem deepExpr_wmono (h : w.Le v) {e : Expr} (he : deepExpr (mintedLevel w) e) : deepExpr (mintedLevel v) e :=
  deepExpr_mono (fun _ _ => mintedLevel_mono h) e he
theorem aliasRow_wmono (h : w.Le v) {id : Option PropertyIdentity} {r : Bool} {e : Expr}
    (he : AliasDomain.row id r (deepExpr (mintedLevel w) e)) :
    AliasDomain.row id r (deepExpr (mintedLevel v) e) :=
  AliasDomain.row_mono he (deepExpr_wmono h)
theorem deepExprs_wmono (h : w.Le v) {e : List Expr} (he : deepExprs (mintedLevel w) e) :
    deepExprs (mintedLevel v) e :=
  deepExprs_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepOptExprs_wmono (h : w.Le v) {e : Option (List Expr)} (he : deepOptExprs (mintedLevel w) e) :
    deepOptExprs (mintedLevel v) e :=
  deepOptExprs_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepLinks_wmono (h : w.Le v) {e : List ComparisonLink} (he : deepLinks (mintedLevel w) e) :
    deepLinks (mintedLevel v) e :=
  deepLinks_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepProp_wmono (h : w.Le v) {e : PropDef} (he : deepProp (mintedLevel w) e) : deepProp (mintedLevel v) e :=
  deepProp_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepProps_wmono (h : w.Le v) {e : List PropDef} (he : deepProps (mintedLevel w) e) :
    deepProps (mintedLevel v) e :=
  deepProps_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepBranch_wmono (h : w.Le v) {e : CondBranch} (he : deepBranch (mintedLevel w) e) :
    deepBranch (mintedLevel v) e :=
  deepBranch_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepBranches_wmono (h : w.Le v) {e : List CondBranch} (he : deepBranches (mintedLevel w) e) :
    deepBranches (mintedLevel v) e :=
  deepBranches_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepAlg_wmono (h : w.Le v) {e : Algorithm} (he : deepAlg (mintedLevel w) e) : deepAlg (mintedLevel v) e :=
  deepAlg_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepScope_wmono (h : w.Le v) {e : ScopeCtx} (he : deepScope (mintedLevel w) e) : deepScope (mintedLevel v) e :=
  deepScope_mono (fun _ _ => mintedLevel_mono h) e he
theorem deepOptScope_wmono (h : w.Le v) {e : Option ScopeCtx} (he : deepOptScope (mintedLevel w) e) :
    deepOptScope (mintedLevel v) e :=
  deepOptScope_mono (fun _ _ => mintedLevel_mono h) e he
theorem mctx_wmono (h : w.Le v) {c : EvalCtx} (hc : MCtx w c) : MCtx v c := hc.mono h
theorem mshape_wmono (h : w.Le v) {c : NeedPlan.CallShape} (hc : MShape w c) : MShape v c := hc.mono h
theorem level_wmono (h : w.Le v) {p : Option ScopeCtx} {a : Option Nat} (hc : mintedLevel w p a) : mintedLevel v p a :=
  mintedLevel_mono h hc
theorem le_wmono {u : MintWorld} (h : w.Le v) (hu : u.Le w) : u.Le v := hu.trans h
theorem cells_wmono (h : w.Le v) {s : EvalState} (hc : CellsMinted w s) : CellsMinted v s := hc.mono h
theorem minv_wmono (h : w.Le v) {s : EvalState} (hc : MInv w s) : CellsMinted v s := CellsMinted.mono h hc.cells

/-- The destructuring of a constructed value's contract. -/
theorem minted_some {α : Type} [Minted α] {x : α} (h : minted w (some x)) : minted w x := h x rfl
theorem minted_ok {α : Type} [Minted α] {x : α} (h : minted w (Except.ok x : Except Error α)) : minted w x := h x rfl
theorem minted_cons_head {α : Type} [Minted α] {x : α} {xs : List α} (h : minted w (x :: xs)) : minted w x :=
  h x List.mem_cons_self
theorem minted_cons_tail {α : Type} [Minted α] {x : α} {xs : List α} (h : minted w (x :: xs)) : minted w xs :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem minted_of_mem {α : Type} [Minted α] {x : α} {xs : List α} (h : minted w xs) (hx : x ∈ xs) : minted w x :=
  h x hx

/-- The contract of a constructed option, list, pair or outcome from that of its parts. -/
theorem minted_none_intro {α : Type} [Minted α] : minted w (none : Option α) := fun _ h => nomatch h
theorem minted_some_intro {α : Type} [Minted α] {x : α} (h : minted w x) : minted w (some x) :=
  fun _ e => by cases e; exact h
theorem minted_ok_intro {α : Type} [Minted α] {x : α} (h : minted w x) : minted w (Except.ok x : Except Error α) :=
  fun _ e => by cases e; exact h
theorem minted_error_intro {α : Type} [Minted α] (e : Error) : minted w (Except.error e : Except Error α) :=
  fun _ h => nomatch h
theorem minted_nil_intro {α : Type} [Minted α] : minted w ([] : List α) := fun _ h => nomatch h
theorem minted_cons_intro {α : Type} [Minted α] {x : α} {xs : List α} (hx : minted w x) (hxs : minted w xs) :
    minted w (x :: xs) := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hxs y hy
theorem minted_pair_intro {α β : Type} [Minted α] [Minted β] {a : α} {b : β} (ha : minted w a) (hb : minted w b) :
    minted w (a, b) := ⟨ha, hb⟩
theorem minted_inl_intro {α β : Type} [Minted α] [Minted β] {a : α} (h : minted w a) :
    minted w (Sum.inl a : α ⊕ β) := h
theorem minted_inr_intro {α β : Type} [Minted α] [Minted β] {b : β} (h : minted w b) :
    minted w (Sum.inr b : α ⊕ β) := h

/-- The cells of a described state are minted. -/
theorem CellsMinted.cell {s : EvalState} (h : CellsMinted w s) {a : Nat} {c : NeedCell} (hc : s.needs[a]? = some c) :
    minted w c := h a c hc
theorem MInv.cell {s : EvalState} (h : MInv w s) {a : Nat} {c : NeedCell} (hc : s.needs[a]? = some c) :
    minted w c := h.cells a c hc

end Transport

attribute [mint_fwd] CellsMinted.cell MInv.cell
attribute [mint_lemmas] MintWorld.Le.refl minted_none_intro minted_some_intro minted_ok_intro minted_error_intro minted_nil_intro
  minted_cons_intro minted_pair_intro minted_inl_intro minted_inr_intro

section Meta
open Lean Meta Elab Tactic

/-- The world-transport lemma of a fact, by the head of its statement. Every lemma takes the extension first. -/
def transportFor (n : Name) : Option Name :=
  if n == ``Minted.minted then some ``minted_wmono
  else if n == ``MExpr || n == ``deepExpr then some ``deepExpr_wmono
  else if n == ``AliasDomain.row then some ``aliasRow_wmono
  else if n == ``MExprs || n == ``deepExprs then some ``deepExprs_wmono
  else if n == ``deepOptExprs then some ``deepOptExprs_wmono
  else if n == ``deepLinks then some ``deepLinks_wmono
  else if n == ``deepProp then some ``deepProp_wmono
  else if n == ``MProps || n == ``deepProps then some ``deepProps_wmono
  else if n == ``deepBranch then some ``deepBranch_wmono
  else if n == ``MBranches || n == ``deepBranches then some ``deepBranches_wmono
  else if n == ``MAlg || n == ``deepAlg then some ``deepAlg_wmono
  else if n == ``MScope || n == ``deepScope then some ``deepScope_wmono
  else if n == ``MChain || n == ``deepOptScope then some ``deepOptScope_wmono
  else if n == ``MCtx then some ``mctx_wmono
  else if n == ``MShape then some ``mshape_wmono
  else if n == ``mintedLevel then some ``level_wmono
  else if n == ``MintWorld.Le then some ``le_wmono
  else if n == ``CellsMinted then some ``cells_wmono
  else if n == ``MInv then some ``minv_wmono
  else none

/-- Move every fact about world `w` to world `v` along `hle : w.Le v`. A fact no lemma transports is kept. -/
def dmTransport (g : MVarId) (w hle : Lean.Expr) : MetaM MVarId := g.withContext do
  let mut g := g
  let mut clears : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if d.toExpr == hle || d.toExpr == w then continue
    let t ← instantiateMVars d.type
    unless t.containsFVar w.fvarId! do continue
    let some n := t.headBeta.getAppFn.constName? | continue
    let some L := transportFor n | continue
    let saved ← saveState
    let ok ← try
        let pf ← mkAppM L #[hle, d.toExpr]
        let pty ← instantiateMVars (← inferType pf)
        if pty.containsFVar w.fvarId! || pty.hasExprMVar then pure none else pure (some (pf, pty))
      catch _ => pure none
    match ok with
    | some (pf, pty) =>
      let (_, g') ← (← g.assert d.userName pty pf).intro1P
      g := g'
      clears := clears.push d.fvarId
    | none => restoreState saved
  g.tryClearMany clears

/-- Heads whose applications to a constructed subject unfold to the facts about its parts. -/
def destructHeads : List Name := [``deepExpr, ``deepExprs, ``deepOptExprs, ``deepLinks, ``deepProp, ``deepProps,
  ``deepBranch, ``deepBranches, ``deepAlg, ``deepScope, ``deepOptScope, ``CallPreM, ``CallPostM, ``Minted.minted,
  ``MCtx, ``MShape, ``mintedSusp, ``mintedCallable, ``mintedPlan, ``mintedSuffix, ``mintedBound, ``mintedSpread,
  ``mintedOrigin, ``mintedChaseEnd, ``mintedTerminal, ``mintedDotSel]

/-- The subject of a fact: its last argument. -/
def factSubject? (t : Lean.Expr) : Option Lean.Expr :=
  if t.getAppNumArgs > 0 then some t.appArg! else none

/-- One normalization of a fact: its parts (a conjunction), nothing (`True`), or itself. -/
def factUnfold (t : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let t := t.headBeta
  if t.isAppOfArity ``And 2 || t.isConstOf ``True then return none
  let ti ← withTransparency .instances (whnf t)
  if ti.isAppOfArity ``And 2 || ti.isConstOf ``True then return some ti
  let some n := t.getAppFn.constName? | return none
  if n == ``CallPreM || n == ``CallPostM then
    -- the contract of the request's own constructor, one unfolding deep
    unless t.getAppNumArgs ≥ 2 do return none
    unless ← isConstructorApp (← whnfR (t.getArg! 1)) do return none
    let some t1 ← unfoldDefinition? t | return none
    let t1 ← whnfCore t1
    if t1 != t then return some t1
    return none
  unless destructHeads.contains n || (ti.getAppFn.constName?.map destructHeads.contains |>.getD false) do return none
  let some subj := factSubject? ti | return none
  let subj ← whnfR subj
  unless ← isConstructorApp subj do return none
  -- one unfolding of the contract at the constructor: its parts, or the contract of its one part
  if let some t1 ← unfoldDefinition? ti then
    let t1 ← whnfCore t1
    if t1.isAppOfArity ``And 2 || t1.isConstOf ``True then return some t1
    if !t1.isForall && t1 != ti && !(t1.find? (fun e => e.isConstOf ``Eq.mpr || e.isConstOf ``cast)).isSome then
      if (← isProp t1) then return some t1
  let td ← whnfD ti
  if td.isAppOfArity ``And 2 || td.isConstOf ``True then return some td
  return none

/-- How one hypothesis is destructured: cleared (`True`), replaced by the facts of its parts (a constructed
    option, list cell or outcome), or replaced by its unfolding (a conjunction is then split). -/
inductive DStep where
  | clear
  | parts
  | unfold (t : Lean.Expr)

def dmDestructStep (d : LocalDecl) : MetaM (Option DStep) := do
  let t ← instantiateMVars d.type
  unless ← isProp t do return none
  let t := t.headBeta
  if t.isConstOf ``True then return some .clear
  if t.isAppOfArity ``And 2 then return some (.unfold t)
  if t.isAppOfArity ``Minted.minted 4 then
    let subj ← whnfR t.appArg!
    if subj.isAppOf ``Option.some || subj.isAppOf ``Except.ok || subj.isAppOf ``List.cons then return some .parts
  if let some t' ← factUnfold t then return some (.unfold t')
  return none

/-- Destructure every hypothesis that is a conjunction, or that states a contract of a constructed value. A
    hypothesis found atomic is not examined again. -/
partial def dmDestruct (g : MVarId) (fuel : Nat := 400) : MetaM MVarId := do
  let mut g := g
  let mut checked : Std.HashSet FVarId := {}
  for _ in [0:fuel] do
    let (found, ch) ← g.withContext do
      let mut ch := checked
      for d in (← getLCtx) do
        if d.isImplementationDetail || ch.contains d.fvarId then continue
        match ← dmDestructStep d with
        | some st => return (some (d.fvarId, st), ch)
        | none => ch := ch.insert d.fvarId
      return (none, ch)
    checked := ch
    match found with
    | none => return g
    | some (fv, .clear) => g ← g.tryClear fv; checked := checked.insert fv
    | some (fv, .parts) =>
      g ← g.withContext do
        let d ← fv.getDecl
        let mut g := g
        for L in [``minted_some, ``minted_ok, ``minted_cons_head, ``minted_cons_tail] do
          try
            let pf ← mkAppM L #[d.toExpr]
            let pty ← instantiateMVars (← inferType pf)
            unless pty.hasExprMVar do
              let (_, g2) ← (← g.assert d.userName pty pf).intro1P
              g := g2
          catch _ => pure ()
        g.tryClear fv
      checked := checked.insert fv
    | some (fv, .unfold t') =>
      g ← g.replaceLocalDeclDefEq fv t'
      if t'.isConstOf ``True then
        g ← g.tryClear fv
        checked := checked.insert fv
      else if t'.isAppOfArity ``And 2 then
        let subs ← g.cases fv
        match subs.toList with
        | [s] => g := s.mvarId
        | _ => return g
  return g

/-- Beta and projection reduction of every hypothesis. -/
def dmCleanHyps (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    let t' ← Meta.transform t (post := fun e => do
      let e' := e.headBeta
      if let .proj _ _ _ := e' then
        return .done ((← whnfCore e'))
      if let some fn := e'.getAppFn.constName? then
        if let some info ← getProjectionFnInfo? fn then
          -- a structure field of a constructed value; class methods stay folded
          if !info.fromClass && e'.getAppNumArgs > info.numParams then
            if ← isConstructorApp (← whnfR (e'.getArg! info.numParams)) then
              let r ← withTransparency .instances (unfoldDefinition? e')
              if let some r := r then
                let r ← whnfCore r
                if !(r.isAppOf fn) && !(r.isProj) then return .done r
      return .done e')
    if t' != t then g ← g.replaceLocalDeclDefEq d.fvarId t'
  return g

/-- The index of a fact: the head of its reducible normal form, and the head of an equation's left side. -/
def factKey (t : Lean.Expr) : MetaM (Option Name × Option Name) := do
  let t ← withTransparency .instances (whnf t.headBeta)
  if let some (_, l, _) := t.eq? then return (some ``Eq, (← whnfR l).getAppFn.constName?)
  return (t.getAppFn.constName?, none)

def keyMatches (pat hyp : Option Name × Option Name) : Bool :=
  match pat.1 with
  | none => true
  | some n => hyp.1 == some n && (pat.2.isNone || hyp.2 == pat.2)

/-- Forward saturation with the `mint_fwd` lemmas (one round). Reports whether a fact was added. -/
def dmForward (g : MVarId) (derived : Array Lean.Expr := #[]) : MetaM (MVarId × Bool × Array Lean.Expr) := do
  let lemmas ← Lean.labelled `mint_fwd
  g.withContext do
    let mut g := g
    let mut added := false
    let hyps := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
    let mut hkeys : Array (Option Name × Option Name) := #[]
    for d in hyps do
      hkeys := hkeys.push (← (do if ← isProp d.type then factKey (← instantiateMVars d.type) else pure (none, none)))
    let mut known : Array Lean.Expr := hyps.map (·.type) ++ derived
    let mut derived := derived
    for L in lemmas do
      let c ← mkConstWithFreshMVarLevels L
      let (args, binfos, _) ← forallMetaTelescope (← inferType c)
      let explicit := (List.range args.size).filter (fun i => binfos[i]! == .default)
      let mut pkeys : Array (Option Name × Option Name) := #[]
      for i in [0:args.size] do
        pkeys := pkeys.push (← (do if binfos[i]! == .default then factKey (← inferType args[i]!) else pure (none, none)))
      let rec search (todo : List Nat) : MetaM (List Lean.Expr) := do
        match todo with
        | [] =>
          for j in [0:args.size] do
            if binfos[j]! == .instImplicit then
              let a ← instantiateMVars args[j]!
              if a.isMVar then
                match ← trySynthInstance (← inferType a) with
                | .some inst => discard <| isDefEq a inst
                | _ => pure ()
          let pf ← instantiateMVars (mkAppN c args)
          if pf.hasExprMVar then return [] else return [pf]
        | i :: rest =>
          let mut out := []
          for k in [0:hyps.size] do
            unless keyMatches pkeys[i]! hkeys[k]! do continue
            let d := hyps[k]!
            let saved ← saveState
            if ← withTransparency .instances (isDefEq (← inferType args[i]!) d.type) then
              if ← isDefEq args[i]! d.toExpr then
                out := out ++ (← search rest)
            restoreState saved
            if out.length > 8 then break
          return out
      for pf in ← search explicit do
        let ty := (← instantiateMVars (← inferType pf)).headBeta
        let dup ← known.anyM (fun k => withTransparency .instances (isDefEq k ty))
        unless dup do
          let (_, g') ← (← g.assert `fwd ty pf).intro1P
          g := g'
          known := known.push ty
          derived := derived.push ty
          added := true
    return (g, added, derived)

/-- A discriminant equation `t = C xs` rewrites the facts stated of `t` to facts of `C xs`; the rewritten fact
    replaces the original. Reports whether a fact was rewritten. -/
def dmRewriteEqs (g : MVarId) : MetaM (MVarId × Bool) := g.withContext do
  let mut g := g
  let mut changed := false
  let lctx ← getLCtx
  for e in lctx do
    if e.isImplementationDetail then continue
    let et ← instantiateMVars e.type
    let some (_, lhs, rhs) := et.eq? | continue
    if lhs.isFVar then continue
    unless ← isConstructorApp (← whnfR rhs) do continue
    for d in lctx do
      if d.isImplementationDetail || d.fvarId == e.fvarId then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if t.eq?.isSome then continue
      let abst ← kabstract t lhs
      unless abst.hasLooseBVars do continue
      let t' := abst.instantiate1 rhs
      let motive := Lean.mkLambda `x .default (← inferType lhs) abst
      unless ← isTypeCorrect motive do continue
      let pf ← mkEqNDRec motive d.toExpr e.toExpr
      let (_, g') ← (← g.assert d.userName t' pf).intro1P
      g ← g'.tryClear d.fvarId
      changed := true
  return (g, changed)

/-- A leaf's target rewritten along the discriminant equations `t = C xs` in context, so its contract reads
    the constructed value the hypotheses were rewritten to. -/
def dmRewriteGoalEqs (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for e in ← getLCtx do
    if e.isImplementationDetail then continue
    let et ← instantiateMVars e.type
    let some (_, lhs, rhs) := et.eq? | continue
    if lhs.isFVar then continue
    unless ← isConstructorApp (← whnfR rhs) do continue
    let t ← instantiateMVars (← g.getType)
    let abst ← kabstract t lhs
    unless abst.hasLooseBVars do continue
    let motive := Lean.mkLambda `x .default (← inferType lhs) abst
    unless ← isTypeCorrect motive do continue
    let t' := abst.instantiate1 rhs
    let pf ← mkCongrArg motive e.toExpr
    g ← g.replaceTargetEq t' pf
  return g

/-- The subject head of a proposition: the head constant of its last argument (after instance unfolding). -/
def mintSubjectHead (t : Lean.Expr) : MetaM (Option Name) := do
  let t := t.headBeta
  if t.isForall then return none
  let some s := factSubject? t | return none
  return (← whnfR s).getAppFn.constName?

/-- The `mint_lemmas` with their subject heads. -/
def mintLemmaTable : MetaM (Array (Name × Option Name)) := do
  let env ← getEnv
  (← Lean.labelled `mint_lemmas).mapM fun L => do
    match env.find? L with
    | some info => return (L, ← forallTelescope info.type fun _ concl => mintSubjectHead concl)
    | none => return (L, none)

/-- A membership `x ∈ xs` in a list some hypothesis states minted makes the element minted. -/
def dmMemberFacts (g : MVarId) (fv : FVarId) : MetaM MVarId := g.withContext do
  let fvTy ← instantiateMVars (← fv.getType)
  unless fvTy.isAppOfArity ``Membership.mem 5 do return g
  let lst := fvTy.getArg! 3
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Minted.minted 4 && t.appArg! == lst do continue
    try
      let pf ← mkAppM ``minted_of_mem #[d.toExpr, mkFVar fv]
      let pty ← instantiateMVars (← inferType pf)
      let (_, g2) ← (← g.assert `memfact pty pf).intro1P
      g := g2
    catch _ => pure ()
  return g

/-- Head-indexed backward search over hypotheses, `mint_lemmas`, conjunctions, binders, equations and the
    unfolding of a constructed subject, with backtracking, to depth `d`. -/
partial def mintSolve (lemmas : Array (Name × Option Name)) (d : Nat) (g : MVarId) : MetaM Bool := g.withContext do
  if ← g.isAssigned then return true
  let ty := (← instantiateMVars (← g.getType)).headBeta
  if ty.isConstOf ``True then g.assign (mkConst ``True.intro); return true
  -- a hypothesis
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let saved ← saveState
    if ← withTransparency .instances (isDefEq decl.type ty) then
      g.assign decl.toExpr
      return true
    restoreState saved
  if d == 0 then return false
  if let some _ := ty.eq? then
    if ty.hasExprMVar then
      let saved ← saveState
      try g.refl; return true catch _ => restoreState saved
      return false
  if ty.hasExprMVar then return false
  if ty.isAppOfArity ``And 2 then
    let saved ← saveState
    let gs ← g.apply (mkConst ``And.intro)
    let mut ok := true
    for sg in gs do
      unless ← mintSolve lemmas d sg do ok := false; break
    if ok then return true
    restoreState saved
    return false
  if let some (_, a, b) := ty.eq? then
    let saved ← saveState
    try g.refl; return true catch _ => restoreState saved
    let _ := (a, b)
    return false
  if ty.isForall then
    let saved ← saveState
    let (fv, g1) ← g.intro1P
    -- an equation of constructors or a membership in a constructed list is split
    let fvTy ← g1.withContext do instantiateMVars (← fv.getType)
    let splittable ← g1.withContext do
      if let some (_, l, r) := fvTy.eq? then
        return (← isConstructorApp (← whnfR l)) && (← isConstructorApp (← whnfR r))
      if fvTy.isAppOf ``Membership.mem || fvTy.isAppOf ``List.Mem then
        let lst := if fvTy.isAppOf ``List.Mem then fvTy.appArg! else fvTy.getArg! 3
        return ← isConstructorApp (← whnfR lst)
      return false
    let subs ← if splittable then (try (some <$> g1.cases fv) catch _ => pure none) else pure none
    match subs with
    | some subs =>
      let mut ok := true
      for sg in subs do
        unless ← mintSolve lemmas d (← dmDestruct sg.mvarId) do ok := false; break
      if ok then return true
      restoreState saved
    | none =>
      -- an equation with a variable side is substituted; a membership makes its element minted
      let g2 ← if fvTy.isEq then (try subst g1 fv catch _ => pure g1) else dmMemberFacts g1 fv
      if ← mintSolve lemmas d (← dmDestruct g2) then return true
      restoreState saved
    return false
  -- local implications
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let dt ← instantiateMVars decl.type
    unless dt.isForall do continue
    let saved ← saveState
    try
      let gs ← withTransparency .instances (g.apply decl.toExpr)
      let mut ok := true
      for sg in gs do
        unless ← mintSolve lemmas (d - 1) sg do ok := false; break
      if ok then return true
      restoreState saved
    catch _ => restoreState saved
  -- lemmas by subject head
  let head ← mintSubjectHead ty
  for (L, lh) in lemmas do
    if lh.isSome && lh != head then continue
    let saved ← saveState
    try
      let gs ← withTransparency .instances (g.apply (← mkConstWithFreshMVarLevels L))
      let mut ok := true
      for sg in gs do
        unless ← mintSolve lemmas (d - 1) sg do ok := false; break
      if ok then return true
      restoreState saved
    catch _ => restoreState saved
  -- unfold the contract of the subject
  if (ty.isAppOf ``CallPreM || ty.isAppOf ``CallPostM) && ty.getAppNumArgs ≥ 2 then
    if ← isConstructorApp (← whnfR (ty.getArg! 1)) then
      if let some t1 ← unfoldDefinition? ty then
        let t1 ← whnfCore t1
        if t1 != ty then return ← mintSolve lemmas d (← g.replaceTargetDefEq t1)
  let ti ← withTransparency .instances (whnf ty)
  if ti != ty then
    return ← mintSolve lemmas d (← g.replaceTargetDefEq ti)
  if let some subj := factSubject? ty then
    if ← isConstructorApp (← whnfR subj) then
      if let some t1 ← unfoldDefinition? ty then
        let t1 ← whnfCore t1
        if !t1.isForall && t1 != ty && (← isProp t1) then
          let saved ← saveState
          if ← mintSolve lemmas d (← g.replaceTargetDefEq t1) then return true
          restoreState saved
      let td ← whnfD ty
      if td != ty then return ← mintSolve lemmas d (← g.replaceTargetDefEq td)
  return false

/-- The world a leaf is stated in: the world of its goal's contract, else of a state invariant in context. -/
def leafWorld? (g : MVarId) : MetaM (Option Lean.Expr) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``Minted.minted 4 then return some (ty.getArg! 2)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``MInv 2 then return some (t.getArg! 0)
  return none

/-- A discriminant equation `t = C xs` whose left side is minted (by a short backward search) makes its
    constructed right side minted. -/
def dmEqFacts (lemmas : Array (Name × Option Name)) (g : MVarId) (done : Std.HashSet FVarId := {}) :
    MetaM (MVarId × Bool × Std.HashSet FVarId) := do
  let some w ← leafWorld? g | return (g, false, done)
  g.withContext do
    let mut g := g
    let mut done := done
    let mut added := false
    for e in ← getLCtx do
      if e.isImplementationDetail then continue
      if done.contains e.fvarId then continue
      let et ← instantiateMVars e.type
      let some (α, lhs, rhs) := et.eq? | continue
      if lhs.isFVar then continue
      unless ← isConstructorApp (← whnfR rhs) do continue
      let .some inst ← trySynthInstance (mkApp (mkConst ``Minted) α) | continue
      let goalTy := mkApp4 (mkConst ``Minted.minted) α inst w lhs
      let m ← mkFreshExprMVar goalTy
      let saved ← saveState
      if ← mintSolve lemmas 3 m.mvarId! then
        let pf ← instantiateMVars m
        let motive ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (mkApp4 (mkConst ``Minted.minted) α inst w x)
        let pf' ← mkEqNDRec motive pf e.toExpr
        let (_, g') ← (← g.assert `eqfact (mkApp4 (mkConst ``Minted.minted) α inst w rhs) pf').intro1P
        g := g'
        done := done.insert e.fvarId
        added := true
      else restoreState saved
    return (g, added, done)

/-- One profile line: appended to the file `DM_PROFILE_FILE` names (it survives a stopped run), else to
    standard error. -/
def profileLine (line : String) : IO Unit := do
  match ← IO.getEnv "DM_PROFILE_FILE" with
  | some path => IO.FS.withFile path .append fun h => h.putStrLn line
  | none => IO.eprintln line

/-- A leaf: destructure, saturate, and search. -/
def mintLeaf (g : MVarId) : MetaM (List MVarId) := do
  let thr := dm.profile.get (← getOptions)
  let eqRounds := dm.eqRounds.get (← getOptions)
  let t0 ← IO.monoMsNow
  let mut g ← dmCleanHyps g
  g ← dmDestruct g
  g := (← dmRewriteEqs g).1
  g ← dmRewriteGoalEqs g
  g ← dmDestruct g
  let lemmas ← mintLemmaTable
  let t1 ← IO.monoMsNow
  -- a short direct search first
  let saved ← saveState
  if ← mintSolve lemmas 2 g then
    let t2 ← IO.monoMsNow
    if thr > 0 && t2 - t0 > thr then
      profileLine s!"leaf ok-direct {t2 - t0} ms (prep {t1 - t0})"
    return []
  restoreState saved
  let t2 ← IO.monoMsNow
  -- forward facts, their parts and their rewriting, to a fixpoint (three rounds)
  let mut derived : Array Lean.Expr := #[]
  for _ in [0:3] do
    let (g1, a1, d1) ← dmForward g derived
    derived := d1
    g ← dmDestruct g1
    let (g2, a2) ← dmRewriteEqs g
    g ← dmDestruct g2
    unless a1 || a2 do break
  let t3 ← IO.monoMsNow
  let saved ← saveState
  if ← mintSolve lemmas 6 g then
    let t4 ← IO.monoMsNow
    if thr > 0 && t4 - t0 > thr then
      profileLine s!"leaf ok-fwd {t4 - t0} ms (prep {t1 - t0}, direct {t2 - t1}, fwd {t3 - t2}, solve {t4 - t3})"
    return []
  restoreState saved
  let t4 ← IO.monoMsNow
  -- the facts of the discriminant equations, and forward rounds over them
  let (g0, a0, done0) ← dmEqFacts lemmas g
  let mut done := done0
  g ← dmDestruct g0
  if a0 then
    for _ in [0:3] do
      let (g1, a1, d1) ← dmForward g derived
      derived := d1
      g ← dmDestruct g1
      let (g2, a2) ← dmRewriteEqs g
      g ← dmDestruct g2
      let mut a3 := false
      if eqRounds then
        let (g3, a3', done3) ← dmEqFacts lemmas g done
        done := done3
        a3 := a3'
        g ← dmDestruct g3
      unless a1 || a2 || a3 do break
  let t5 ← IO.monoMsNow
  let saved ← saveState
  let ok ← if a0 then mintSolve lemmas 6 g else pure false
  let t6 ← IO.monoMsNow
  if thr > 0 && t6 - t0 > thr then
    let goalStr ← g.withContext do return toString (← ppExpr (← instantiateMVars (← g.getType)))
    profileLine s!"leaf ok={ok} {t6 - t0} ms (prep {t1 - t0}, direct {t2 - t1}, fwd {t3 - t2}, solve {t4 - t3}, eqfacts+fwd {t5 - t4}, solve {t6 - t5}) :: {goalStr.take 160}"
  if ok then return []
  restoreState saved
  return [g]

elab "mint_leaf" : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← mintLeaf g)

/-- Prove the equation `f = g` of the computations of a cast witness: definitionally, or pointwise by the
    discriminant equations in context. -/
def proveCompEq (g : MVarId) : MetaM Bool := g.withContext do
  let saved ← saveState
  try g.refl; return true catch _ => restoreState saved
  try
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``funext)
    let [g1] := gs | throwError "funext"
    let (_, g2) ← g1.intro1
    let thms ← g2.withContext do
      let mut thms : SimpTheorems := {}
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if let some (_, l, r) := t.eq? then
          unless l.isFVar && r.isFVar do
            thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
      return thms
    let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simpTarget g2 ctx
    match r with
    | none => return true
    | some g3 =>
      g3.refl
      return true
  catch _ =>
    restoreState saved
    return false

/-- Whether a head is a matcher, a splitter or a sparse case split. -/
def dmMatchHead (n : Name) : MetaM Bool := do
  return (← getMatcherInfo? n).isSome || n.componentsRev.head? == some `splitter || dmSparse n

/-- The recursor application the unfolded body of a matcher, splitter or sparse case split stops at when the
    match is stuck at its OWN discriminants (a nested pattern included); `none` when it selects an alternative,
    whatever is stuck inside that alternative. -/
partial def matcherOwnStuck? (e : Lean.Expr) (fuel : Nat := 64) : MetaM (Option Lean.Expr) := do
  let e ← whnfCore e
  if fuel == 0 then return some e
  let some n := e.getAppFn.constName? | return none
  let env ← getEnv
  if let some (.recInfo _) := env.find? n then return some e
  if isCasesOnRecursor env n || (← dmMatchHead n) then
    let some e' ← unfoldDefinition? e | return some e
    return ← matcherOwnStuck? e' (fuel - 1)
  return none

/-- `ActivationChainDialogues.dmNormCore`, except that a matcher, splitter or sparse case split stays folded only
    when it is stuck at its own discriminants: one that selects an alternative is opened even when that
    alternative is stuck further in, so the walker splits the inner match and never the parts of a constructed
    discriminant the selection did not read. A stuck cast stays folded as before. -/
partial def dmNormCore' (e : Lean.Expr) : MetaM (Lean.Expr × Bool) := do
  let e ← whnfCore e
  let some n := e.getAppFn.constName? | return (e, false)
  if dmStop n then return (e, false)
  if let some (.recInfo _) := (← getEnv).find? n then return (e, !(← KatLang.ActivationChainDialogues.dmTransport e))
  let some e' ← unfoldDefinition? e | return (e, false)
  let (r, stuck) ← dmNormCore' e'
  if !stuck then return (r, false)
  if n == ``Eq.ndrec || n == ``Eq.mpr || n == ``Eq.mp || n == ``cast then return (e, true)
  if ← dmMatchHead n then
    if (← matcherOwnStuck? e').isSome then return (e, true)
  return (r, stuck)

/-- `dm_norm` with `dmNormCore'`. -/
elab "dm_norm'" : tactic => liftMetaTactic fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr DialogueMinted α Q w d := ty | throwError "expected DialogueMinted"
  let d ← if d.isAppOfArity ``body 2 then (do
      let some d' ← unfoldDefinition? d | throwError "body"
      pure d') else pure d
  let struct? : Option Lean.Expr :=
    if d.isAppOfArity ``Subtype.val 3 then some d.appArg!
    else match d with
      | .proj _ 0 x => some x
      | _ => none
  let some st := struct? | throwError "expected a witness projection, got {d}"
  let st' := (← dmNormCore' st).1
  let d' ← mkAppM ``Subtype.val #[st']
  return [← g.replaceTargetDefEq (mkApp4 (mkConst ``DialogueMinted) α Q w d')]

/-- The variable a matcher at the head of a witness is stuck on inside a constructed discriminant (a nested
    pattern): the major premise of the recursor its own unfolding stops at. -/
def dmStuckMajor? (st : Lean.Expr) : MetaM (Option FVarId) := do
  let st ← whnfCore st
  let some n := st.getAppFn.constName? | return none
  unless ← dmMatchHead n do return none
  let some e' ← unfoldDefinition? st | return none
  let some r ← matcherOwnStuck? e' | return none
  let some rn := r.getAppFn.constName? | return none
  let some (.recInfo rv) := (← getEnv).find? rn | return none
  let args := r.getAppArgs
  unless rv.getMajorIdx < args.size do return none
  let m ← whnf args[rv.getMajorIdx]!
  if m.isFVar then return some m.fvarId! else return none

/-- Whether the matcher at the head of a witness selects an alternative (its own discriminants decide it), so
    only something inside that alternative is stuck. -/
def dmSelectsAlternative (st : Lean.Expr) : MetaM Bool := do
  let st ← whnfCore st
  let some n := st.getAppFn.constName? | return false
  unless ← dmMatchHead n do return false
  let some e' ← unfoldDefinition? st | return false
  return (← matcherOwnStuck? e').isNone

/-- A variable of an inductive type inside a constructed discriminant of the matcher at the head of a witness. -/
def dmNestedFVar? (st : Lean.Expr) : MetaM (Option FVarId) := do
  let st ← whnfCore st
  let some n := st.getAppFn.constName? | return none
  let info? ← do
    if let some i ← getMatcherInfo? n then pure (some i)
    else if !n.isAnonymous && n.componentsRev.head? == some `splitter then
      getMatcherInfo? ((privateToUserName? n.getPrefix).getD n.getPrefix)
    else pure none
  let some info := info? | return none
  let args := st.getAppArgs
  -- the first variable of an inductive type inside a constructed value, depth first
  let rec find : Nat → Lean.Expr → MetaM (Option FVarId)
  | 0, _ => return none
  | Nat.succ fuel, d => do
    let d ← whnf d
    if d.isFVar then
      let ty ← whnf (← inferType d)
      if let some tn := ty.getAppFn.constName? then
        if let some (.inductInfo _) := (← getEnv).find? tn then
          unless ← isProp ty do return some d.fvarId!
      return none
    unless ← isConstructorApp d do return none
    for a in d.getAppArgs do
      unless ← isProp (← inferType a) do
        if let some fv ← find fuel a then return some fv
    return none
  for i in [info.getFirstDiscrPos : info.getFirstDiscrPos + info.numDiscrs] do
    if h : i < args.size then
      let d ← whnf args[i]
      if ← isConstructorApp d then
        if let some fv ← find 8 d then return some fv
  return none

/-- A witness stuck on a transport along a discriminant equation `h : x.f = C …` of a field of a structure
    variable: open the structure and substitute the field, so the transport computes. An equation with a
    variable side is substituted directly. -/
def dmSubstStuck (g : MVarId) (st : Lean.Expr) : MetaM (Option MVarId) := g.withContext do
  let st ← whnfCore st
  unless st.isAppOf ``Eq.rec || st.isAppOf ``Eq.ndrec do return none
  let args := st.getAppArgs
  unless args.size > 5 do return none
  let h := args[5]!
  unless h.isFVar do return none
  let hty ← instantiateMVars (← inferType h)
  let some (_, lhs, rhs) := hty.eq? | return none
  if lhs.isFVar || rhs.isFVar then
    try return some (← subst g h.fvarId!) catch _ => return none
  -- the structure variable whose field is the left side
  let x? : Option Lean.Expr ← do
    match lhs with
    | .proj _ _ x => pure (if x.isFVar then some x else none)
    | _ =>
      if let some fn := lhs.getAppFn.constName? then
        if let some info ← getProjectionFnInfo? fn then
          if !info.fromClass && lhs.getAppNumArgs == info.numParams + 1 && lhs.appArg!.isFVar then
            pure (some lhs.appArg!)
          else pure none
        else pure none
      else pure none
  let some x := x? | return none
  let subs ← try g.cases x.fvarId! catch _ => return none
  let [sg] := subs.toList | return none
  let sg := sg.mvarId
  sg.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if let some (_, l, r) := t.eq? then
        if l.isFVar then continue
        let l' ← whnfR l
        if l'.isFVar then
          if ← isConstructorApp (← whnfR r) then
            let g2 ← sg.replaceLocalDeclDefEq d.fvarId (← mkEq l' r)
            try return some (← subst g2 d.fvarId) catch _ => pure ()
    return none

/-- `ActivationChainDialogues.dmCasesCore` with the equation of the split discriminant at its own position: a
    matcher with several annotated discriminants takes one equation per discriminant, after its alternatives. -/
def dmCasesCore' (hName : Name) : TacticM Unit := do
  let g ← getMainGoal
  let gs ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let_expr DialogueMinted α Q w d := ty | throwError "expected DialogueMinted"
    let st := if d.isAppOfArity ``Subtype.val 3 then d.appArg! else d
    let st ← whnfCore st
    let fn := st.getAppFn
    let args := st.getAppArgs
    let some n := fn.constName? | throwError "no head"
    -- a sparse case split: its major, its `else` alternative, and the equation after its own arguments
    let sparse? : Option (Nat × Nat × Nat × Nat) ← if dmSparse n then (do
        let info ← getConstInfo n
        forallTelescopeReducing info.type fun xs body => do
          let some mi := xs.findIdx? (· == body.getAppFn) | throwError "sparse motive"
          let some ji := xs.findIdx? (· == body.appArg!) | throwError "sparse major"
          pure (some (mi, ji, xs.size - 1, xs.size))) else pure none
    let (j, k) ← if let some (_, ji, _, ki) := sparse? then pure (ji, ki) else do
      let info? ← do
        if let some i ← getMatcherInfo? n then pure (some i)
        else if !n.isAnonymous && n.componentsRev.head? == some `splitter then
          getMatcherInfo? ((privateToUserName? n.getPrefix).getD n.getPrefix)
        else pure none
      if let some info := info? then
        let mut j? : Option Nat := none
        for i in [info.getFirstDiscrPos : info.getFirstDiscrPos + info.numDiscrs] do
          if j?.isNone then
            if !(← isConstructorApp (← whnf args[i]!)) then j? := some i
        let some j := j? | throwError "no stuck discriminant"
        pure (j, info.getFirstAltPos + info.numAlts + (j - info.getFirstDiscrPos))
      else if let some (.recInfo r) := (← getEnv).find? n then
        pure (r.getMajorIdx, r.getMajorIdx + 1)
      else throwError "head {n} is no matcher or recursor"
    let D := args[j]!
    let X ← inferType D
    let hasEq ← if k < args.size then isDefEq (← inferType args[k]!) (← mkEq D D) else pure false
    let gTy ← withLocalDeclD `dm_x X fun x => do
      withLocalDeclD hName (← mkEq D x) fun hx => do
        let args' := args.set! j x
        let mut args' := if hasEq then args'.set! k hx else args'
        if let some (mi, _, ei, _) := sparse? then
          -- the `else` alternative at the abstracted major: its premise read back at `D`, its answer
          -- transported along the equation
          let motiveArg := args[mi]!
          let elseTy ← whnf (← inferType args[ei]!)
          let .forallE nb hnbTyD _ _ := elseTy | throwError "sparse else {elseTy}"
          let hnbTy := (← kabstract hnbTyD D).instantiate1 x
          let else' ← withLocalDeclD nb hnbTy fun hnb => do
            let pLam ← withLocalDeclD `y X fun y => do
              mkLambdaFVars #[y] ((← kabstract hnbTyD D).instantiate1 y)
            let pD ← mkAppM ``Eq.mpr #[← mkCongrArg pLam hx, hnb]
            let recMotive ← withLocalDeclD `y X fun y => do
              withLocalDeclD `hy (← mkEq D y) fun hy => mkLambdaFVars #[y, hy] (mkApp motiveArg y)
            mkLambdaFVars #[hnb] (← mkEqRec recMotive (mkApp args[ei]! pD) hx)
          args' := args'.set! ei else'
        let d' ← mkAppM ``Subtype.val #[mkAppN fn args']
        mkForallFVars #[x, hx] (mkApp4 (mkConst ``DialogueMinted) α Q w d')
    let g' ← mkFreshExprSyntheticOpaqueMVar gTy (← g.getTag)
    g.assign (mkApp2 g' D (← mkEqRefl D))
    let (xs, g'') ← g'.mvarId!.introN 2 [`dm_x, hName]
    let subs ← g''.cases xs[0]!
    let mut res : List MVarId := []
    for sg in subs do
      let mut cur := sg.mvarId
      if D.isFVar then
        -- the equation is the last hypothesis; substitute the variable discriminant away
        let h ← cur.withContext do
          let lctx ← getLCtx
          pure (lctx.lastDecl.map (·.fvarId))
        if let some h := h then
          try cur := (← substCore cur h (symm := false) (tryToSkip := true)).2 catch _ => pure ()
      res := res ++ [cur]
    pure res
  let mut out : List MVarId := []
  for g in gs do
    setGoals [g]
    try evalTactic (← `(tactic| dm_norm)) catch _ => pure ()
    try evalTactic (← `(tactic| repeat dm_rec)) catch _ => pure ()
    out := out ++ (← getGoals)
  setGoals out

elab "dm_cases'" : tactic => dmCasesCore' `dm_h

/-- The contract of a bound value of type `α`: the state invariant of a state, `minted` of a type with a
    contract, and nothing otherwise. -/
def canonPost (α : Lean.Expr) : MetaM Lean.Expr := do
  let mw := mkConst ``MintWorld
  withLocalDeclD `v mw fun v => withLocalDeclD `x α fun x => do
    if (← whnfR α).isConstOf ``EvalState then
      return ← mkLambdaFVars #[v, x] (mkApp2 (mkConst ``MInv) v x)
    match ← trySynthInstance (mkApp (mkConst ``Minted) α) with
    | .some inst => mkLambdaFVars #[v, x] (mkApp4 (mkConst ``Minted.minted) α inst v x)
    | _ =>
      trace[Meta.debug] "dm: no contract for {α}"
      mkLambdaFVars #[v, x] (mkConst ``True)

/-- Apply a lemma, assigning named implicit arguments first. Returns the unassigned argument goals. -/
def applyNamed (g : MVarId) (L : Name) (named : List (Name × Lean.Expr)) : MetaM (List MVarId) := g.withContext do
  let c ← mkConstWithFreshMVarLevels L
  let cty ← inferType c
  let (args, _, concl) ← forallMetaTelescope cty
  -- binder names
  let mut names : Array Name := #[]
  let mut t := cty
  for _ in [0:args.size] do
    match t with
    | .forallE n _ b _ => names := names.push n; t := b
    | _ => break
  for (n, e) in named do
    match names.findIdx? (· == n) with
    | some i => unless ← isDefEq args[i]! e do throwError "applyNamed: {L} {n}"
    | none => throwError "applyNamed: {L} has no argument {n}"
  unless ← isDefEq concl (← g.getType) do throwError "applyNamed: {L} does not apply"
  g.assign (mkAppN c args)
  let mut out := []
  for i in [0:args.size] do
    let a ← instantiateMVars args[i]!
    if a.isMVar then
      let mv := a.mvarId!
      unless ← mv.isAssigned do
        if ← isProp (← mv.getType) then
          mv.setTag names[i]!
          out := out ++ [mv]
  return out

/-- `applyNamed`, undone on failure. -/
def tryApplyNamed (g : MVarId) (L : Name) (named : List (Name × Lean.Expr)) : MetaM (Option (List MVarId)) := do
  let saved ← saveState
  try
    return some (← applyNamed g L named)
  catch _ =>
    restoreState saved
    return none

/-- Close a goal by a hypothesis. -/
def closeByHyp (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let saved ← saveState
    if ← withTransparency .instances (isDefEq decl.type ty) then
      g.assign decl.toExpr
      return true
    restoreState saved
  return false

/-- Introduce a continuation's world, value, state, extension, invariant and contract, and move every fact
    to the new world. `n` binders are introduced; the extension is the binder named by `leIdx`. -/
def introWorld (g : MVarId) (n : Nat) (leIdx : Nat) (wOld : Lean.Expr) : MetaM MVarId := do
  let (fvs, g) ← g.introNP n
  let hle := mkFVar fvs[leIdx]!
  let g ← dmTransport g wOld hle
  let g ← dmCleanHyps g
  dmDestruct g

end Meta

section MoreTriples
variable {α β : Type} {w : MintWorld}

theorem MSound.throw_bind' {f : α → EvalM β} {Q : MintWorld → β → Prop} (e : Error) :
    MSound w ((throw e : EvalM α) >>= f) Q :=
  fun _ hs => ⟨w, .refl _, hs, fun _ h => by cases h⟩

theorem MSound.error_bind' {f : α → EvalM β} {Q : MintWorld → β → Prop} (e : Error) :
    MSound w ((EvalM.error e : EvalM α) >>= f) Q :=
  fun _ hs => ⟨w, .refl _, hs, fun _ h => by cases h⟩

theorem MSound.error' {Q : MintWorld → α → Prop} (e : Error) : MSound w (EvalM.error e : EvalM α) Q :=
  MSound.error e

theorem MSound.spec_conseq {m : EvalM α} {P Q : MintWorld → α → Prop} (hm : MSound w m P)
    (hq : ∀ v x, w.Le v → P v x → Q v x) : MSound w m Q := MSound.conseq hm hq

theorem MSound.bind' {m : EvalM α} {f : α → EvalM β} {R : MintWorld → α → Prop} {Q : MintWorld → β → Prop}
    (hm : MSound w m R) (hf : ∀ v a, w.Le v → R v a → MSound v (f a) Q) : MSound w (m >>= f) Q :=
  MSound.bind hm hf

end MoreTriples

section Walk
open Lean Meta Elab Tactic

/-- The components `(α, Q, w, witness at its state)` of a `DialogueMinted` goal. -/
def dmGoal? (ty : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) :=
  if ty.isAppOfArity ``DialogueMinted 4 then
    let d := ty.getArg! 3
    if d.isAppOfArity ``Subtype.val 3 then some (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, d.appArg!) else none
  else none

/-- Zeta and metadata at the head of a computation. -/
def msZeta (m : Lean.Expr) : Lean.Expr := Id.run do
  let mut e := m
  for _ in [0:10000] do
    match e with
    | .letE _ _ v b _ => e := b.instantiate1 v
    | .mdata _ e' => e := e'
    | _ => break
  return e.headBeta

/-- The conclusion of a type after all its binders. -/
def conclusionOf (t : Lean.Expr) : Lean.Expr :=
  match t with
  | .forallE _ _ b _ => conclusionOf b
  | e => e

def throwHeads : List Name := [``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe, ``EvalM.error, ``throw]
def getHeads : List Name := [``MonadState.get, ``MonadStateOf.get, ``getThe, ``get]

/-- The registered contracts (`attr`) whose subject computation has head `key`. The subject of an
    `ms_spec` contract is its computation; that of a `dm_spec` contract is its witness. -/
def specsFor (attr : Name) (key : Name) : MetaM (List Name) := do
  let all ← Lean.labelled attr
  let env ← getEnv
  return all.toList.filter fun L =>
    match env.find? L with
    | some info =>
      let c := conclusionOf info.type
      if attr == `ms_spec then
        c.isAppOfArity ``MSound 4 && (c.getArg! 2).headBeta.getAppFn.constName? == some key
      else if c.isAppOfArity ``DialogueMinted 4 then
        let d := c.getArg! 3
        d.isAppOfArity ``Subtype.val 3 && d.appArg!.getAppFn.constName? == some key
      else false
    | none => false

/-- Introduce every leading binder; facts move along each introduced extension of a world. -/
def introAllTransport (g : MVarId) : MetaM MVarId := do
  let mut g := g
  for _ in [0:64] do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    unless ty.isForall do break
    let (fv, g') ← g.intro1P
    g := g'
    let t ← g.withContext do instantiateMVars (← fv.getType)
    if t.isAppOfArity ``MintWorld.Le 2 then
      let wOld := t.getArg! 0
      if wOld.isFVar then
        g ← dmCleanHyps g
        g ← dmDestruct g
        g ← dmTransport g wOld (mkFVar fv)
  let g2 ← dmCleanHyps g
  dmDestruct g2

/-- Run a tactic on one goal, returning the remaining goals. -/
def onGoal (g : MVarId) (tac : TacticM Unit) : TacticM (List MVarId) := do
  setGoals [g]; tac; getGoals

/-- Report a walker step slower than `dm.profile` milliseconds. -/
def stepReport (label : String) (t0 : Nat) (g : MVarId) : MetaM Unit := do
  let thr := dm.profile.get (← getOptions)
  if thr == 0 then return
  let t1 ← IO.monoMsNow
  if t1 - t0 > thr then
    let head ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      match dmGoal? ty with
      | some (_, _, _, st) => pure (toString st.getAppFn)
      | none => pure (toString ty.getAppFn)
    profileLine s!"step {label} {t1 - t0} ms at {head}"

mutual

/-- Walk one goal: a dialogue, a triple, a binder prefix, or a leaf. Returns the goals it leaves open. -/
partial def walkGoal (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let ty := (← instantiateMVars (← g.getType)).headBeta
  let c := conclusionOf ty
  if dm.trace.get (← getOptions) then
    let kind := if c.isAppOfArity ``DialogueMinted 4 then "dm" else if c.isAppOfArity ``MSound 4 then "ms" else "leaf"
    let head := match dmGoal? c with
      | some (_, _, _, st) => toString st.getAppFn
      | none => if c.isAppOfArity ``MSound 4 then toString (c.getArg! 2).getAppFn else toString c.getAppFn
    let n := (← g.withContext getLCtx).foldl (fun k _ => k + 1) 0
    profileLine s!"walk {← IO.monoMsNow} {kind} hyps={n} {head.take 120}"
  if ty.isForall && (c.isAppOfArity ``DialogueMinted 4 || c.isAppOfArity ``MSound 4) then
    return ← walkGoal (← introAllTransport g)
  if ty.isForall then
    -- a leaf over an extension: its facts move first
    let ext ← forallTelescope ty fun xs _ => xs.anyM fun x => return (← inferType x).isAppOfArity ``MintWorld.Le 2
    if ext then return ← mintLeaf (← introAllTransport g)
  if ty.isAppOfArity ``DialogueMinted 4 then walkDM g
  else if ty.isAppOfArity ``MSound 4 then walkMS g
  else mintLeaf g

/-- Apply a contract (a lemma name or a local hypothesis) and walk its premises. -/
partial def applyContract (g : MVarId) (pf : Lean.Expr) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  try
    let t0 ← IO.monoMsNow
    let gs ← try g.apply pf catch e => (do stepReport s!"apply-failed {pf.getAppFn}" t0 g; throw e)
    stepReport s!"apply {pf.getAppFn}" t0 g
    let mut res := []
    for sg in gs do
      if ← sg.isAssigned then continue
      if ← closeByHyp sg then continue
      res := res ++ (← walkGoal sg)
    return some res
  catch _ =>
    restoreState saved
    return none

partial def walkMany (gs : List MVarId) : TacticM (List MVarId) := do
  let mut res := []
  for sg in gs do
    if ← sg.isAssigned then continue
    let tag ← sg.getTag
    if tag == `hs then
      if ← closeByHyp sg then continue
    res := res ++ (← walkGoal sg)
  return res

partial def walkDM (g : MVarId) : TacticM (List MVarId) := do
  -- a local contract first (an induction hypothesis)
  let t0 ← IO.monoMsNow
  let local? ← g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless (conclusionOf t).isAppOfArity ``DialogueMinted 4 do continue
      unless t.isForall do continue
      if let some gs ← applyContract g d.toExpr then return some gs
    return none
  if let some gs := local? then return gs
  stepReport "local-contracts(failed)" t0 g
  let t0 ← IO.monoMsNow
  let gs ← try onGoal g (evalTactic (← `(tactic| dm_norm))) catch _ => pure [g]
  if let [g'] := gs then stepReport "dm_norm" t0 g'
  let [g] := gs | walkMany gs
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, _, w, st) := dmGoal? ty | return [g]
  let fn := st.getAppFn
  let some n := fn.constName? | return [g]
  if n == ``seq_const then if let some gs ← tryApplyNamed g ``dm_const [] then return ← walkMany gs else return [g]
  if n == ``seq_ask then
    if let some gs ← tryApplyNamed g ``dm_ask [] then return ← walkMany gs else return [g]
  if n == ``seq_bind then
    let α := st.getArg! 0
    let R ← canonPost α
    if let some gs ← tryApplyNamed g ``dm_bind [(`R, R)] then return ← walkMany gs else return [g]
  if n == ``seq_map then
    let α := st.getArg! 0
    let R ← canonPost α
    if let some gs ← tryApplyNamed g ``dm_map [(`R, R)] then return ← walkMany gs else return [g]
  if n == ``seq_attempt then
    let α := st.getArg! 0
    let R ← canonPost α
    if let some gs ← tryApplyNamed g ``dm_attempt [(`R, R)] then return ← walkMany gs else return [g]
  if n == ``seq_catch then if let some gs ← tryApplyNamed g ``dm_catch [] then return ← walkMany gs else return [g]
  if n == ``seq_ite then if let some gs ← tryApplyNamed g ``dm_ite [] then return ← walkMany gs else return [g]
  if n == ``seq_dite then if let some gs ← tryApplyNamed g ``dm_dite [] then return ← walkMany gs else return [g]
  if n == ``seq_atState then if let some gs ← tryApplyNamed g ``dm_atState [] then return ← walkMany gs else return [g]
  -- a registered helper contract
  for L in ← specsFor `dm_spec n do
    if let some gs ← applyContract g (← mkConstWithFreshMVarLevels L) then return gs
  -- a cast of a catch-all alternative: its alternative, once the computations agree
  let stc ← whnfCore st
  if stc.isAppOf ``Eq.mpr && stc.getAppNumArgs == 5 then
    let args := stc.getAppArgs
    let f := args[0]!.appArg!
    let f' := args[1]!.appArg!
    let hfg ← mkFreshExprMVar (← mkEq f f')
    let t0 ← IO.monoMsNow
    let ok ← proveCompEq hfg.mvarId!
    stepReport s!"proveCompEq({ok})" t0 g
    if ok then
      let eqn ← mkAppM ``mpr_val #[args[2]!, args[3]!, args[4]!, hfg]
      let some (_, _, rhs) := (← inferType eqn).eq? | return [g]
      let some (α, Q, w, _) := dmGoal? ty | return [g]
      let target' := mkApp4 (mkConst ``DialogueMinted) α Q w rhs
      let g' ← g.replaceTargetEq target' (← mkCongrArg (mkApp3 (mkConst ``DialogueMinted) α Q w) eqn)
      return ← walkGoal g'
  -- a transport along a discriminant equation
  if st.isAppOf ``Eq.rec then
    let gs ← try onGoal g (evalTactic (← `(tactic| dm_rec))) catch _ => pure [g]
    if gs != [g] then return ← walkMany gs
  if stc.isAppOf ``Eq.rec || stc.isAppOf ``Eq.ndrec then
    if let some g' ← dmSubstStuck g stc then
      let gs ← try onGoal g' (evalTactic (← `(tactic| dm_norm))) catch _ => pure [g']
      return ← walkMany gs
  -- a stuck match: split its discriminant
  let t0 ← IO.monoMsNow
  let gs ← try onGoal g (evalTactic (← `(tactic| dm_cases'))) catch _ => pure [g]
  stepReport s!"dm_cases'({gs.length})" t0 g
  -- a match whose constructed discriminants select an alternative, stuck only further in: open it
  if gs == [g] then
    if ← dmSelectsAlternative st then
      let gs' ← try onGoal g (evalTactic (← `(tactic| dm_norm'))) catch _ => pure [g]
      if gs' != [g] then return ← walkMany gs'
  -- a match on a constructed discriminant over a variable: split the variable it is stuck on
  let gs ← if gs != [g] then pure gs else do
    match ← (do if let some fv ← dmStuckMajor? st then pure (some fv) else dmNestedFVar? st) with
    | some fv =>
      try
        let subs ← g.cases fv
        let mut out := []
        for sg in subs do
          out := out ++ (← try onGoal sg.mvarId (evalTactic (← `(tactic| dm_norm))) catch _ => pure [sg.mvarId])
        pure out
      catch _ => pure [g]
    | none => pure [g]
  if gs != [g] then
    let mut res := []
    for sg in gs do
      let t0 ← IO.monoMsNow
      let sg ← dmCleanHyps sg
      let sg ← dmDestruct sg
      let sg := (← dmRewriteEqs sg).1
      let sg ← dmDestruct sg
      stepReport "split-prep" t0 sg
      res := res ++ (← walkGoal sg)
    return res
  let _ := w
  return [g]

partial def walkMS (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let m0 := ty.getArg! 2
  let m := msZeta m0
  let g ← if m != m0 then g.replaceTargetDefEq (mkApp4 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) m (ty.getArg! 3))
    else pure g
  g.withContext do
  let fn := m.getAppFn
  match fn with
  | .const c _ =>
    -- binds
    if c == ``Bind.bind && m.getAppNumArgs == 6 then
      let x := msZeta (m.getArg! 4)
      if x.isAppOf ``Pure.pure then
        let f := m.getArg! 5
        let m' := (mkApp f x.appArg!).headBeta
        return ← walkGoal (← g.replaceTargetDefEq (mkApp4 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) m' (ty.getArg! 3)))
      if x.isAppOf ``Bind.bind then
        if let some gs ← tryApplyNamed g ``MSound.bind_assoc' [] then return ← walkMany gs else return [g]
      if let some xc := x.getAppFn.constName? then
        if throwHeads.contains xc then
          if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.throw_bind') then return gs
          if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.error_bind') then return gs
      let α ← inferType x
      let α := (← whnfR α).appArg!
      let R ← canonPost α
      if let some gs ← tryApplyNamed g ``MSound.bind' [(`R, R)] then return ← walkMany gs else return [g]
    if c == ``Pure.pure then if let some gs ← tryApplyNamed g ``MSound.pure [] then return ← walkMany gs else return [g]
    if throwHeads.contains c then
      if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.throw') then return gs
      if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.error') then return gs
    if c == ``ite then if let some gs ← tryApplyNamed g ``MSound.ite' [] then return ← walkMany gs else return [g]
    if c == ``dite then if let some gs ← tryApplyNamed g ``MSound.dite' [] then return ← walkMany gs else return [g]
    if c == ``Functor.map then
      let x := m.getArg! 5
      let α := (← whnfR (← inferType x)).appArg!
      if let some gs ← tryApplyNamed g ``MSound.map' [(`R, ← canonPost α)] then return ← walkMany gs else return [g]
    if c == ``evalAttempt then
      let x := m.appArg!
      let α := (← whnfR (← inferType x)).appArg!
      if let some gs ← tryApplyNamed g ``MSound.attempt' [(`R, ← canonPost α)] then return ← walkMany gs else return [g]
    if c == ``tryCatch || c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch then
      if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.tryCatch') then return gs
    if c == ``tryCatchThe then
      if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.tryCatchThe') then return gs
    if getHeads.contains c then
      for L in [``MSound.get', ``MSound.getThe'] do
        let saved ← saveState
        try
          match ← applyNamed g ``MSound.spec_conseq [] with
          | hm :: rest =>
            if let some gs1 ← applyContract hm (← mkConstWithFreshMVarLevels L) then
              return gs1 ++ (← walkMany rest)
            restoreState saved
          | [] => restoreState saved
        catch _ => restoreState saved
    if c == ``set || c == ``MonadStateOf.set || c == ``MonadState.set then
      if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.set') then return gs
    if c == ``modify || c == ``MonadState.modifyGet || c == ``MonadStateOf.modifyGet || c == ``modifyGet then
      if c == ``modify then
        if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.modify') then return gs
      if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.modifyGet') then return gs
    if c == ``monadLift || c == ``MonadLift.monadLift || c == ``liftM then
      if let some gs ← applyContract g (← mkConstWithFreshMVarLevels ``MSound.lift') then return gs
    -- a registered contract, through its consequence
    for L in ← specsFor `ms_spec c do
      let saved ← saveState
      try
        let gs ← applyNamed g ``MSound.spec_conseq []
        match gs with
        | hm :: rest =>
          if let some gs1 ← applyContract hm (← mkConstWithFreshMVarLevels L) then
            return gs1 ++ (← walkMany rest)
          restoreState saved
        | [] => restoreState saved
      catch _ => restoreState saved
    -- a match or a conditional
    if (← isMatcherApp m) then
      match ← Lean.Meta.reduceMatcher? m with
      | .reduced m' =>
        return ← walkGoal (← g.replaceTargetDefEq (mkApp4 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) m'.headBeta (ty.getArg! 3)))
      | _ =>
        let t0 ← IO.monoMsNow
        let gs ← try onGoal g (evalTactic (← `(tactic| split))) catch _ => pure [g]
        stepReport s!"ms-split({gs.length})" t0 g
        if gs != [g] then
          let mut res := []
          for sg in gs do
            let sg ← dmCleanHyps sg
            let sg ← dmDestruct sg
            let sg := (← dmRewriteEqs sg).1
            let sg ← dmDestruct sg
            res := res ++ (← walkGoal sg)
          return res
        return [g]
    -- unfold one definition
    let m' ← whnfCore m
    if m' != m then
      return ← walkGoal (← g.replaceTargetDefEq (mkApp4 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) m' (ty.getArg! 3)))
    match ← unfoldDefinition? m with
    | some m' =>
      if (m'.find? (·.isConstOf c)).isSome then return [g]
      walkGoal (← g.replaceTargetDefEq (mkApp4 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) m' (ty.getArg! 3)))
    | none => return [g]
  | .fvar _ =>
    -- a callback: its contract hypothesis
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless (conclusionOf t).isAppOfArity ``MSound 4 do continue
      let saved ← saveState
      try
        let gs ← applyNamed g ``MSound.spec_conseq []
        match gs with
        | hm :: rest =>
          if let some gs1 ← applyContract hm d.toExpr then return gs1 ++ (← walkMany rest)
          restoreState saved
        | [] => restoreState saved
      catch _ => restoreState saved
    return [g]
  | _ =>
    let m' ← whnfCore m
    if m' != m then
      return ← walkGoal (← g.replaceTargetDefEq (mkApp4 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) m' (ty.getArg! 3)))
    return [g]

end

/-- **THE DIALOGUE WALKER.** Walk the main goal; every goal it cannot close is left open. -/
elab "dm_tac" : tactic => do
  let t0 ← IO.monoMsNow
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let g ← dmCleanHyps g
  let g ← dmDestruct g
  let gs ← walkGoal g
  setGoals (gs ++ rest)
  if dm.profile.get (← getOptions) > 0 then
    profileLine s!"dm_tac {(← IO.monoMsNow) - t0} ms, {gs.length} open"

end Walk

end KatLang.ActivationChainWalk
