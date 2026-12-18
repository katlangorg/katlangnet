import KatLangArityLaws.ActivationChainWalk

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues KatLang.ActivationChainWalk

/-!
# Activation chains: the operation contracts the dialogue walker reads (ledger E-37, December 2026)

The walker of `ActivationChainWalk` reads three tables. This module fills them:

* `mint_lemmas`: how a constructed value (a pushed context, an in-context wiring, a list operation, a
  record update of a state or a cell) stays minted;
* `ms_spec`: the world-indexed triples of the recursion-free operations it does not unfold (the two
  installers, cell supply and allocation, library loops);
* `dm_spec`: the dialogue contracts of the named helper witnesses of `EvaluatorDialogue` (`Proofs.…`),
  each proved by induction with the walker.
-/

namespace KatLang.ActivationChainWalk

/-! ## Registered lemmas of the earlier modules -/

attribute [mint_lemmas] push_minted childOf_minted childOfInContext_minted wireToCaller_minted openContext_minted
  scopeInContext_minted withParent_minted withDeclarationId_minted aliasPropertyView_minted asScopeCtx_minted
  identified_minted siteScope?_minted anchorChain_minted minted_keys_cons minted_structureContext
  MInv.push MInv.modify

attribute [ms_spec] allocateAs_msound supplyNeed_msound supplyReceiver_msound receiverCell_msound
  supplyCallee_msound decodeCallRef_msound enterAlgorithmBody_msound enterPropertyOwnerBody_msound
  enterAliasCellRow_msound wireSelectedBranchBody_msound aliasBindingCell_msound

/-! ## Records, lookups and written shapes -/

section Records
variable {w : MintWorld}

/-- A state record that keeps the heap and the activations of a described state is described. -/
theorem MInv.mk' {s : EvalState} {n : Array NeedCell} {z a b l r c t}
    (hn : n = s.needs) (hl : l = s.lexicalActivations) (h : MInv w s) :
    MInv w (EvalState.mk n z a b l r c t) :=
  MInv.of_fields h hn hl

/-- A context record that keeps the call stack and the head scope of a minted context is minted. -/
theorem minted_ctx_mk {ctx : EvalCtx} {cs ne bc hsc ei} (hcs : cs = ctx.callStack) (hh : hsc = ctx.headScope)
    (h : minted w ctx) : minted w (EvalCtx.mk cs ne bc hsc ei) := by
  subst hcs hh
  exact h

/-- A property's algorithm. -/
theorem alg_of_deepProp {c : LevelCond} {p : PropDef} (h : deepProp c p) : deepAlg c p.alg := by
  obtain ⟨_, _, _, _, _, _⟩ := p
  exact h

/-- The receiver and fallback of a link edge. -/
theorem linkEdge_fwd {c : LevelCond} {e : Expr} {p : Expr × Expr} (h : linkEdge? e = some p) (he : deepExpr c e) :
    deepExpr c p.1 ∧ deepExpr c p.2 := by
  obtain ⟨r, f⟩ := p
  exact linkEdge_deep h he

/-- The branches of a minted algorithm. -/
theorem minted_branches {a : Algorithm} (ha : MAlg w a) : minted w a.branches := by
  have h := MAlg.branches ha
  generalize a.branches = bs at h
  induction bs with
  | nil => exact fun _ hx => nomatch hx
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- A branch's body. -/
theorem branch_body_minted {b : CondBranch} (hb : minted w b) : MAlg w b.body := by
  obtain ⟨_, _⟩ := b
  exact hb

/-- Written argument lists: the list contract and the deep one agree. -/
theorem minted_of_deepExprs : ∀ {xs : List Expr}, deepExprs (mintedLevel w) xs → minted w xs
  | [], _ => fun _ h => nomatch h
  | x :: xs, h => by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact minted_of_deepExprs h.2 y hy

theorem deepExprs_of_minted : ∀ {xs : List Expr}, minted w xs → deepExprs (mintedLevel w) xs
  | [], _ => trivial
  | x :: _, h => ⟨h x List.mem_cons_self, deepExprs_of_minted (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- The shape of a minted written invocation is minted, its arguments and form included. -/
theorem callShape_minted {source : Expr} {caller : EvalCtx} {values : ValEnv} {shape : NeedPlan.CallShape}
    (h : NeedPlan.callShape? source caller values = some shape) (hs : MExpr w source) (hc : MCtx w caller) :
    minted w shape := by
  unfold NeedPlan.callShape? at h
  split at h
  · rename_i f args
    split at h
    all_goals first
      | (cases h; exact ⟨hs.1, minted_of_deepExprs hs.2, hc, trivial⟩)
      | cases h
  · rename_i receiver name fallback args
    cases h
    exact ⟨⟨hs.1, hs.2.1, trivial⟩, minted_of_deepExprs hs.2.2, hc, hs.1, hs.2.1⟩
  · cases h

theorem ofSuspension_full {susp : NeedSuspension} {shape : NeedPlan.CallShape}
    (h : NeedPlan.ofSuspension? susp = some shape) (hs : minted w susp) : minted w shape := by
  cases susp with
  | expression source caller values => exact callShape_minted h hs.1 hs.2
  | collector => cases h
  | ready => cases h
  | applied => cases h

/-- The shape a route invokes. -/
theorem effective_full {shape : NeedPlan.CallShape} (hs : minted w shape) (r : PlanRoute) :
    minted w (NeedPlan.effective shape r) := by
  obtain ⟨hcallee, hargs, hcaller, hform⟩ := hs
  unfold NeedPlan.effective
  split
  · split
    · rename_i receiver name fallback hf
      rw [hf] at hform
      refine ⟨hform.2, ?_, hcaller, ?_⟩
      · intro x hx
        simp only [prepareLexicalDotCallArgs, Option.getD_some, List.singleton_append, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hform.1
        · exact hargs x hx
      · change minted w _
        rw [hf]
        exact hform
    · exact ⟨hcallee, hargs, hcaller, hform⟩
  · exact ⟨hcallee, hargs, hcaller, hform⟩

theorem shape_callee_minted {shape : NeedPlan.CallShape} (hs : minted w shape) : MExpr w shape.callee := hs.1
theorem shape_args_minted {shape : NeedPlan.CallShape} (hs : minted w shape) : minted w shape.args := hs.2.1
theorem shape_caller_minted {shape : NeedPlan.CallShape} (hs : minted w shape) : MCtx w shape.caller := hs.2.2.1

/-- The origin a plan dispatches under. -/
theorem dispatchOriginIn_minted {needs : Array NeedCell} {a : Nat} {eff : NeedPlan.CallShape} (hs : minted w eff)
    (r : PlanRoute) : minted w (NeedPlan.dispatchOriginIn needs a eff r) := by
  unfold NeedPlan.dispatchOriginIn
  split
  · split <;> trivial
  · exact ⟨hs.1, hs.2.2.1⟩

theorem retainedSourced_minted (slice : List Nat) : minted w (retainedSourced slice) := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨trivial, fun _ h => nomatch h⟩

theorem minted_getElem?_list {α : Type} [Minted α] {xs : List α} (i : Nat) (h : minted w xs) : minted w xs[i]? := by
  intro x hx
  exact h x (List.mem_of_getElem? hx)

end Records

attribute [mint_lemmas] retainedSourced_minted minted_getElem?_list MInv.mk' minted_ctx_mk deepProp_of_alg minted_branches branch_body_minted
  minted_of_deepExprs effective_full shape_callee_minted shape_args_minted shape_caller_minted dispatchOriginIn_minted
attribute [mint_fwd] callShape_minted ofSuspension_full
attribute [mint_fwd] alg_of_deepProp linkEdge_fwd ofSuspension_minted deep_lookupPropDefAny deep_lookupPropDefPublic
  deep_lookupPublicProp deep_lookupProp deep_parentProperty deep_lookupInParentsDirect deep_lookupLexicalDirect

/-! ## Lists -/

section Lists
variable {α : Type} [Minted α] {w : MintWorld}



theorem minted_append {xs ys : List α} (hx : minted w xs) (hy : minted w ys) : minted w (xs ++ ys) := by
  intro z hz
  rcases List.mem_append.1 hz with h | h
  · exact hx z h
  · exact hy z h

theorem minted_map {β : Type} {f : β → α} {xs : List β} (h : ∀ x ∈ xs, minted w (f x)) : minted w (xs.map f) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact h x hx

theorem minted_reverse {xs : List α} (h : minted w xs) : minted w xs.reverse :=
  fun z hz => h z (List.mem_reverse.1 hz)

theorem minted_take {xs : List α} (n : Nat) (h : minted w xs) : minted w (xs.take n) :=
  fun z hz => h z (List.mem_of_mem_take hz)

theorem minted_drop {xs : List α} (n : Nat) (h : minted w xs) : minted w (xs.drop n) :=
  fun z hz => h z (List.mem_of_mem_drop hz)

theorem minted_filter {xs : List α} (p : α → Bool) (h : minted w xs) : minted w (xs.filter p) :=
  fun z hz => h z (List.mem_filter.1 hz).1

theorem minted_mem {xs : List α} {x : α} (h : minted w xs) (hx : x ∈ xs) : minted w x := h x hx

theorem minted_getElem? {xs : List α} {i : Nat} {x : α} (h : minted w xs) (hx : xs[i]? = some x) : minted w x :=
  h x (List.mem_of_getElem? hx)

end Lists

attribute [mint_lemmas] minted_append minted_map minted_reverse minted_take minted_drop minted_filter

/-! ## Library loops of recursion-free computations -/

section Loops
variable {α β : Type} [Minted α] [Minted β]

theorem mapM_loop_msound {f : α → EvalM β} :
    ∀ (xs : List α) (acc : List β) {w : MintWorld},
      (∀ v a, w.Le v → minted v a → MSound v (f a) (fun u y => minted u y)) →
      minted w xs → minted w acc → MSound w (List.mapM.loop f xs acc) (fun u ys => minted u ys)
  | [], acc, w, _, _, hacc => by
    unfold List.mapM.loop
    exact MSound.pure _ (minted_reverse hacc)
  | x :: xs, acc, w, hf, hxs, hacc => by
    unfold List.mapM.loop
    refine MSound.bind (hf w x (.refl _) (hxs x List.mem_cons_self)) (fun v y hle hy => ?_)
    exact mapM_loop_msound xs (y :: acc) (fun u a h ha => hf u a (hle.trans h) ha)
      (Minted.mono hle _ (fun z hz => hxs z (List.mem_cons_of_mem _ hz)))
      (fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact Minted.mono hle _ hacc z hz)

theorem mapM_msound {f : α → EvalM β} {xs : List α} {w : MintWorld}
    (hf : ∀ v a, w.Le v → minted v a → MSound v (f a) (fun u y => minted u y)) (hxs : minted w xs) :
    MSound w (xs.mapM f) (fun u ys => minted u ys) :=
  mapM_loop_msound xs [] hf hxs minted_nil_intro

end Loops

attribute [ms_spec] mapM_msound mapM_loop_msound

/-- An expression lifted into an algorithm (`Algorithm.ofExpr`) is minted with it. -/
theorem ofExpr_minted {w : MintWorld} {e : Expr} (h : minted w e) : minted w (Algorithm.ofExpr e) :=
  ⟨trivial, trivial, trivial, ⟨h, trivial⟩⟩

attribute [mint_lemmas] ofExpr_minted

/-- The empty context is minted. -/
theorem minted_ctx_empty {w : MintWorld} : minted w EvalCtx.empty := ⟨fun _ m => (nomatch m), trivial⟩

attribute [mint_lemmas] minted_ctx_empty

/-! ## Algorithm parts and written selections -/

section Parts
variable {w : MintWorld}

/-- The rows of a minted algorithm. -/
theorem minted_output {a : Algorithm} (ha : MAlg w a) : minted w a.output := minted_of_deepExprs (MAlg.output ha)

/-- The opened expressions of a minted algorithm. -/
theorem minted_opens {a : Algorithm} (ha : MAlg w a) : minted w a.opens := minted_of_deepExprs (MAlg.opens ha)

/-- The properties of a minted algorithm. -/
theorem minted_props {a : Algorithm} (ha : MAlg w a) : minted w a.props :=
  fun _ hp => deepProp_of_alg (HeapInsertionProbeSettles.deepProps_mem (MAlg.props ha) hp)

/-- The parent scope of a minted algorithm. -/
theorem minted_parent {a : Algorithm} (ha : MAlg w a) : minted w a.parent := by
  intro sc hsc
  have h := MAlg.parent ha
  rw [hsc] at h
  exact h

/-- The user algorithm a one-branch flat-binder family stands for is minted with the family. -/
theorem flatBinderUserEquivalent_minted {a : Algorithm} (ha : MAlg w a) : minted w (flatBinderUserEquivalent? a) := by
  intro b hb
  unfold flatBinderUserEquivalent? at hb
  split at hb
  · rename_i branch _
    split at hb
    · cases hb
      have hw := childOf_minted ha (branch_body_minted ha.2.2.1)
      exact ⟨MAlg.parent hw, MAlg.opens hw, MAlg.props hw, MAlg.output hw⟩
    · cases hb
  · cases hb

/-- The written arguments of a lexical dot call: its receiver, then its extra arguments. -/
theorem prepareLexicalDotCallArgs_minted {receiver : Expr} {extraArgs : Option OutputBundle} (hr : minted w receiver)
    (he : minted w extraArgs) : minted w (prepareLexicalDotCallArgs receiver extraArgs) := by
  intro x hx
  simp only [prepareLexicalDotCallArgs, List.singleton_append, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hr
  · cases extraArgs with
    | none => simp at hx
    | some xs => exact he xs rfl x hx

/-- The operand under a run of written spread layers. -/
theorem peelSequenceSpreadLayers_minted {e : Expr} {n : Nat} (h : minted w e) :
    minted w (peelSequenceSpreadLayers e n).fst := by
  induction e, n using peelSequenceSpreadLayers.induct with
  | case1 operand n ih =>
    rw [peelSequenceSpreadLayers]
    exact ih h
  | case2 e n hne =>
    rw [peelSequenceSpreadLayers.eq_2 _ _ hne]
    exact h

/-- The member a dot edge selects is minted with the receiver's algorithm. -/
theorem selectDotEdge_minted {ctx : EvalCtx} {target : Expr} {name : Ident} {o : Option Algorithm}
    (ho : minted w o) : minted w (selectDotEdge ctx target name o) := by
  intro x hx
  unfold selectDotEdge at hx
  split at hx
  · cases hx; trivial
  · rename_i targetAlg
    have ha : MAlg w targetAlg := ho targetAlg rfl
    split at hx
    · rename_i p hp
      split at hx
      · cases hx
      · cases hx
        exact ⟨ha, deepProp_of_alg (deep_lookupPropDefAny ha hp)⟩
    · split at hx
      · cases hx
      · cases hx; trivial

/-- The algorithm, owner and binding a value terminal's read is keyed by. -/
theorem terminal_alg_minted {t : AliasTerminal} (h : minted w t) : minted w t.alg := by
  cases t with
  | plain => exact h
  | binding => exact h.2.2
  | runtime => exact h

theorem terminal_ownerOr_minted {t : AliasTerminal} {o : Algorithm} (h : minted w t) (ho : minted w o) :
    minted w (t.ownerOr o) := by
  cases t with
  | binding => exact h.1
  | plain => exact ho
  | runtime => exact ho

theorem terminal_bindingOr_minted {t : AliasTerminal} {b : PropDef} (h : minted w t) (hb : minted w b) :
    minted w (t.bindingOr b) := by
  cases t with
  | binding => exact h.2.1
  | plain => exact hb
  | runtime => exact hb

end Parts

attribute [mint_lemmas] minted_output minted_opens minted_props minted_parent flatBinderUserEquivalent_minted
  prepareLexicalDotCallArgs_minted peelSequenceSpreadLayers_minted selectDotEdge_minted terminal_alg_minted
  terminal_ownerOr_minted terminal_bindingOr_minted

/-- The cells of a `reduce` fold's steps (`EvalBody.evalReduceCounted.chain`): each step appends one Ready
    element cell and one deferred application of the minted reducer under the minted caller. -/
theorem reduceChain_ms {stepAlg : Algorithm} {ctx : EvalCtx} {env : ValEnv} :
    ∀ (items : List CountedResult) (acc : Nat) {w : MintWorld}, minted w stepAlg → minted w ctx →
      MSound w (EvalBody.evalReduceCounted.chain stepAlg ctx env acc items) (fun v r => minted v r)
  | [], acc, w, _, _ => by
    unfold EvalBody.evalReduceCounted.chain
    exact MSound.pure _ trivial
  | item :: rest, acc, w, hs, hc => by
    unfold EvalBody.evalReduceCounted.chain
    refine MSound.bind (allocateAs_msound .supplied (w := w) (susp := .ready (countedSequenceCallbackItem item)) trivial)
      (fun v e hle he => ?_)
    subst he
    refine MSound.bind (allocateAs_msound .supplied (w := w) ⟨hs, ?_, hc⟩) (fun u st hle' hu => ?_)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨trivial, fun _ h => nomatch h⟩
    subst hu
    exact reduceChain_ms rest st hs hc

/-- The shape of a stored invocation in a heap of minted cells. -/
theorem shapeAt_minted {w : MintWorld} {s : EvalState} (h : CellsMinted w s) (a : Nat) :
    minted w (NeedPlan.shapeAt? s.needs a) := by
  intro shape hs
  unfold NeedPlan.shapeAt? at hs
  split at hs
  · rename_i cell hcell
    exact ofSuspension_full hs (h.cell hcell).1
  · cases hs

/-- The suspension of a stored cell of a described heap. -/
theorem cellSuspension_minted {w : MintWorld} {s : EvalState} (h : CellsMinted w s) (i : Nat) :
    minted w ((s.needs[i]?).map NeedCell.suspension) := by
  intro susp hs
  cases hc : s.needs[i]? with
  | none => rw [hc] at hs; cases hs
  | some c =>
    rw [hc] at hs
    cases hs
    exact (h.cell hc).1

theorem cellSuspension_minted_of_inv {w : MintWorld} {s : EvalState} (h : MInv w s) (i : Nat) :
    minted w ((s.needs[i]?).map NeedCell.suspension) :=
  cellSuspension_minted h.cells i

theorem shapeAt_minted_of_inv {w : MintWorld} {s : EvalState} (h : MInv w s) (a : Nat) :
    minted w (NeedPlan.shapeAt? s.needs a) :=
  shapeAt_minted h.cells a

/-- Written comparison links: the list contract and the deep one agree. -/
theorem minted_of_deepLinks {w : MintWorld} : ∀ {ls : List ComparisonLink}, deepLinks (mintedLevel w) ls → minted w ls
  | [], _ => fun _ h => nomatch h
  | ⟨_, _⟩ :: _, h => by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact minted_of_deepLinks h.2 y hy

attribute [mint_lemmas] shapeAt_minted shapeAt_minted_of_inv cellSuspension_minted cellSuspension_minted_of_inv
  minted_of_deepLinks

/-- The two numeric folds of `min` and `max` read and change no state. -/
theorem minLoop_ms : ∀ (xs : List Int) (m : Int) {w : MintWorld},
    MSound w (evalMinCounted.minLoop xs m) (fun v x => minted v x)
  | [], m, w => by
    unfold evalMinCounted.minLoop
    exact MSound.pure _ trivial
  | n :: rest, m, w => by
    unfold evalMinCounted.minLoop
    exact minLoop_ms rest _

theorem maxLoop_ms : ∀ (xs : List Int) (m : Int) {w : MintWorld},
    MSound w (evalMaxCounted.maxLoop xs m) (fun v x => minted v x)
  | [], m, w => by
    unfold evalMaxCounted.maxLoop
    exact MSound.pure _ trivial
  | n :: rest, m, w => by
    unfold evalMaxCounted.maxLoop
    exact maxLoop_ms rest _

/-- The numbers of a numeric sequence builtin's items: a list of integers, read without the state. -/
theorem collectSingleAtomicNumbers_ms (b : Builtin) : ∀ (index : Nat) (items : List Result) {w : MintWorld},
    MSound w (collectSingleAtomicNumbers b index items) (fun v x => minted v x)
  | _, [], w => by
    unfold collectSingleAtomicNumbers
    exact MSound.pure _ (fun _ h => nomatch h)
  | index, item :: rest, w => by
    unfold collectSingleAtomicNumbers
    split
    · exact MSound.bind (collectSingleAtomicNumbers_ms b (index + 1) rest)
        (fun v _ _ _ => MSound.pure _ (fun _ _ => trivial))
    · exact MSound.error _

/-- The call items of a sequence builtin's resolved arguments. -/
theorem collectSequenceCallableCallItems_minted {w : MintWorld} {args : List ResolvedArgumentAlgorithm}
    (h : minted w args) : minted w (collectSequenceCallableCallItems args) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact ⟨h a ha, fun _ e => nomatch e⟩

/-- An option's value, or the minted default. -/
theorem minted_getD {w : MintWorld} {α : Type} [Minted α] {o : Option α} {d : α} (ho : minted w o)
    (hd : minted w d) : minted w (o.getD d) := by
  cases o with
  | none => exact hd
  | some x => exact ho x rfl

/-- A stage's callback control names its cell only. -/
theorem callbackSlot_minted {w : MintWorld} (slot : ResolvedArgumentAlgorithm) :
    minted w (LazyList.callbackSlot slot) := trivial

attribute [mint_lemmas] collectSequenceCallableCallItems_minted minted_getD callbackSlot_minted

attribute [ms_spec] reduceChain_ms minLoop_ms maxLoop_ms collectSingleAtomicNumbers_ms

/-! ## Static lookups and navigation -/

/-- The head of a minted context's call stack, and the rest of it, are minted. -/
theorem fwd_callStack_head {w : MintWorld} {ctx : EvalCtx} {head : Algorithm} {tail : List Algorithm}
    (hc : minted w ctx) (h : ctx.callStack = head :: tail) : minted w head ∧ minted w tail :=
  ⟨hc.1 head (h ▸ List.mem_cons_self ..), fun x hx => hc.1 x (h ▸ List.mem_cons_of_mem _ hx)⟩

/-- The parent scope of a minted algorithm is minted. -/
theorem fwd_parent {w : MintWorld} {a : Algorithm} {sc : ScopeCtx} (ha : minted w a) (h : a.parent = some sc) :
    minted w sc := by
  have := MAlg.parent ha; rw [h] at this; exact this

/-- The head scope of a minted context is minted. -/
theorem fwd_headScope {w : MintWorld} {ctx : EvalCtx} {sc : ScopeCtx} (hc : minted w ctx)
    (h : ctx.headScope = some sc) : minted w sc := by
  have := hc.2; rw [h] at this; exact this

/-- A structural parent lookup from a minted scope selects a minted binding. -/
theorem fwd_lookupInParentsStructural {w : MintWorld} {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : minted w sc) (hr : lookupInParentsStructuralProperty sc name = some r) : minted w r :=
  dres_lookupInParentsStructuralProperty (c := mintedLevel w) h hr

attribute [mint_fwd] fwd_callStack_head fwd_parent fwd_headScope fwd_lookupInParentsStructural

/-- The head of a minted expression's static path is minted (its steps are names). -/
theorem staticAliasPath_minted {w : MintWorld} {e : Expr} (he : minted w e) : minted w e.staticAliasPath? := by
  intro x hx
  obtain ⟨head, steps⟩ := x
  exact ⟨deep_staticAliasPath_head (c := mintedLevel w) he hx, fun _ _ => trivial⟩

attribute [mint_lemmas] staticAliasPath_minted

/-- The lexical selection keeps the world and selects a minted binding. -/
theorem lookupLexicalPropertyRaw_ms {w : MintWorld} {a : Algorithm} {name : Ident} {ctx : EvalCtx}
    (ha : minted w a) (hc : minted w ctx) :
    MSound w (lookupLexicalPropertyRaw a name ctx) (fun v r => minted v r) :=
  MSound.conseq (lookupRaw_msound ha hc) (fun _ _ _ h => by obtain ⟨rfl, h⟩ := h; exact h)

/-- An open-property lookup keeps the world and selects a minted binding, if any. -/
theorem lookupOpenProperties_ms {w : MintWorld} {a : Algorithm} {name : Ident} {ctx : EvalCtx}
    (ha : minted w a) (hc : minted w ctx) :
    MSound w (lookupOpenProperties a name ctx) (fun v r => minted v r) :=
  MSound.conseq (msound_keeps (HeapInsertionProbeSettles.inert_stateFree (MemberSettled.sf_lookupOpenProperties a name ctx))
      (dPost_lookupOpenProperties (c := mintedLevel w) ha hc) w)
    (fun _ _ _ h => by obtain ⟨rfl, h⟩ := h; exact h)

/-- An open-property lookup along a minted parent chain keeps the world and selects a minted binding. -/
theorem lookupOpenPropertiesInParentChain_ms {w : MintWorld} {sc : ScopeCtx} {name : Ident} {ctx : EvalCtx}
    (hsc : minted w sc) (hc : minted w ctx) :
    MSound w (lookupOpenPropertiesInParentChain sc name ctx) (fun v r => minted v r) :=
  MSound.conseq (msound_keeps (HeapInsertionProbeSettles.inert_stateFree (MemberSettled.sf_lookupOpenPropertiesInParentChain name ctx sc))
      (dPost_lookupOpenPropertiesInParentChain (c := mintedLevel w) hc sc hsc) w)
    (fun _ _ _ h => by obtain ⟨rfl, h⟩ := h; exact h)

/-- An open-property lookup along a minted algorithm's chain keeps the world and selects a minted binding. -/
theorem lookupOpenPropertiesInChain_ms {w : MintWorld} {a : Algorithm} {name : Ident} {ctx : EvalCtx}
    (ha : minted w a) (hc : minted w ctx) :
    MSound w (lookupOpenPropertiesInChain a name ctx) (fun v r => minted v r) :=
  MSound.conseq (msound_keeps (HeapInsertionProbeSettles.inert_stateFree (MemberSettled.sf_lookupOpenPropertiesInChain a name ctx))
      (dPost_lookupOpenPropertiesInChain (c := mintedLevel w) ha hc) w)
    (fun _ _ _ h => by obtain ⟨rfl, h⟩ := h; exact h)

attribute [ms_spec] lookupLexicalPropertyRaw_ms lookupOpenProperties_ms lookupOpenPropertiesInParentChain_ms
  lookupOpenPropertiesInChain_ms

/-- **NAVIGATION** from a minted receiver, given minted structure answers, selects a minted binding. -/
theorem nav_dm (resolve : EvalRec → Algorithm → EvalCtx → EvalM (Option Algorithm))
    (hr : ∀ a c, Sequential (fun r => resolve r a c)) (ctx : EvalCtx) (err : Error) (value : Algorithm)
    (last : Option ResolvedProperty) (name : String) (steps : List Ident) {w : MintWorld} {s : EvalState}
    (hres : ∀ v a t, w.Le v → MInv v t → minted v a → minted v ctx →
      DialogueMinted (fun v o => minted v o) v ((hr a ctx) t).1)
    (hs : MInv w s) (hv : minted w value) (hc : minted w ctx) (hl : minted w last) :
    DialogueMinted (fun v o => minted v o) w
      ((Proofs.KatLang.aliasStepNavigateWith resolve hr ctx err value last name steps) s).1 :=
  nav_dialogue_minted resolve hr ctx err (base := w) (fun v a t hle ht ha hc => hres v a t hle ht ha hc)
    steps w value last name s (MintWorld.Le.refl w) hs hv hc hl

attribute [dm_spec] nav_dm

/-! ## Helper witnesses -/

set_option maxHeartbeats 4000000 in
/-- **SUPPLY FORMATION.** Every request of `NeedSupply.form` over minted written slots meets its contract, given
    the contract of the spread capability; the formed supply is minted. -/
theorem form_dm (spread : EvalRec → NeedSupply.SpreadEval)
    (hs : ∀ e ctx v, Sequential (fun r => spread r e ctx v)) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (args : OutputBundle) {w : MintWorld} {s : EvalState},
      (∀ e c v u t, w.Le u → MInv u t → minted u e → minted u c →
        DialogueMinted (fun u x => minted u x) u ((hs e c v) t).1) →
      MInv w s → minted w ctx → minted w args →
      DialogueMinted (fun u x => minted u x) w ((Proofs.KatLang.NeedSupply.form spread hs ctx env args) s).1
  | [], w, s, _, hst, _, _ => by
    dm_open
    dm_tac
  | e :: rest, w, s, hsp, hst, hc, ha => by
    have ih := @form_dm spread hs ctx env rest
    dm_open
    dm_tac

attribute [dm_spec] form_dm


set_option maxHeartbeats 4000000 in
/-- **OUTPUT ROWS, LEFT TO RIGHT.** Every request of `OutputRows.formLeftToRight` over minted rows meets its
    contract, given the contract of the row former; the formed rows are minted. -/
theorem formLeftToRight_dm (form : EvalRec → Expr → EvalM (List Result)) (h : ∀ e, Sequential (fun r => form r e)) :
    ∀ (rows : List Expr) {w : MintWorld} {s : EvalState},
      (∀ e u t, w.Le u → MInv u t → minted u e → DialogueMinted (fun u x => minted u x) u ((h e) t).1) →
      minted w rows → MInv w s →
      DialogueMinted (fun u x => minted u x) w ((Proofs.KatLang.OutputRows.formLeftToRight form h rows) s).1
  | [], w, s, _, _, hs => by dm_open; dm_tac
  | e :: rest, w, s, hf, hr, hs => by
    have ih := @formLeftToRight_dm form h rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **WHILE-ROUND DISCOVERY.** Every request of `WhileRound.discover` over minted rows meets its contract, given
    the contract of the row former. -/
theorem whileDiscover_dm (form : EvalRec → Expr → EvalM (List Result)) (h : ∀ e, Sequential (fun r => form r e)) :
    ∀ (rows : List Expr) {w : MintWorld} {s : EvalState},
      (∀ e u t, w.Le u → MInv u t → minted u e → DialogueMinted (fun u x => minted u x) u ((h e) t).1) →
      minted w rows → MInv w s →
      DialogueMinted (fun u x => minted u x) w ((Proofs.KatLang.WhileRound.discover form h rows) s).1
  | [], w, s, _, _, hs => by dm_open; dm_tac
  | e :: rest, w, s, hf, hr, hs => by
    have ih := @whileDiscover_dm form h rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **SPREAD LAYERS.** Every request of `peelSpreadLayers` meets its contract, given that of the forcing
    capability. -/
theorem peelSpreadLayers_dm (force : EvalRec → Result → EvalM Result) (hf : ∀ v, Sequential (fun r => force r v)) :
    ∀ (layers : Nat) (value : Result) {w : MintWorld} {s : EvalState},
      (∀ v u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u ((hf v) t).1) → MInv w s →
      DialogueMinted (fun u x => minted u x) w ((Proofs.KatLang.peelSpreadLayers force hf layers value) s).1
  | 0, value, w, s, hc, hs => by dm_open; dm_tac
  | .succ n, value, w, s, hc, hs => by
    have ih := @peelSpreadLayers_dm force hf n
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **PREPARED OUTPUT ROWS.** The row collector of `evalOutputRowsPreparedCore` over minted rows in a minted
    context: every request meets its contract and the collected values are minted. -/
theorem outputRowsCollect_dm (rowCtx : EvalCtx) (env : ValEnv) :
    ∀ (rows : List Expr) (acc : List Result) (emitted : Nat) {w : MintWorld} {s : EvalState},
      minted w rowCtx → minted w rows → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.EvalBody.evalOutputRowsPreparedCore.collect rowCtx env rows acc emitted) s).1
  | [], acc, emitted, w, s, _, _, hs => by dm_open; dm_tac
  | e :: rest, acc, emitted, w, s, hc, hr, hs => by
    have ih := @outputRowsCollect_dm rowCtx env rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **EXPLICIT SEQUENCE ROW SLOTS.** The row collector of `evalExplicitSequenceValueRowSlots` over minted rows in
    a minted context. -/
theorem rowSlotsCollect_dm (rowCtx : EvalCtx) (env : ValEnv) :
    ∀ (rows : List Expr) (acc : List Result) {w : MintWorld} {s : EvalState},
      minted w rowCtx → minted w rows → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.EvalBody.evalExplicitSequenceValueRowSlots.collect rowCtx env rows acc) s).1
  | [], acc, w, s, _, _, hs => by dm_open; dm_tac
  | e :: rest, acc, w, s, hc, hr, hs => by
    have ih := @rowSlotsCollect_dm rowCtx env rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **LIST LITERALS.** The element collector of `evalListLiteralCounted` over minted elements in a minted
    context. -/
theorem listLiteralCollect_dm (ctx : EvalCtx) (env : ValEnv) :
    ∀ (elements : List Expr) (acc : List Result) {w : MintWorld} {s : EvalState},
      minted w ctx → minted w elements → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.EvalBody.evalListLiteralCounted.collect ctx env elements acc) s).1
  | [], acc, w, s, _, _, hs => by dm_open; dm_tac
  | e :: rest, acc, w, s, hc, hr, hs => by
    have ih := @listLiteralCollect_dm ctx env rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **FILTER.** The loop of `evalFilterCounted` with a minted predicate in a minted context. -/
theorem filterLoop_dm (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) (index : Nat) {w : MintWorld} {s : EvalState},
      MAlg w predicateAlg → minted w ctx → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.EvalBody.evalFilterCounted.filterLoop predicateAlg ctx env index items) s).1
  | [], index, w, s, _, _, hs => by dm_open; dm_tac
  | item :: rest, index, w, s, ha, hc, hs => by
    have ih := @filterLoop_dm predicateAlg ctx env rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **MAP.** The loop of `evalMapCounted` with a minted transform in a minted context. -/
theorem mapLoop_dm (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) {w : MintWorld} {s : EvalState},
      MAlg w transformAlg → minted w ctx → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.EvalBody.evalMapCounted.mapLoop transformAlg ctx env items) s).1
  | [], w, s, _, _, hs => by dm_open; dm_tac
  | item :: rest, w, s, ha, hc, hs => by
    have ih := @mapLoop_dm transformAlg ctx env rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **PREPARED SUFFIX ARGUMENTS.** `expectPreparedSequenceBuiltinSuffixArgAt` over minted prepared arguments,
    given the contract of its continuation. -/
theorem expectPrepared_dm {α : Type} [Minted α] (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (xs : List PreparedSequenceBuiltinSuffixArg) (i : Nat) (kind : SequenceBuiltinSuffixArgKind)
    (f : EvalRec → SequenceBuiltinSuffixArgDescriptor → PreparedSequenceBuiltinSuffixArg → EvalM α)
    (hf : ∀ d x, Sequential (fun r => f r d x)) {w : MintWorld} {s : EvalState}
    (hcb : ∀ d x u t, w.Le u → MInv u t → minted u x → DialogueMinted (fun u y => minted u y) u ((hf d x) t).1)
    (hxs : minted w xs) (hs : MInv w s) :
    DialogueMinted (fun u y => minted u y) w
      ((Proofs.KatLang.expectPreparedSequenceBuiltinSuffixArgAt b ds xs i kind f hf) s).1 := by
  dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **SEQUENCE BUILTIN CONTROLS.** The control preparation of `bindSequenceBuiltinArguments` over minted call
    items in a minted context. -/
theorem prepareControls_dm (b : Builtin) (ctx : EvalCtx) :
    ∀ (descriptors : List SequenceBuiltinSuffixArgDescriptor) (items : List CallableCallItem) {w : MintWorld}
      {s : EvalState}, minted w ctx → minted w items → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.EvalBody.bindSequenceBuiltinArguments.prepareControls b ctx descriptors items) s).1
  | [], [], w, s, _, _, hs => by dm_open; dm_tac
  | [], _ :: _, w, s, _, _, hs => by dm_open; dm_tac
  | _ :: _, [], w, s, _, _, hs => by dm_open; dm_tac
  | d :: ds, item :: rest, w, s, hc, hi, hs => by
    have ih := @prepareControls_dm b ctx ds
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **REPEAT.** The repeat loop of `applyBuiltinCounted` over minted cells with a minted step. -/
theorem repeatLoop_dm (ctx : EvalCtx) (env : ValEnv) (step : ResolvedArgumentAlgorithm) (stepName : String) :
    ∀ (remaining : Nat) (cells : List NeedSupply.Sourced) {w : MintWorld} {s : EvalState},
      minted w ctx → minted w step → minted w cells → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.EvalBody.applyBuiltinCounted.repeatLoop ctx env step stepName remaining cells) s).1
  | 0, cells, w, s, _, _, _, hs => by dm_open; dm_tac
  | .succ n, cells, w, s, hc, hst, hcl, hs => by
    have ih := @repeatLoop_dm ctx env step stepName n
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **SELECTION.** `selectMany` over minted selectors, given the contracts of its demand and index capabilities. -/
theorem selectMany_dm {α : Type} [Minted α] (demand : EvalRec → α → EvalM Result)
    (hd : ∀ a, Sequential (fun r => demand r a)) (atIndex : EvalRec → Nat → EvalM Result)
    (ha : ∀ n, Sequential (fun r => atIndex r n)) :
    ∀ (selectors : List α) {w : MintWorld} {s : EvalState},
      (∀ a u t, w.Le u → MInv u t → minted u a → DialogueMinted (fun u x => minted u x) u ((hd a) t).1) →
      (∀ n u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u ((ha n) t).1) →
      minted w selectors → MInv w s →
      DialogueMinted (fun u x => minted u x) w ((Proofs.KatLang.selectMany demand hd atIndex ha selectors) s).1
  | [], w, s, _, _, _, hs => by dm_open; dm_tac
  | a :: rest, w, s, h1, h2, hsel, hs => by
    have ih := @selectMany_dm α _ demand hd atIndex ha rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **LAZY DISCOVERY.** `LazyList.discover`, given the contracts of its demand and visit capabilities. -/
theorem lazyDiscover_dm (demand : EvalRec → Nat → EvalM CountedResult) (hd : ∀ a, Sequential (fun r => demand r a))
    (visit : EvalRec → Nat → EvalM Result) (hv : ∀ a, Sequential (fun r => visit r a)) :
    ∀ (candidates : List (Nat × Nat)) (limit : Option Nat) {w : MintWorld} {s : EvalState},
      (∀ a u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u ((hd a) t).1) →
      (∀ a u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u ((hv a) t).1) →
      MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.LazyList.discover demand hd visit hv limit candidates) s).1
  | [], limit, w, s, _, _, hs => by dm_open; dm_tac
  | c :: rest, limit, w, s, h1, h2, hs => by
    have ih := @lazyDiscover_dm demand hd visit hv rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **`List.mapM`.** Over minted inputs and a minted accumulator, given the contract of its step, every request
    meets its contract and the mapped list is minted. -/
theorem mapMLoop_dm {α β : Type} [Minted α] [Minted β] (f : EvalRec → α → EvalM β)
    (hf : ∀ a, Sequential (fun r => f r a)) :
    ∀ (xs : List α) (acc : List β) {w : MintWorld} {s : EvalState},
      (∀ a u t, w.Le u → MInv u t → minted u a → DialogueMinted (fun u y => minted u y) u ((hf a) t).1) →
      minted w xs → minted w acc → MInv w s →
      DialogueMinted (fun u y => minted u y) w ((Proofs.List.mapM.loop f hf xs acc) s).1
  | [], acc, w, s, _, _, _, hs => by dm_open; dm_tac
  | a :: rest, acc, w, s, h1, hx, ha, hs => by
    have ih := @mapMLoop_dm α β _ _ f hf rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **`List.foldlM`.** Over minted inputs from a minted seed, given the contract of its step. -/
theorem foldlM_dm {α β : Type} [Minted α] [Minted β] (f : EvalRec → β → α → EvalM β)
    (hf : ∀ b a, Sequential (fun r => f r b a)) :
    ∀ (xs : List α) (b : β) {w : MintWorld} {s : EvalState},
      (∀ b a u t, w.Le u → MInv u t → minted u b → minted u a →
        DialogueMinted (fun u y => minted u y) u ((hf b a) t).1) →
      minted w xs → minted w b → MInv w s →
      DialogueMinted (fun u y => minted u y) w ((Proofs.List.foldlM f hf b xs) s).1
  | [], b, w, s, _, _, _, hs => by dm_open; dm_tac
  | a :: rest, b, w, s, h1, hx, hb, hs => by
    have ih := @foldlM_dm α β _ _ f hf rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **`List.forM`.** Over minted inputs, given the contract of its step. -/
theorem forM_dm {α : Type} [Minted α] (f : EvalRec → α → EvalM PUnit) (hf : ∀ a, Sequential (fun r => f r a)) :
    ∀ (xs : List α) {w : MintWorld} {s : EvalState},
      (∀ a u t, w.Le u → MInv u t → minted u a → DialogueMinted (fun _ _ => True) u ((hf a) t).1) →
      minted w xs → MInv w s →
      DialogueMinted (fun _ _ => True) w ((Proofs.List.forM xs f hf) s).1
  | [], w, s, _, _, hs => by dm_open; dm_tac
  | a :: rest, w, s, h1, hx, hs => by
    have ih := @forM_dm α _ f hf rest
    dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **RETAINED SLICES.** Every static reference read of `retainedCellSlice?` meets its contract; the retained
    slice is a list of addresses. -/
theorem retainedCellSlice_dm :
    ∀ (fuel address : Nat) {w : MintWorld} {s : EvalState}, MInv w s →
      DialogueMinted (fun u x => minted u x) w ((Proofs.KatLang.EvalBody.retainedCellSlice? fuel address) s).1
  | 0, address, w, s, hs => by dm_open; dm_tac
  | .succ n, address, w, s, hs => by
    have ih := @retainedCellSlice_dm n
    dm_open; dm_tac

attribute [dm_spec] selectMany_dm

set_option maxHeartbeats 4000000 in
/-- **POSITIONAL SELECTION.** `selectPositionsWith` over minted selectors, given the contracts of its demand,
    position and read capabilities. -/
theorem selectPositionsWith_dm {α : Type} [Minted α] (demand : EvalRec → α → EvalM Result)
    (hd : ∀ a, Sequential (fun r => demand r a)) (positionAt : EvalRec → Nat → EvalM (Option Result))
    (hp : ∀ a, Sequential (fun r => positionAt r a)) (read : EvalRec → Result → EvalM Result)
    (hr : ∀ v, Sequential (fun r => read r v)) (selectors : List α) {w : MintWorld} {s : EvalState}
    (h1 : ∀ a u t, w.Le u → MInv u t → minted u a → DialogueMinted (fun u x => minted u x) u ((hd a) t).1)
    (h2 : ∀ n u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u ((hp n) t).1)
    (h3 : ∀ v u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u ((hr v) t).1)
    (hsel : minted w selectors) (hs : MInv w s) :
    DialogueMinted (fun u x => minted u x) w
      ((Proofs.KatLang.selectPositionsWith demand hd positionAt hp read hr selectors) s).1 := by
  dm_open; dm_tac

set_option maxHeartbeats 4000000 in
/-- **VIEW SELECTION.** `selectViewWith` over minted selectors, given the contracts of its demand, cell and
    cell-demand capabilities. -/
theorem selectViewWith_dm {α : Type} [Minted α] (demand : EvalRec → α → EvalM Result)
    (hd : ∀ a, Sequential (fun r => demand r a)) (cellsOf : EvalRec → EvalM (List NeedSupply.Sourced))
    (hc : Sequential (fun r => cellsOf r)) (demandCell : EvalRec → Nat → EvalM Result)
    (hdc : ∀ a, Sequential (fun r => demandCell r a)) (selectors : List α) {w : MintWorld} {s : EvalState}
    (h1 : ∀ a u t, w.Le u → MInv u t → minted u a → DialogueMinted (fun u x => minted u x) u ((hd a) t).1)
    (h2 : ∀ u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u (hc t).1)
    (h3 : ∀ n u t, w.Le u → MInv u t → DialogueMinted (fun u x => minted u x) u ((hdc n) t).1)
    (hsel : minted w selectors) (hs : MInv w s) :
    DialogueMinted (fun u x => minted u x) w
      ((Proofs.KatLang.selectViewWith demand hd cellsOf hc demandCell hdc selectors) s).1 := by
  dm_open; dm_tac

attribute [dm_spec] formLeftToRight_dm whileDiscover_dm peelSpreadLayers_dm outputRowsCollect_dm rowSlotsCollect_dm
  listLiteralCollect_dm filterLoop_dm mapLoop_dm expectPrepared_dm prepareControls_dm repeatLoop_dm
  lazyDiscover_dm mapMLoop_dm foldlM_dm forM_dm retainedCellSlice_dm selectPositionsWith_dm selectViewWith_dm

end KatLang.ActivationChainWalk
