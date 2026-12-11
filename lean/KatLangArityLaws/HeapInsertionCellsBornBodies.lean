import KatLangArityLaws.HeapInsertionCellsBornLookup

/-!
# Birth and activation bounds through public root dispatch (ledger E-18.11)

Prepared output records the algorithm activation before any row runs. The row loop carries its
bounds across spread and ordinary rows. Counted expression dispatch, zero-argument dispatch,
callee resolution and the count consumer pass those bounds to their recursive requests. Both
lexical lookups are covered on every route of the selection: a miss in the head reaches the
enclosing levels and the opens (`HeapInsertionCellsBornLookup.lean`). The alias-target wrappers, the call's alias normalization, the user arm
of the supplied dispatch over a nonempty supply and the unary, binary and comparison operators
pass bounded inputs to their recursive requests. A user head of distinct fixed and collecting names transports the
supplied cells and allocates its collectors before passing the binding context to the body.
Collection-item demand preserves the bounds on both VALUE and alias-projection outcomes. A
supplied VALUE passes its receiver and caller bounds through each link route.
The recursive VALUE demand (`demandNeedRecursive_keeps`) covers every address and every cell: a recorded
outcome, an evaluating cell, and a suspended cell's two writes around its computation, which is a Ready
value, a written expression or its invocation plan, a collector's materialization or a deferred
application. Every collection binder (`bindSequenceBuiltinArguments_keeps`) covers the arity gate, the
retained-collector probe on a hit and on a miss, the item demand, the controls and each return.
The alias's static path keeps the enclosing visits. Its runtime route can allocate a binding cell,
project it while serving the reader, and continue the chase with the published identity. Both writes
of the CALLABLE shell preserve the heap invariant. The zero-argument property access
(`evalZeroArgPropertyAccessCounted_keeps`) covers every request: an exported binding's detached and served
evaluation, a refused and an admitted local-only read, and the publication law on a cache hit, a re-entrant
request and an owning request that succeeds or fails, for a read and for an invocation. Its head binds the
empty supply, whatever its patterns (`emptySupply_bsound`). `Covered` specifies the proved domain.
Other user heads over a nonempty supply, the comparison link loop, consumers other than `count` and every other
request outside `Covered` are proved in `BornPassBodies.lean`, by E-5's procedure over the same triple; three
lemmas of the probe are public for it (`rec_of_bounded`, `transparentRetainedCell_bsound`,
`retainedCellSlice_bsound`).
-/

namespace KatLang.HeapInsertionCellsBorn

open EvaluatorCore EvaluatorDialogue AddressInvariant HeapInsertionProbeSettles
open AddressLayer WhileRoundProduction

private abbrev Inputs (c : EvalCall) (s : EvalState) :=
  CallPre c s.needs ∧ CallPreB s.lexicalActivations.size c

private theorem bounds_from_run {c : EvalCall} {rec : EvalRec}
    (h : BSound (Inputs c) (evalStep rec c) (fun x t => CallPostB t.lexicalActivations.size c x))
    {s : EvalState} (hp : bornContract.Pre c s) : BoundsPost c s ((evalStep rec c).runState s) := by
  obtain ⟨ht, hg, hx⟩ := h s hp.1 hp.2
  exact ⟨ht.born, ht.stored, hg.2, hx⟩

private theorem call_bound {rec : EvalRec} (hr : BoundedRec rec) (c : EvalCall) {P : EvalState → Prop}
    (hp : ∀ s, P s → CallPreB s.lexicalActivations.size c) :
    BSound P (rec c) (fun x t => CallPostB t.lexicalActivations.size c x) :=
  (call_bounded hr c hp).post (fun _ _ h => h.2)

private theorem checkedBody (a : Algorithm) {P : EvalState → Prop} :
    BSound P (ActivatedBody.check a) (fun _ _ => True) := by
  unfold ActivatedBody.check
  split
  · exact BSound.error _
  · exact BSound.pure _ (fun _ _ => trivial)

/-- Body entry keeps old cells under the original heap and the extended activation prefix. -/
private theorem enter_body {a : Algorithm} {ctx : EvalCtx} {env : ValEnv} {P : EvalState → Prop}
    (hp : ∀ s, P s → (HeapAddressValidity.ValidCtx s.needs ctx ∧ VEV s.needs env) ∧
      BAlg s.lexicalActivations.size a ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (enterAlgorithmBody a ctx env) (fun entered t => BCtx t.lexicalActivations.size entered) := by
  intro s hs ps
  have he := enter_run a ctx env s
  have hn := (entered_state a ctx env s).1
  have head := OwnerContextStability.entered_prefix a ctx env s
  have hv := enterAlgorithmBody_spec (a := a) (ctx := ctx) (env := env)
    (P := fun h => HeapAddressValidity.ValidCtx h ctx ∧ VEV h env) (fun _ h => h)
    (hmono_ctx_env ctx env) s hs.inv (hp s ps).1
  rw [he] at hv ⊢
  refine ⟨⟨hv.1, ?_, ?_⟩, ⟨hv.2.1, head.size_le⟩, ?_⟩
  · intro addr cell hc
    exact BornSusp.mono head (hs.born addr cell (hn ▸ hc))
  · intro addr cell hc
    exact Bnd.mono head.size_le cell (hs.stored addr cell (hn ▸ hc))
  · intro x hx
    cases hx
    exact enter_bnd (hp s ps).2.1 (hp s ps).2.2 he

theorem evalAlgOutputPreparedCore_keeps : bornContract.BodyAt (fun c =>
    ∃ a ctx env, c = .evalAlgOutputPreparedCore a ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.evalAlgOutputPreparedCore a ctx env
  have mono := gmono_pre c
  have read : BSound (Inputs c) (do
      ActivatedBody.check a
      let entered ← enterAlgorithmBody a ctx env
      rec.evalOutputRowsPreparedCore a.output entered env) (fun _ _ => True) := by
    refine BSound.bind (checkedBody a) mono (fun _ => ?_)
    refine BSound.bind (enter_body (fun _ h => h.1)) (mono.and (fun _ _ _ _ => trivial)) (fun entered => ?_)
    exact call_bound hr (.evalOutputRowsPreparedCore a.output entered env)
      (fun _ h => ⟨bExprs_mem h.1.1.2.1.output, h.2⟩)
  cases a <;> first | exact read | exact BSound.error _

private theorem collect_rows {rec : EvalRec} (hr : BoundedRec rec) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (rows : List Expr) (acc : List Result) (n : Nat) {P : EvalState → Prop}, GMono P →
      (∀ s, P s → bnd s.lexicalActivations.size rows ∧ BCtx s.lexicalActivations.size ctx) →
      BSound P (EvalBody.evalOutputRowsPreparedCore.collect rec ctx env rows acc n) (fun _ _ => True)
  | [], _, _, _, _, _ => BSound.pure _ (fun _ _ => trivial)
  | e :: rows, acc, n, P, mono, bounds => by
    unfold EvalBody.evalOutputRowsPreparedCore.collect
    refine BSound.bind ((call_bound hr (.evalCounted e ctx env)
      (fun s ps => ⟨(bounds s ps).1 e List.mem_cons_self, (bounds s ps).2⟩)).nested mono) mono (fun out => ?_)
    have rest (xs : List Result) (m : Nat) : BSound (fun s => P s ∧ CallPostB s.lexicalActivations.size
        (.evalCounted e ctx env) out)
        (EvalBody.evalOutputRowsPreparedCore.collect rec ctx env rows xs m) (fun _ _ => True) :=
      collect_rows hr ctx env rows xs m (mono.and (fun _ _ _ _ => ⟨trivial, trivial⟩))
        (fun s h => ⟨fun x hx => (bounds s h.1).1 x (List.mem_cons_of_mem _ hx), (bounds s h.1).2⟩)
    split <;> exact rest _ _

theorem evalOutputRowsPreparedCore_keeps : bornContract.BodyAt (fun c =>
    ∃ rows ctx env, c = .evalOutputRowsPreparedCore rows ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨rows, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  exact collect_rows hr ctx env rows [] 0 (gmono_pre _) (fun _ h => h.2)

private theorem bsound_withCtx {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop} {m : EvalM α}
    (mono : GMono P) (msg : String) (hm : BSound P m Q) : BSound P (withCtx msg m) Q := by
  unfold withCtx
  refine BSound.bind hm.attempt mono (fun r => ?_)
  cases r with
  | ok x => exact BSound.pure x (fun _ ps => ps.2 x rfl)
  | error _ => exact BSound.error _

theorem resolveCalleeAlg_keeps : bornContract.BodyAt (fun c => ∃ f ctx, c = .resolveCalleeAlg f ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨f, ctx, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  have usual := call_bound hr (.resolveAlg f ctx) (P := Inputs (.resolveCalleeAlg f ctx)) (fun _ h => h.2)
  cases f <;> first | exact usual | skip
  rename_i receiver name fallback args
  let f := Expr.dotMember receiver name fallback args
  let c := EvalCall.resolveCalleeAlg f ctx
  refine BSound.bind (call_bound hr (.projectNeedStructuralMember f ctx) (fun _ h => h.2))
    (gmono_pre c) (fun sel => ?_)
  cases sel with
  | none => exact BSound.error _
  | some a => exact call_bound hr (.resolveAliasTarget a ctx) (fun _ h => ⟨h.2 a rfl, h.1.2.2⟩)

theorem evalCallCountedExpr_keeps : bornContract.BodyAt (fun c =>
    ∃ f args ctx env, c = .evalCallCountedExpr f args ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨f, args, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.evalCallCountedExpr f args ctx env
  let P := Inputs c
  have mono : GMono P := gmono_pre c
  let ordinary := do
    let callee ← withCtx (CtxMsg.call f) (rec.resolveCalleeAlg f ctx)
    withCtx (CtxMsg.call f) (rec.evalResolvedCallCounted callee args ctx env (openExprName f) (.written f ctx))
  have normal : BSound P ordinary (fun _ _ => True ∧ True) := by
    refine BSound.bind (bsound_withCtx mono _ (call_bound hr (.resolveCalleeAlg f ctx)
      (fun _ h => ⟨h.2.1, h.2.2.2⟩))) mono (fun callee => ?_)
    apply bsound_withCtx (mono.and (fun _ _ g h => Bnd.mono g.2 callee h))
    exact call_bound hr (.evalResolvedCallCounted callee args ctx env (openExprName f) (.written f ctx))
      (fun _ h => ⟨h.2, h.1.2.2.1, h.1.2.2.2, h.1.2.1, h.1.2.2.2⟩)
  show BSound P (EvalBody.evalCallCountedExpr rec f args ctx env) _
  unfold EvalBody.evalCallCountedExpr
  split
  · rename_i receiver fallback edge
    refine BSound.bind (bsound_withCtx mono _ (call_bound hr (.algorithmIntrinsicRoute receiver ctx)
      (fun _ h => ⟨(linkEdge_bnd edge h.2.1).1, h.2.2.2⟩))) mono (fun b => ?_)
    have mb : GMono (fun s => P s ∧ CallPostB s.lexicalActivations.size (.algorithmIntrinsicRoute receiver ctx) b) :=
      mono.and (fun _ _ _ _ => trivial)
    split
    · refine BSound.bind (bsound_withCtx mb _ (call_bound hr (.algorithmCalleeOf receiver ctx env)
        (fun _ h => ⟨(linkEdge_bnd edge h.1.2.1).1, h.1.2.2.2⟩))) mb (fun v => ?_)
      apply bsound_withCtx (mb.and (fun _ _ g h => Bnd.mono g.2 v h))
      exact call_bound hr (.evalResolvedCallCounted v.1 args ctx env v.2.1 (.cell v.2.2))
        (fun _ h => ⟨h.2.1, h.1.1.2.2.1, h.1.1.2.2.2, trivial⟩)
    · exact normal.weaken (fun _ h => h.1)
  · exact normal

private theorem bsound_missingCtx {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop} {m : EvalM α}
    (mono : GMono P) (msg : String) (hm : BSound P m Q) : BSound P (withMissingOutputCtx msg m) Q := by
  unfold withMissingOutputCtx
  refine BSound.bind hm.attempt mono (fun r => ?_)
  split <;> first | exact BSound.error _ | exact BSound.pure _ (fun _ ps => ps.2 _ rfl)

private theorem terminal_bounds {rec : EvalRec} (hr : BoundedRec rec) (t : AliasTerminal)
    (ctx : EvalCtx) (env : ValEnv) {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → bnd s.lexicalActivations.size t ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (EvalBody.terminalAccess rec t ctx env) (fun _ _ => True ∧ True) := by
  unfold EvalBody.terminalAccess withMissingOutputNesting
  refine BSound.bind ((?inner : BSound P _ (fun _ _ => True ∧ True)).attempt) mono (fun r => ?tail)
  case inner =>
    cases t with
    | plain a _ => exact call_bound hr (.evalZeroArgumentDemandOutputCounted a ctx env) hp
    | runtime a _ => exact call_bound hr (.aliasValue a ctx env) hp
    | binding owner binding a _ =>
      exact bsound_missingCtx mono _ (call_bound hr (.evalZeroArgPropertyAccessCounted .lexical owner binding a ctx env _)
        (fun s ps => ⟨(hp s ps).1.1, (hp s ps).1.2.1, (hp s ps).1.2.2, (hp s ps).2⟩))
  case tail =>
    cases r with
    | ok x => exact BSound.pure x (fun _ _ => ⟨trivial, trivial⟩)
    | error _ => exact BSound.error _


/-- Binding one collecting name to an empty supply pushes exactly one empty collector. -/
private theorem singletonBinding (rec : EvalRec) (name : Ident) (s : EvalState) :
    (bindNeedPatterns rec.bindingChannels [.bind name true] []).runState s =
      (.ok (some [(name, s.needs.size)]),
       { s with needs := s.needs.push { suspension := .collector [] } }) := by
  have repeats : needRepeatedNames [.bind name true] = [] := by
    simp [needRepeatedNames, NeedPattern.names]
  simp only [bindNeedPatterns, NeedBinder.bindPatterns, repeats]
  rfl

private theorem emptyBindings_keep {rec : EvalRec} (patterns : List NeedPattern)
    (shape : needAcceptsCardinality patterns 0 = false ∨ ∃ name, patterns = [.bind name true])
    {P : EvalState → Prop} :
    BSound P (bindNeedPatterns rec.bindingChannels patterns []) (fun _ _ => True) := by
  rcases shape with rejected | ⟨name, rfl⟩
  · intro s hs _
    simp only [bindNeedPatterns, NeedBinder.bindPatterns, NeedBinder.bindLevel, NeedBinder.cardinalityGate,
      List.length_nil, rejected, Bool.not_false, ↓reduceIte, Bool.false_eq_true, EvalM.bind_runState]
    exact ⟨hs, Grows.refl _, fun _ _ => trivial⟩
  · intro s hs _
    rw [singletonBinding]
    have h := allocateAs_bsound (role := .supplied) (susp := .collector []) (P := fun _ => True)
      (fun _ _ => ⟨(fun _ h => nomatch h), trivial⟩) s hs trivial
    exact ⟨h.1, h.2.1, fun _ _ => trivial⟩

private theorem bindingCtx_keep (ctx : EvalCtx) (xs : NeedEnv) {P : EvalState → Prop}
    (hc : ∀ s, P s → BCtx s.lexicalActivations.size ctx) :
    BSound P (needBindingContext ctx xs) (fun c s => BCtx s.lexicalActivations.size c) := by
  intro s hs hp
  rw [needBindingContext_run]
  exact ⟨⟨inv_of_fields hs.inv rfl rfl rfl rfl, hs.born, hs.stored⟩, Grows.refl _, fun _ eq => by
    cases eq; exact hc s hp⟩

private theorem patternedZero {rec : EvalRec} (hr : BoundedRec rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (shape : needAcceptsCardinality (a.parameterPatterns.map NeedPattern.ofParameter) 0 = false ∨
      ∃ name, a.parameterPatterns.map NeedPattern.ofParameter = [.bind name true]) :
    BSound (Inputs (.evalZeroArgumentDemandOutputCounted a ctx env)) (do
      let some bindings ← bindNeedPatterns rec.bindingChannels (a.parameterPatterns.map NeedPattern.ofParameter) []
        | throw Error.badArity
      let next ← needBindingContext ctx bindings
      rec.evalAlgOutputCounted a next (ValEnv.shadow env a.params)) (fun _ _ => True ∧ True) := by
  have mono := gmono_pre (.evalZeroArgumentDemandOutputCounted a ctx env)
  refine BSound.bind (emptyBindings_keep _ shape) mono (fun found => ?_)
  cases found with
  | none => exact BSound.error _
  | some xs =>
    refine BSound.bind (bindingCtx_keep ctx xs (fun _ h => h.1.2.2)) (mono.and (fun _ _ _ _ => trivial))
      (fun next => ?_)
    exact call_bound hr (.evalAlgOutputCountedCore a next _) (fun _ h => ⟨h.1.1.2.1, h.2⟩)

/-- Zero-argument dispatch through an alias, a clause family, an empty parameter list, a rejected head, or one collecting parameter. -/
def DirectZero : Algorithm → Prop
  | .alias .. | .conditional .. => True
  | a => a.parameterPatterns.isEmpty = true ∨ needAcceptsCardinality (a.parameterPatterns.map NeedPattern.ofParameter) 0 = false ∨
      ∃ name, a.parameterPatterns.map NeedPattern.ofParameter = [.bind name true]

theorem evalZeroArgument_direct_keeps : bornContract.BodyAt (fun c =>
    ∃ a ctx env, DirectZero a ∧ c = .evalZeroArgumentDemandOutputCounted a ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, ctx, env, direct, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.evalZeroArgumentDemandOutputCounted a ctx env
  have mono := gmono_pre c
  have plain := call_bound hr (.evalAlgOutputCountedCore a ctx env) (P := Inputs c) (fun _ h => h.2)
  dsimp only [c] at mono plain
  cases a with
  | conditional =>
    exact call_bound hr (.evalConditionalCallCounted _ [] ctx env _) (fun _ h => ⟨h.2.1, (fun _ m => nomatch m), h.2.2⟩)
  | alias =>
    refine BSound.bind (call_bound hr (.resolveAliasValueTarget _ ctx) (fun _ h => h.2)) mono (fun t => ?_)
    exact terminal_bounds hr t ctx env (mono.and (fun _ _ g h => Bnd.mono g.2 t h))
      (fun _ h => ⟨h.2, h.1.2.2⟩)
  | mk | builtin =>
    simp only [evalStep, EvalBody.evalZeroArgumentDemandOutputCounted]
    split
    · exact plain
    · rename_i nonempty
      exact patternedZero hr _ ctx env (direct.resolve_left nonempty)

private theorem links_mem {n : Nat} : ∀ {xs}, ActivationChainMinting.deepLinks (boundLevel n) xs → bnd n xs
  | ([] : List ComparisonLink), _ => fun _ h => nomatch h
  | ⟨_, _⟩ :: _, h => by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | m
    · exact h.1
    · exact links_mem h.2 _ m

private theorem option_rows_mem {n : Nat} : ∀ {xs}, ActivationChainMinting.deepOptExprs (boundLevel n) xs →
    bnd n (xs : Option (List Expr))
  | none, _ => fun _ h => nomatch h
  | some xs, h => by intro _ eq; cases eq; exact bExprs_mem h

private theorem captured_bsound {P : EvalState → Prop} (name : Ident) (ctx : EvalCtx) (mono : GMono P) :
    BSound P (capturedParameterActivation? name ctx) (fun _ _ => True) := by
  unfold capturedParameterActivation?
  split
  · exact BSound.pure _ (fun _ _ => trivial)
  · exact BSound.error _
  · unfold noteCellInput
    split <;> refine BSound.bind (Q := fun _ _ => True) ?_ mono (fun _ => ?_) <;>
      first | exact BSound.pure _ (fun _ _ => trivial) | exact cellInputsStep_bsound |
        exact BSound.get_bind (fun _ hs _ => (BSound.pure _ (P := fun _ => True) (fun _ _ => trivial)).at hs trivial)

private theorem countedParam {rec : EvalRec} (hr : BoundedRec rec) (name : Ident) (ctx : EvalCtx) (env : ValEnv)
    {P : EvalState → Prop} (mono : GMono P) :
    BSound P (EvalBody.evalCounted rec (.param name) ctx env) (fun _ _ => True ∧ True) := by
  have pctx : BSound P (parameterContext name ctx env) (fun _ _ => True) := by
    unfold parameterContext
    refine BSound.bind (captured_bsound name ctx mono) mono (fun act => ?_)
    cases act <;> exact BSound.pure _ (fun _ _ => trivial)
  refine BSound.bind pctx mono (fun (next, vals) => ?_)
  dsimp only
  split
  · exact call_bound hr (.demandNeedRecursive _) (fun _ _ => trivial)
  · split <;> first | exact BSound.error _ | exact BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩)

/-- Counted expression dispatch apart from the selector loop. The excluded form is exactly `.index`. -/
def CountedHere : Expr → Prop
  | .index .. => False
  | _ => True

theorem evalCounted_keeps : bornContract.BodyAt (fun c => ∃ e ctx env, CountedHere e ∧ c = .evalCounted e ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨e, ctx, env, here, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.evalCounted e ctx env
  have mono := gmono_pre c
  cases e with
  | index => exact False.elim here
  | param x => exact countedParam hr x ctx env mono
  | call f args =>
    exact call_bound hr (.evalCallCountedExpr f args ctx env)
      (fun _ h => ⟨h.2.1.1, bExprs_mem h.2.1.2, h.2.2⟩)
  | sequenceConstruct h t => exact (call_bound hr (.evalSequenceConstructCounted _ ctx env) (fun _ h => h.2)).nested mono
  | sequenceSpread e => exact call_bound hr (.evalSequenceSpreadCounted _ ctx env) (fun _ h => h.2)
  | listLiteral xs =>
    exact (call_bound hr (.evalListLiteralCounted xs ctx env)
      (fun _ h => ⟨bExprs_mem h.2.1, h.2.2⟩)).nested mono
  | capture rows =>
    have prep := call_bound hr (.evalOutputRowsPreparedCore rows ctx env) (P := Inputs (.evalCounted (.capture rows) ctx env))
      (fun _ h => ⟨bExprs_mem h.2.1, h.2.2⟩)
    have counted := BSound.bind (R := fun _ _ => True) prep mono (fun out => BSound.pure out.counted (fun _ _ => True.intro))
    have value := BSound.bind (R := fun _ _ => True) counted mono (fun pair => BSound.pure pair.1 (fun _ _ => True.intro))
    exact BSound.bind value mono (fun r => BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩))
  | resolve name =>
    show BSound _ (EvalBody.evalCounted rec (.resolve name) ctx env) _
    cases stack : ctx.callStack with
    | nil => simp only [EvalBody.evalCounted, stack]; exact BSound.error _
    | cons owner rest =>
      simp only [EvalBody.evalCounted, stack]
      refine BSound.bind (call_bound hr (.lookupLexicalValueProperty owner name ctx)
        (fun _ h => ⟨h.2.2.1 _ (stack ▸ List.mem_cons_self), h.2.2⟩)) mono (fun t => ?_)
      split
      · exact BSound.error _
      · have mt := mono.and (fun _ _ g h => Bnd.mono g.2 t h)
        apply bsound_missingCtx mt
        exact BSound.bind (terminal_bounds hr t ctx env mt (fun _ h => ⟨h.2, h.1.2.2⟩)) mt
          (fun r => BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩))
  | algorithmExpr a =>
    refine BSound.bind (call_bound hr (.resolveAliasValueTarget (wireToCaller ctx a) ctx)
      (fun _ h => ⟨wireToCaller_bnd h.2.2 h.2.1, h.2.2⟩)) mono (fun t => ?_)
    split
    · exact BSound.error _
    · have mt := mono.and (fun _ _ g h => Bnd.mono g.2 t h)
      exact BSound.bind (terminal_bounds hr t ctx env mt (fun _ h => ⟨h.2, h.1.2.2⟩)) mt
        (fun r => BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩))
  | dotMember o n fb args =>
    exact bsound_withCtx mono _ (call_bound hr (.evalDotCallCounted o n fb args ctx env)
      (fun _ h => ⟨h.2.1.1, h.2.1.2.1, option_rows_mem h.2.1.2.2, h.2.2⟩))
  | unary op e => exact (call_bound hr (.evalUnaryCounted op e ctx env) (fun _ h => h.2)).nested mono
  | binary op a b =>
    exact (call_bound hr (.evalBinaryCounted op a b ctx env)
      (fun _ h => ⟨h.2.1.1, h.2.1.2, h.2.2⟩)).nested mono
  | comparison a ls =>
    exact (call_bound hr (.evalComparisonCounted a ls ctx env)
      (fun _ h => ⟨h.2.1.1, links_mem h.2.1.2, h.2.2⟩)).nested mono
  | num _ | stringLiteral _ | boolLiteral _ | emptySequence _ => exact BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩)

private theorem identify_bsound {P : EvalState → Prop} (a : Algorithm)
    (bound : ∀ s, P s → BAlg s.lexicalActivations.size a) :
    BSound P (identifyRuntimeAlgorithm a) (fun b s => BAlg s.lexicalActivations.size b) := by
  intro s hs hp
  refine ⟨⟨inv_of_fields hs.inv rfl rfl rfl rfl, hs.born, hs.stored⟩, Grows.refl _, ?_⟩
  intro b eq
  cases eq
  have ha := bound s hp
  cases a <;> exact ha

theorem resolveAlg_keeps : bornContract.BodyAt (fun c => ∃ e ctx, c = .resolveAlg e ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨e, ctx, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  have mono := gmono_pre (.resolveAlg e ctx)
  cases e <;> first | exact BSound.error _ | skip
  case algorithmExpr a =>
    exact call_bound hr (.resolveAliasTarget (wireToCaller ctx a) ctx)
      (fun _ h => ⟨wireToCaller_bnd h.2.2 h.2.1, h.2.2⟩)
  case capture rows =>
    exact identify_bsound _ (fun _ h => wireToCaller_bnd h.2.2 ⟨trivial, trivial, trivial, h.2.1⟩)
  case dotMember o n fb args =>
    exact identify_bsound _ (fun _ h => wireToCaller_bnd h.2.2 ⟨trivial, trivial, trivial, h.2.1, trivial⟩)
  case param name =>
    refine BSound.bind (call_bound hr (.projectParameterCallable name ctx) (fun _ h => h.2.2)) mono (fun found => ?_)
    cases found with
    | none => exact BSound.error _
    | some a => exact BSound.pure a (fun _ h => h.2 _ rfl)
  case resolve name =>
    cases st : ctx.callStack with
    | nil => simp only [evalStep, EvalBody.resolveAlg, st]; exact BSound.error _
    | cons owner rest =>
      simp only [evalStep, EvalBody.resolveAlg, st, EvalRec.lookupLexical]
      refine BSound.bind (call_bound hr (.lookupLexicalProperty owner name ctx)
        (fun _ h => ⟨h.2.2.1 _ (st ▸ List.mem_cons_self), h.2.2⟩)) mono (fun prop => ?_)
      exact BSound.pure _ (fun _ h => h.2.2.2)

/-- Both lexical lookups on every route of the selection: a local member, an enclosing level's member and a
    member an `open` provides (`lookupNoted_bsound`). An alias binding is passed on to its chase. -/
theorem lookupLexical_keeps : bornContract.BodyAt (fun c => ∃ a name ctx,
    c = .lookupLexicalProperty a name ctx ∨ c = .lookupLexicalValueProperty a name ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, name, ctx, alt⟩ hp
  rcases alt with rfl | rfl
  · apply bounds_from_run (s := s) _ hp
    have mono := gmono_pre (.lookupLexicalProperty a name ctx)
    show BSound _ (EvalBody.lookupLexicalProperty rec a name ctx) _
    unfold EvalBody.lookupLexicalProperty
    refine BSound.bind (lookupNoted_bsound mono (fun _ h => h.2)) mono (fun resolved => ?_)
    have mr : GMono (fun s => Inputs (.lookupLexicalProperty a name ctx) s ∧
        bnd s.lexicalActivations.size resolved) := mono.and (fun _ _ g h => Bnd.mono g.2 resolved h)
    split
    · refine BSound.bind (call_bound hr (.resolveAliasTarget resolved.alg ctx)
        (fun _ h => ⟨h.2.2.2, h.1.2.2⟩)) mr (fun target => ?_)
      exact BSound.pure _ (fun _ h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩)
    · exact BSound.pure _ (fun _ h => h.2)
  · apply bounds_from_run (s := s) _ hp
    have mono := gmono_pre (.lookupLexicalValueProperty a name ctx)
    show BSound _ (EvalBody.lookupLexicalValueProperty rec a name ctx) _
    unfold EvalBody.lookupLexicalValueProperty
    refine BSound.bind (lookupNoted_bsound mono (fun _ h => h.2)) mono (fun resolved => ?_)
    split
    · exact call_bound hr (.resolveAliasValueTarget resolved.alg ctx) (fun _ h => ⟨h.2.2.2, h.1.2.2⟩)
    · exact BSound.pure _ (fun _ h => h.2)

/-! ## Alias targets -/

/-- An algorithm the alias chase returns at once: every algorithm but an alias. -/
def Unaliased : Algorithm → Prop
  | .alias .. => False
  | _ => True

/-- The chase of an algorithm that is no alias asks nothing. -/
theorem resolveAliasChase_unaliased_keeps : bornContract.BodyAt (fun c =>
    ∃ fc pr a ctx visited last, Unaliased a ∧ c = .resolveAliasChase fc pr a ctx visited last) := by
  apply bodyAt_of_bounds
  rintro rec _ _ c s ⟨fc, pr, a, ctx, visited, last, plain, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  cases a <;> first
    | exact False.elim plain
    | exact BSound.pure _ (fun _ h => ⟨h.2.1, h.2.2.2.2⟩)

private theorem chase_bound {rec : EvalRec} (hr : BoundedRec rec) (fc pr : Bool) (a : Algorithm) (ctx : EvalCtx)
    {P : EvalState → Prop} (hp : ∀ s, P s → BAlg s.lexicalActivations.size a ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (rec (.resolveAliasChase fc pr a ctx [] none))
      (fun x t => CallPostB t.lexicalActivations.size (.resolveAliasChase fc pr a ctx [] none) x) :=
  call_bound hr (.resolveAliasChase fc pr a ctx [] none)
    (fun s ps => ⟨(hp s ps).1, (hp s ps).2, (fun _ m => nomatch m), (fun _ e => nomatch e)⟩)

/-- The invocation chase's wrapper: the target, or the property view of a value-only alias. -/
theorem resolveAliasTarget_keeps : bornContract.BodyAt (fun c => ∃ a ctx, c = .resolveAliasTarget a ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, ctx, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  refine BSound.bind (chase_bound hr true true a ctx (fun _ h => h.2)) (gmono_pre _) (fun chased => ?_)
  cases chased with
  | identity target last => exact BSound.pure _ (fun _ h => h.2.1)
  | valueView alias => exact BSound.pure _ (fun _ h => aliasPropertyView_bnd h.2)
  | runtime alias => exact BSound.pure _ (fun _ h => aliasPropertyView_bnd h.2)

/-- The structure chase's wrapper. -/
theorem resolveAliasStructure_keeps : bornContract.BodyAt (fun c => ∃ a ctx, c = .resolveAliasStructure a ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, ctx, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  refine BSound.bind (chase_bound hr false true a ctx (fun _ h => h.2)) (gmono_pre _) (fun chased => ?_)
  cases chased with
  | identity target last => exact BSound.pure _ (fun _ h x e => by cases e; exact h.2.1)
  | valueView alias => exact BSound.pure _ (fun _ _ _ e => nomatch e)
  | runtime alias => exact BSound.pure _ (fun _ _ _ e => nomatch e)

/-- The VALUE chase's wrapper: the terminal binding of a static chain with its owner and binding, the plain
    target, or the first runtime-target alias. -/
theorem resolveAliasValueTarget_keeps : bornContract.BodyAt (fun c =>
    ∃ a ctx, c = .resolveAliasValueTarget a ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, ctx, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  have mono := gmono_pre (.resolveAliasValueTarget a ctx)
  refine BSound.bind (chase_bound hr true false a ctx (fun _ h => h.2)) mono (fun chased => ?_)
  have mc : GMono (fun s => Inputs (.resolveAliasValueTarget a ctx) s ∧
      CallPostB s.lexicalActivations.size (.resolveAliasChase true false a ctx [] none) chased) :=
    mono.and (fun _ _ g h => Bnd.mono g.2 chased h)
  refine BSound.bind (chase_bound hr false false a ctx (fun _ h => h.1.2)) mc (fun static => ?_)
  cases chased with
  | identity target last =>
    cases last with
    | none => exact BSound.pure _ (fun _ h => h.1.2.1)
    | some found =>
      obtain ⟨owner, binding⟩ := found
      exact BSound.pure _ (fun _ h => ⟨(h.1.2.2 _ rfl).1, (h.1.2.2 _ rfl).2, h.1.2.1⟩)
  | valueView alias => exact BSound.pure _ (fun _ h => h.1.2)
  | runtime alias => exact BSound.pure _ (fun _ h => h.1.2)

/-- The ordinary call's alias normalization. -/
theorem needPlanNormalizeCallee_keeps : bornContract.BodyAt (fun c =>
    ∃ callee ctx, c = .needPlanNormalizeCallee callee ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨callee, ctx, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  cases callee <;> first
    | exact call_bound hr (.resolveAliasTarget _ ctx) (fun _ h => h.2)
    | exact BSound.pure _ (fun _ h => h.2.1)

/-! ## The user arm of the supplied dispatch -/

/-- A user algorithm over a nonempty supply: the dispatch is one request for its invocation. An empty supply
    first reads the origin's binding for the publication law, and a clause family selects a branch. -/
def SuppliedUser (callee : Algorithm) (cells : List NeedSupply.Sourced) : Prop :=
  cells ≠ [] ∧ match callee with
    | .mk .. => True
    | _ => False

theorem evalSuppliedCallCounted_user_keeps : bornContract.BodyAt (fun c =>
    ∃ origin callee cells ctx env name, SuppliedUser callee cells ∧
      c = .evalSuppliedCallCounted origin callee cells ctx env name) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨origin, callee, cells, ctx, env, name, ⟨nonempty, shape⟩, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  cases cells with
  | nil => exact False.elim (nonempty rfl)
  | cons cell rest =>
    cases callee <;> first
      | exact False.elim shape
      | exact call_bound hr (.evalNeedUserSupply _ ((cell :: rest).map Prod.fst) ctx env)
          (fun _ h => ⟨h.2.2.1, h.2.2.2.2⟩)

/-! ## Operators -/

/-- A step whose result holds no scope leaves the precondition as it was. -/
private theorem bind_keep {α β : Type} {P : EvalState → Prop} {m : EvalM α} {f : α → EvalM β}
    {R : β → EvalState → Prop} (hp : GMono P) (hm : BSound P m (fun _ _ => True))
    (hf : ∀ a, BSound P (f a) R) : BSound P (m >>= f) R :=
  BSound.bind hm hp (fun a => (hf a).weaken (fun _ h => h.1))

/-- A computation that reads and writes no state, at a result type that holds no scope. -/
private theorem pure_tail {α : Type} {P : EvalState → Prop} {m : EvalM α} (h : MemberSettled.StateFree m)
    {R : α → EvalState → Prop} (post : ∀ x s, R x s) : BSound P m R :=
  bsound_stateFree h (fun s _ _ x _ _ => post x s)

/-- The value projection of the counted dispatch. -/
private theorem eval_bound {rec : EvalRec} (hr : BoundedRec rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BExpr s.lexicalActivations.size e ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (rec.eval e ctx env) (fun _ _ => True) := by
  show BSound P (rec.evalCounted e ctx env >>= fun out => pure out.fst) _
  exact BSound.bind (call_bound hr (.evalCounted e ctx env) hp) mono
    (fun out => BSound.pure _ (fun _ _ => trivial))

private theorem sf_requireBoolean (op : BinaryOp) (side : String) (v : Result) :
    MemberSettled.StateFree (requireBooleanOperand op side v) := by
  unfold requireBooleanOperand
  split
  · exact MemberSettled.sf_pure _
  · exact MemberSettled.sf_evalError _

private theorem sf_requireNumeric (op : BinaryOp) (side : String) (v : Result) :
    MemberSettled.StateFree (requireNumericScalarOperand op side v) := by
  unfold requireNumericScalarOperand requireNumericScalarOperandOf
  split
  · exact MemberSettled.sf_pure _
  · exact MemberSettled.sf_evalError _

private theorem sf_negativeIntPow (x y : Int) : MemberSettled.StateFree (negativeIntPow x y) := by
  unfold negativeIntPow
  repeat' split
  all_goals first | exact MemberSettled.sf_pure _ | exact MemberSettled.sf_evalError _

theorem evalUnaryCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ op operand ctx env, c = .evalUnaryCounted op operand ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨op, operand, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  have mono := gmono_pre (.evalUnaryCounted op operand ctx env)
  show BSound _ (EvalBody.evalUnaryCounted rec op operand ctx env) _
  unfold EvalBody.evalUnaryCounted
  refine bind_keep mono (eval_bound hr operand ctx env mono (fun _ h => h.2)) (fun r => ?_)
  cases op <;> dsimp only <;> split <;>
    first | exact BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩) | exact BSound.error _

/-- Both operands are requested in the operator's own context. Operand checks, the short-circuit decision and
    the arithmetic read and write no state. -/
theorem evalBinaryCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ op a b ctx env, c = .evalBinaryCounted op a b ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨op, a, b, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  have mono := gmono_pre (.evalBinaryCounted op a b ctx env)
  have left := eval_bound hr a ctx env mono (fun _ h => ⟨h.2.1, h.2.2.2⟩)
  have right := eval_bound hr b ctx env mono (fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
  have boolean (o : BinaryOp) (context side : String) (v : Result) :
      BSound (Inputs (.evalBinaryCounted op a b ctx env)) (withCtx context (requireBooleanOperand o side v))
        (fun _ _ => True) :=
    pure_tail (MemberSettled.sf_withCtx _ (sf_requireBoolean _ _ _)) (fun _ _ => trivial)
  show BSound _ (EvalBody.evalBinaryCounted rec op a b ctx env) _
  unfold EvalBody.evalBinaryCounted
  refine bind_keep mono left (fun lr => ?_)
  have shortCircuit (o : BinaryOp) (context : String) :
      BSound (Inputs (.evalBinaryCounted op a b ctx env)) (do
        let x ← withCtx context (requireBooleanOperand o "left" lr)
        if o.leftOperandDecides x then pure (Result.bool x, 1)
        else do
          let rr ← rec.eval b ctx env
          let y ← withCtx context (requireBooleanOperand o "right" rr)
          pure (Result.bool y, 1)) (fun _ _ => True ∧ True) := by
    refine bind_keep mono (boolean _ _ _ _) (fun x => ?_)
    split
    · exact BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩)
    · refine bind_keep mono right (fun rr => ?_)
      refine bind_keep mono (boolean _ _ _ _) (fun y => ?_)
      exact BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩)
  split
  · exact shortCircuit _ _
  · exact shortCircuit _ _
  · refine bind_keep mono right (fun rr => ?_)
    refine pure_tail ?_ (fun _ _ => ⟨trivial, trivial⟩)
    repeat' first
      | exact MemberSettled.sf_pure _
      | exact MemberSettled.sf_evalError _
      | exact MemberSettled.sf_withCtx _ (sf_requireBoolean _ _ _)
      | exact MemberSettled.sf_withCtx _ (sf_requireNumeric _ _ _)
      | exact sf_negativeIntPow _ _
      | refine MemberSettled.sf_bind ?_ (fun _ => ?_)
      | split

/-- A comparison chain requests its first operand and then its link loop. -/
theorem evalComparisonCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ first links ctx env, c = .evalComparisonCounted first links ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨first, links, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  have mono := gmono_pre (.evalComparisonCounted first links ctx env)
  refine bind_keep mono (eval_bound hr first ctx env mono (fun _ h => ⟨h.2.1, h.2.2.2⟩)) (fun v => ?_)
  exact call_bound hr (.evalComparisonLinksCounted first v true links ctx env) (fun _ h => h.2)

/-- Nonempty user heads made up of distinct fixed and collecting names. -/
def PlainUserHead (a : Algorithm) : Prop :=
  let ps := a.parameterPatterns.map NeedPattern.ofParameter
  ps ≠ [] ∧ ps.map NeedPattern.plainName? = (ps.filterMap NeedPattern.plainName?).map some ∧
    needRepeatedNames ps = []

private theorem plainBinding_keeps (names : List Ident) (sources : List (NeedSource Nat))
    (current : NeedBindState) :
    BSound (fun s => SourcesV s.needs sources) (plainNeedBinding names sources current) (fun _ _ => True) := by
  induction names generalizing sources current with
  | nil => exact BSound.pure _ (fun _ _ => trivial)
  | cons name names ih =>
    unfold plainNeedBinding
    have source (x : NeedSource Nat) :
        BSound (fun s => HeapAddressValidity.ValidSource s.needs x) (needSourceAddress x) (fun _ _ => True) := by
      cases x with
      | missing => exact BSound.error _
      | cell a => exact BSound.pure _ (fun _ _ => trivial)
      | collector xs =>
        exact (allocateAs_bsound (role := .supplied) (susp := .collector xs)
          (fun _ h => ⟨h, trivial⟩)).post (fun _ _ _ => trivial)
    refine BSound.bind ((source _).weaken (fun _ h => SourcesV.headD h))
      (fun _ _ g h => SourcesV.mono g.1 h) (fun a => ?_)
    exact (ih sources.tail (current.withPlain name a)).weaken (fun _ h => SourcesV.tail h.1)

private theorem plainHead_keeps (rec : EvalRec) (ps : List NeedPattern) (cells : List Nat)
    (names : ps.map NeedPattern.plainName? = (ps.filterMap NeedPattern.plainName?).map some)
    (distinct : needRepeatedNames ps = []) :
    BSound (fun s => HeapAddressValidity.ValidAddresses s.needs cells) (EvalBody.bindUserHead rec ps cells)
      (fun _ _ => True) := by
  have ordinary : unpackingHead? ps cells = none := by
    unfold unpackingHead?
    split
    · simp [List.filterMap_cons, NeedPattern.plainName?] at names
    · rfl
  simp only [EvalBody.bindUserHead, EvalBody.unpackedHead, ordinary, EvalM.pure_bind]
  rw [BinderCore.bindNeedPatterns_eq, BinderCore.bindNeedLevel_eq, BinderCore.needCardinalityGate_eq,
    distinct, plain_patterns_bind_without_any_channel _ _ _ names [] (by simp)]
  split
  · exact BSound.throw_bind _ _
  · exact BSound.bind ((plainBinding_keeps _ _ _).weaken (fun _ h => SourcesV.level h ps))
      (fun _ _ g h => HeapAddressValidity.ValidAddresses.mono g.1 h) (fun _ => BSound.pure _ (fun _ _ => trivial))

/-- Binding a plain user head transports supplied cells and pushes each collector over its slice.
    The ensuing invocation receives the bounded binding context. Ordinary errors leave a born
    heap, and the heap size and activation count are monotone. -/
theorem evalNeedUserSupply_plain_keeps : bornContract.BodyAt (fun c => ∃ a cells ctx env,
    PlainUserHead a ∧ c = .evalNeedUserSupply a cells ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, cells, ctx, env, ⟨nonempty, names, distinct⟩, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.evalNeedUserSupply a cells ctx env
  have mono := gmono_pre c
  have view : valueViewCell? a ctx = pure none := by
    cases a with
    | mk p ps op props out id => cases ps <;> first | rfl | exact False.elim (nonempty rfl)
    | _ => exact False.elim (nonempty rfl)
  change BSound (Inputs c) (EvalBody.evalNeedUserSupplyOutput rec a cells ctx env >>= _) _
  refine BSound.bind (Q := fun _ _ => True) ?_ mono (fun _ => BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩))
  unfold EvalBody.evalNeedUserSupplyOutput
  refine BSound.bind (((plainHead_keeps rec _ cells names distinct).weaken (P' := Inputs c)
    (fun _ h => h.1.1)).nested mono) mono (fun found => ?_)
  cases found with
  | none => exact BSound.error _
  | some xs =>
    dsimp only
    simp only [view, EvalM.pure_bind]
    split
    · exact BSound.throw_bind _ _
    · refine BSound.bind (bindingCtx_keep ctx xs (fun _ h => h.1.2.2))
        (mono.and (fun _ _ _ _ => trivial)) (fun next => ?_)
      exact (call_bound hr (.evalAlgOutputCountedCore a { next with enteringInvocation := true } _)
        (fun _ h => ⟨h.1.1.2.1, h.2⟩)).post (fun _ _ _ => trivial)

/-- The count consumer carries the contract to its collection binder for every argument supply. -/
theorem count_consumer_keeps : bornContract.BodyAt (fun c => ∃ md args ctx env,
    c = .applyBuiltinCountedSequence .countBuiltin md args ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨md, args, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  refine BSound.bind (call_bound hr (.bindSequenceBuiltinArguments .countBuiltin md args ctx env)
    (fun _ h => h.2)) (gmono_pre _) (fun bound => ?_)
  cases bound with
  | argumentView v => exact call_bound hr (.evalArgumentViewBuiltin .countBuiltin v) (fun _ _ => trivial)
  | pendingCandidates => exact BSound.error _
  | ordinary | retainedSlice => exact BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩)

/-- Demand of a collection item keeps birth on successful reads, ordinary demand errors,
    and alias projection used to name a failed argument. -/
theorem demandSequenceBuiltinCallItemValue_keeps : bornContract.BodyAt (fun c =>
    ∃ item ctx env, c = .demandSequenceBuiltinCallItemValue item ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨item, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.demandSequenceBuiltinCallItemValue item ctx env
  have mono := gmono_pre c
  change BSound (Inputs c) (EvalBody.demandSequenceBuiltinCallItemValue rec item ctx env)
    (fun x t => bnd t.lexicalActivations.size x)
  unfold EvalBody.demandSequenceBuiltinCallItemValue
  split
  · rename_i address _
    split
    · exact BSound.pure _ (fun _ h => h.2.1)
    · refine bind_keep mono ((call_bound hr (.demandNeedRecursive address) (fun _ _ => trivial)).attempt.post
        (fun _ _ _ => trivial)) (fun outcome => ?_)
      cases outcome with
      | ok v => exact BSound.pure _ (fun _ h => h.2.1)
      | error err =>
        dsimp only
        split
        · exact BSound.pure _ (fun _ h => h.2.1)
        · refine BSound.bind ((call_bound hr (.projectNeedCallable address) (fun _ _ => trivial)).attempt)
            mono (fun projected => ?_)
          split
          · rename_i owner opens props target identity
            let carrier := Algorithm.alias owner opens props target identity false
            have carrierB : ∀ t, Inputs c t ∧
                (∀ x, (Except.ok (some carrier) : Except Error (Option Algorithm)) = .ok x → CallPostB t.lexicalActivations.size (.projectNeedCallable address) x) →
                bnd t.lexicalActivations.size carrier := fun t h => h.2 _ rfl _ rfl
            refine BSound.bind ((call_bound hr (.resolveAliasValueTarget carrier ctx)
              (fun t h => ⟨carrierB t h, h.1.2.2⟩)).attempt) (mono.and ?_) (fun term => ?_)
            · exact fun _ _ g h x hx => Bnd.mono g.2 x (h x hx)
            · cases term with
              | error _ =>
                simp only [EvalM.pure_bind]
                exact BSound.pure _ (fun s h => ⟨h.1.1.2.1.1, h.1.1.2.1.2.1, fun _ hx => by cases hx; exact carrierB _ h.1⟩)
              | ok t =>
                cases t <;> simp only [EvalM.pure_bind] <;> refine BSound.pure _ (fun s h => ⟨h.1.1.2.1.1,
                  h.1.1.2.1.2.1, fun x hx => ?_⟩) <;> cases hx
                · exact h.2 _ rfl
                · exact (h.2 _ rfl).2.2
                · exact carrierB _ h.1
          · simp only [EvalM.pure_bind]
            exact BSound.pure _ (fun _ h => ⟨h.1.2.1.1, h.1.2.1.2.1, h.2 _ rfl⟩)
          · simp only [EvalM.pure_bind]
            exact BSound.pure _ (fun _ h => ⟨h.1.2.1.1, h.1.2.1.2.1, fun _ hx => by cases hx⟩)
  · split
    · rename_i alg _ _ ha
      split
      · refine bind_keep mono ((call_bound hr (.evalZeroArgumentDemandOutputCounted alg ctx env)
          (fun _ h => ⟨h.2.1.1 _ ha, h.2.2⟩)).attempt.post (fun _ _ _ => trivial)) (fun r => ?_)
        cases r <;> exact BSound.pure _ (fun _ h => h.2.1)
      · exact BSound.pure _ (fun _ h => h.2.1)
    · exact BSound.pure _ (fun _ h => h.2.1)

/-- A supplied VALUE evaluates the written expression, reads the retained receiver, or
    follows its link. The receiver's bound comes from the actual written edge. -/
theorem evalSuppliedAt_keeps : bornContract.BodyAt (fun c =>
    ∃ a e ctx env, c = .evalSuppliedAt a e ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, e, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.evalSuppliedAt a e ctx env
  have mono := gmono_pre c
  have ordinary := call_bound (P := Inputs c) hr (.evalCounted e ctx env) (fun _ h => h.2)
  change BSound (Inputs c) (EvalBody.evalSuppliedAt rec a e ctx env) _
  unfold EvalBody.evalSuppliedAt
  cases edge : linkEdge? e with
  | none => exact ordinary
  | some p =>
    obtain ⟨receiver, fallback⟩ := p
    have receiverB (t : EvalState) (h : Inputs c t) :
        BExpr t.lexicalActivations.size receiver ∧ BCtx t.lexicalActivations.size ctx :=
      ⟨(linkEdge_bnd edge h.2.1).1, h.2.2⟩
    have marked : BSound (Inputs c) (NeedLink.isInvocationReceiver a) (fun _ _ => True) :=
      fun st hs _ => ⟨hs, Grows.refl st, fun _ _ => trivial⟩
    refine bind_keep mono marked (fun isReceiver => ?_)
    cases isReceiver with
    | false =>
      refine bind_keep mono (call_bound hr (.algorithmIntrinsicRoute receiver ctx) receiverB) (fun route => ?_)
      cases route with
      | false => exact ordinary
      | true => exact call_bound hr (.linkValue a) (fun _ _ => trivial)
    | true =>
      apply bind_keep mono _ (fun v => BSound.pure _ (fun _ _ => ⟨trivial, trivial⟩))
      unfold EvalBody.invocationReceiverValue
      refine BSound.bind (call_bound hr (.resolveDotReceiver? receiver ctx) receiverB) mono (fun target => ?_)
      cases target with
      | none => exact ((eval_bound hr receiver ctx env mono receiverB).nested mono).weaken (fun _ h => h.1)
      | some found =>
        exact call_bound hr (.referenceReceiverValue receiver found ctx env)
          (fun t h => ⟨(receiverB t h.1).1, h.2 _ rfl, (receiverB t h.1).2⟩)

/-! ## The recursive VALUE demand

`EvalBody.demandNeedRecursive` is `NeedDemand.step` over the evaluator's own callbacks. A completed
or evaluating cell answers in the entry state. A suspended cell is marked evaluating, runs its
suspension and stores the outcome in the heap that computation returned, which may hold cells the
computation allocated. Each write changes one cell's VALUE state and keeps its suspension, its
published identity and its prepared supply, so birth and the stored bounds are unchanged. -/

/-- A recursive answer that keeps the bounds contract keeps the combined contract. -/
theorem rec_of_bounded {rec : EvalRec} (hr : BoundedRec rec) : bornContract.Rec rec :=
  fun c s hp => hr c s hp.1 hp.2.2

private theorem bsound_map {α β : Type} {P : EvalState → Prop} {m : EvalM α} (f : α → β)
    {Q : α → EvalState → Prop} {R : β → EvalState → Prop} (hm : BSound P m Q)
    (hq : ∀ x s, Q x s → R (f x) s) : BSound P (f <$> m) R := by
  intro s hs ps
  obtain ⟨v, g, r⟩ := hm s hs ps
  have run : (f <$> m).runState s = (match m.runState s with
      | (.ok a, next) => (.ok (f a), next)
      | (.error e, next) => (.error e, next)) := CallPlan.map_run f m s
  rw [run]
  revert v g r
  rcases m.runState s with ⟨o, t⟩
  intro v g r
  cases o with
  | ok x => exact ⟨v, g, fun y hy => by cases hy; exact hq _ _ (r x rfl)⟩
  | error e => exact ⟨v, g, fun _ h => by cases h⟩

/-- A recorded outcome read back: a success is the recorded value, in the same state. -/
private theorem bsound_lift {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop} (o : Except Error α)
    (h : ∀ x s, o = .ok x → P s → Q x s) : BSound P (liftM o : EvalM α) Q := by
  intro s hs ps
  have run : (liftM o : EvalM α).runState s = (o, s) := CallPlan.lift_run o s
  rw [run]
  exact ⟨hs, Grows.refl s, fun x hx => h x s hx ps⟩

/-- A same-size cell write that keeps the suspension and stores a bounded identity, a bounded
    supply and data valid in the heap. -/
private theorem reached_rewrite {s : EvalState} (hs : Reached s) (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ c, s.needs[a]? = some c → (f c).suspension = c.suspension ∧
      bnd s.lexicalActivations.size (f c).callable ∧ bnd s.lexicalActivations.size (f c).plan ∧
      AddressInvariant.CellV s.needs (f c)) :
    Reached { s with needs := s.needs.modify a f } := by
  refine ⟨AddressInvariant.inv_modify hs.inv a f (fun c hc => ⟨(hf c hc).1, (hf c hc).2.2.2⟩),
    fun b cell hcell => ?_, fun b cell hcell => ?_⟩
  · change (s.needs.modify a f)[b]? = some cell at hcell
    rw [CallPlan.modify_get] at hcell
    split at hcell
    · rename_i hab
      subst hab
      cases hc : s.needs[a]? with
      | none => rw [hc] at hcell; cases hcell
      | some c0 =>
        rw [hc] at hcell
        cases hcell
        rw [(hf c0 hc).1]
        exact hs.born a c0 hc
    · exact hs.born b cell hcell
  · change (s.needs.modify a f)[b]? = some cell at hcell
    rw [CallPlan.modify_get] at hcell
    split at hcell
    · rename_i hab
      subst hab
      cases hc : s.needs[a]? with
      | none => rw [hc] at hcell; cases hcell
      | some c0 =>
        rw [hc] at hcell
        cases hcell
        obtain ⟨h1, h2, h3, _⟩ := hf c0 hc
        refine ⟨?_, h2, h3⟩
        rw [h1]
        exact (hs.stored a c0 hc).1
    · exact hs.stored b cell hcell

/-- The plan-supply write: the recorded supply is valid in the heap and bounded at the write. -/
private theorem setSupply_bsound {P : EvalState → Prop} (a : Nat) (supply : NeedPlanSupply)
    (h : ∀ s, P s → AddressInvariant.PlanV s.needs supply ∧ bnd s.lexicalActivations.size supply) :
    BSound P (NeedPlan.setSupply a supply) (fun _ _ => True) := by
  intro s hs ps
  unfold NeedPlan.setSupply
  rw [CallPlan.modify_run]
  exact ⟨reached_rewrite hs a _ (fun c hc => ⟨rfl, (hs.stored a c hc).2.1, (h s ps).2,
    ⟨(hs.inv.cells a c hc).susp, (hs.inv.cells a c hc).state, (h s ps).1, (hs.inv.cells a c hc).callee,
      (hs.inv.cells a c hc).receiver⟩⟩), ⟨by simp [Array.size_modify], Nat.le_refl _⟩, fun _ _ => trivial⟩

/-- A valid and bounded shape. -/
private abbrev ShapeIn (shape : NeedPlan.CallShape) (s : EvalState) : Prop :=
  (HeapAddressValidity.ValidCtx s.needs shape.caller ∧ AddressInvariant.VEV s.needs shape.values) ∧
    shapeBnd s.lexicalActivations.size shape

/-- **THE PLAN'S ONE SUPPLY PREPARATION** (`NeedPlan.prepare`): a recorded outcome is read back with the bound
    its write stored. A first preparation marks the plan, forms the supply in the plan's captured caller
    (`form_bsound`: every cell it allocates is born at its push) and records the outcome, valid and bounded in
    the heap the formation returned. -/
private theorem prepare_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat) (shape : NeedPlan.CallShape) :
    BSound (ShapeIn shape) (NeedPlan.prepare rec.evalSupplySpread a shape)
      (fun cells s => bnd s.lexicalActivations.size cells) := by
  have mono : GMono (ShapeIn shape) := gmono_shape shape
  unfold NeedPlan.prepare
  refine BSound.get_bind (fun st hst ps => ?_)
  split
  · rename_i cell hc
    split
    · rename_i outcome hplan
      have stored := (hst.stored a cell hc).2.2
      rw [hplan] at stored
      exact (bsound_lift (P := fun s => bnd s.lexicalActivations.size outcome) outcome
        (fun x _ e h => h x e)).at hst stored
    · exact bsoundAt_throw hst _
    · refine (bind_keep mono (setSupply_bsound a .preparing (fun _ _ => ⟨trivial, trivial⟩)) (fun _ => ?_)).at hst ps
      refine BSound.bind ((form_bsound mono (spreadB_rec (rec_of_bounded hr)) shape.args
        (fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)).attempt) mono (fun outcome => ?_)
      have formed : GMono (fun s => ShapeIn shape s ∧ ∀ x, outcome = .ok x → SourcedB x s) :=
        mono.and (fun _ _ g h x e => sourcedB_mono x _ _ g (h x e))
      refine bind_keep formed (setSupply_bsound a (.prepared outcome) (fun s h => ?_)) (fun _ => ?_)
      · cases outcome with
        | ok cells => exact ⟨(h.2 cells rfl).1, fun x e => by cases e; exact (h.2 cells rfl).2⟩
        | error _ => exact ⟨trivial, fun _ e => nomatch e⟩
      · exact bsound_lift outcome (fun x _ e h => (h.2 x e).2)
  · exact bsoundAt_throw hst _

/-- **THE CALLEE READ OF A PLANNED `.Algorithm` INVOCATION** (`EvalBody.plannedLinkCallable`): the link's
    receiver cell (`receiverCell_bsound`), its VALUE or the parameter receiver's read in the link's stored
    caller, the decoded plan's callee cell (`calleeCell_rec`) and that cell's CALLABLE. -/
private theorem plannedLinkCallable_bsound {rec : EvalRec} (hr : BoundedRec rec) (link : Nat)
    {P : EvalState → Prop} (mono : GMono P) :
    BSound P (EvalBody.plannedLinkCallable rec link) (fun o s => bnd s.lexicalActivations.size o) := by
  unfold EvalBody.plannedLinkCallable
  refine bind_keep mono ((receiverCell_bsound link).post (fun _ _ _ => trivial)) (fun cell => ?_)
  refine BSound.get_bind (fun st hst ps => ?_)
  split
  · rename_i linkCell hc
    let S := fun s : EvalState => bnd s.lexicalActivations.size linkCell.suspension
    have ms : GMono S := fun _ _ g h => Bnd.mono g.2 linkCell.suspension h
    have demanded : BSound S (Prod.fst <$> rec.demandNeedRecursive cell) (fun _ _ => True) :=
      bsound_map _ (call_bound hr (.demandNeedRecursive cell) (fun _ _ => trivial)) (fun _ _ _ => trivial)
    have value : BSound S (EvalBody.plannedReceiverValue rec linkCell cell) (fun _ _ => True) := by
      unfold EvalBody.plannedReceiverValue
      split
      · rename_i source caller values hsusp
        split
        · rename_i x _ _
          have receiverB (t : EvalState) (h : S t) :
              BExpr t.lexicalActivations.size (.param x) ∧ BCtx t.lexicalActivations.size caller := by
            have hb : bnd t.lexicalActivations.size linkCell.suspension := h
            rw [hsusp] at hb
            exact ⟨trivial, hb.2⟩
          unfold EvalBody.invocationReceiverValue
          refine BSound.bind (call_bound hr (.resolveDotReceiver? (.param x) caller) receiverB) ms (fun target => ?_)
          cases target with
          | none => exact ((eval_bound hr (.param x) caller values ms receiverB).nested ms).weaken (fun _ h => h.1)
          | some found =>
            exact (call_bound hr (.referenceReceiverValue (.param x) found caller values)
              (fun t h => ⟨(receiverB t h.1).1, h.2 _ rfl, (receiverB t h.1).2⟩)).post (fun _ _ _ => trivial)
        · exact demanded
      · exact demanded
    refine (bind_keep ms value (fun v => ?_)).at hst (hst.stored link linkCell hc).1
    have decoded : BSound S (decodeCallRef v) (fun _ _ => True) := by
      unfold decodeCallRef
      split
      · exact BSound.pure _ (fun _ _ => trivial)
      · exact BSound.error _
    refine bind_keep ms decoded (fun plan => ?_)
    refine bind_keep ms ((calleeCell_rec (rec_of_bounded hr) plan).post (fun _ _ _ => trivial)) (fun callee => ?_)
    exact call_bound hr (.projectNeedCallable callee) (fun _ _ => trivial)
  · exact bsoundAt_throw hst _

/-- The callee a plan invokes along its route: the captured callee of the `.Algorithm` route, or the
    written callee resolved in the plan's caller. -/
private theorem calleeAlong_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat) (eff : NeedPlan.CallShape)
    (r : PlanRoute) :
    BSound (fun s => shapeBnd s.lexicalActivations.size eff) (NeedPlan.calleeAlong rec.planRoute a eff r)
      (fun callee s => BAlg s.lexicalActivations.size callee) := by
  have mono : GMono (fun s : EvalState => shapeBnd s.lexicalActivations.size eff) :=
    fun _ _ g h => shapeBnd_mono g.2 h
  have written := call_bound hr (.resolveCalleeAlg eff.callee eff.caller)
    (P := fun s : EvalState => shapeBnd s.lexicalActivations.size eff) (fun _ h => ⟨h.1, h.2.2.1⟩)
  cases r with
  | algorithm =>
    unfold NeedPlan.calleeAlong
    refine bind_keep mono ((calleeCell_rec (rec_of_bounded hr) a).post (fun _ _ _ => trivial)) (fun c => ?_)
    refine BSound.bind (plannedLinkCallable_bsound hr c mono) mono (fun found => ?_)
    cases found with
    | some algorithm => exact BSound.pure _ (fun _ h => h.2 _ rfl)
    | none => exact BSound.throw _
  | intrinsic => exact BSound.throw _
  | call => exact written
  | «extension» => exact written

private theorem dispatchOriginIn_bnd {n : Nat} {eff : NeedPlan.CallShape} (h : shapeBnd n eff)
    (needs : Array NeedCell) (a : Nat) (r : PlanRoute) : bnd n (NeedPlan.dispatchOriginIn needs a eff r) := by
  cases r with
  | algorithm =>
    simp only [NeedPlan.dispatchOriginIn]
    split <;> trivial
  | call => exact ⟨h.1, h.2.2.1⟩
  | «extension» => exact ⟨h.1, h.2.2.1⟩
  | intrinsic => exact ⟨h.1, h.2.2.1⟩

/-- **ONE EXECUTION OF A PLAN ALONG ITS ROUTE** (`NeedPlan.executeAlong`): the callee, the dispatch's name and
    origin read from the heap, the normalization, the plan's one supply and the one dispatch, each over the
    route's effective shape, which is bounded with the written one (`effective_bnd`). -/
private theorem executeAlong_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat) (shape : NeedPlan.CallShape)
    (r : PlanRoute) :
    BSound (ShapeIn shape) (NeedPlan.executeAlong rec.planRoute a shape r) (fun _ _ => True) := by
  have mono : GMono (ShapeIn shape) := gmono_shape shape
  have eff (s : EvalState) (h : ShapeIn shape s) : ShapeIn (NeedPlan.effective shape r) s := by
    obtain ⟨hb, hc, hv⟩ := effective_bnd h.2 r
    exact ⟨⟨hc ▸ h.1.1, hv ▸ h.1.2⟩, hb⟩
  unfold NeedPlan.executeAlong
  refine BSound.bind (bsound_withCtx mono _ ((calleeAlong_bsound hr a (NeedPlan.effective shape r) r).weaken
    (fun s h => (eff s h).2))) mono (fun callee => ?_)
  have mc : GMono (fun s => ShapeIn shape s ∧ BAlg s.lexicalActivations.size callee) :=
    mono.and (fun _ _ g h => BAlg.mono g.2 h)
  refine bind_keep mc (BSound.get_bind (fun st hst _ => bsoundAt_pure hst _ trivial)) (fun name => ?_)
  refine BSound.bind (Q := fun origin s => bnd s.lexicalActivations.size origin)
    (BSound.get_bind (fun st hst ps => bsoundAt_pure hst _ (dispatchOriginIn_bnd (eff st ps.1).2 _ a r))) mc
    (fun origin => ?_)
  have mo : GMono (fun s => (ShapeIn shape s ∧ BAlg s.lexicalActivations.size callee) ∧
      bnd s.lexicalActivations.size origin) := mc.and (fun _ _ g h => Bnd.mono g.2 origin h)
  refine BSound.bind (Q := fun _ _ => True) (bsound_withCtx mo _ ?_) mo
    (fun result => BSound.pure _ (fun _ _ => trivial))
  refine BSound.bind (call_bound hr (.needPlanNormalizeCallee callee (NeedPlan.effective shape r).caller)
    (fun s h => ⟨h.1.2, (eff s h.1.1).2.2.2.1⟩)) mo (fun normal => ?_)
  have mn := mo.and (fun _ _ (g : Grows _ _) (h : BAlg _ normal) => BAlg.mono g.2 h)
  refine BSound.bind ((prepare_bsound hr a (NeedPlan.effective shape r)).weaken (fun s h => eff s h.1.1.1)) mn
    (fun cells => ?_)
  exact (call_bound hr (.evalSuppliedCallCounted origin normal cells (NeedPlan.effective shape r).caller
    (NeedPlan.effective shape r).values name)
    (fun s h => ⟨h.1.1.2, h.1.2, h.2, (eff s h.1.1.1.1).2.2.2.1⟩)).post (fun _ _ _ => trivial)

/-- A collector's VALUE: each element's own demand, in order. -/
private theorem materialize_bsound {rec : EvalRec} (hr : BoundedRec rec) (slice : List Nat)
    {P : EvalState → Prop} (mono : GMono P) :
    BSound P (NeedDemand.materialize rec.demandNeedRecursive slice) (fun _ _ => True) := by
  unfold NeedDemand.materialize
  refine bind_keep mono ((BSound.mapM mono (Q := fun _ _ => True) (fun _ _ _ _ h => h) slice (fun x _ =>
    bsound_map _ (call_bound hr (.demandNeedRecursive x) (fun _ _ => trivial)) (fun _ _ _ => trivial))).post
      (fun _ _ _ => trivial)) (fun values => BSound.pure _ (fun _ _ => trivial))

/-- **THE COMPUTATION OF A SUSPENDED CELL** (`NeedDemand.suspendedValue`), from a suspension valid in the heap
    and bounded by the recorded activations, which is what a reached state stores: a Ready value or its
    deferred position's demand, a written expression's evaluation or its invocation plan, a collector's
    materialization, a deferred application's dispatch. -/
private theorem suspendedValue_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat) (susp : NeedSuspension) :
    BSound (fun s => AddressInvariant.SuspV s.needs susp ∧ bnd s.lexicalActivations.size susp)
      (NeedDemand.suspendedValue (rec.evalSuppliedAt a) rec.planRoute rec.demandNeedRecursive a susp)
      (fun _ _ => True) := by
  have mono : GMono (fun s => AddressInvariant.SuspV s.needs susp ∧ bnd s.lexicalActivations.size susp) :=
    fun _ _ g h => ⟨AddressInvariant.SuspV.mono g.1 h.1, Bnd.mono g.2 susp h.2⟩
  cases susp with
  | ready value =>
    rw [NeedDemand.suspendedValue]
    split
    · exact (call_bound hr (.demandNeedRecursive _) (fun _ _ => trivial)).post (fun _ _ _ => trivial)
    · exact BSound.pure _ (fun _ _ => trivial)
  | collector slice => exact (materialize_bsound hr slice mono).nested mono
  | applied callee cells caller values name =>
    exact bsound_map _ ((call_bound hr (.evalSuppliedCallCounted .none callee cells caller values name)
      (fun _ h => ⟨trivial, h.2.1, h.2.2.1, h.2.2.2⟩)).nested mono) (fun _ _ _ => trivial)
  | expression e ctx env =>
    have evaluated : BSound (fun s => AddressInvariant.SuspV s.needs (.expression e ctx env) ∧
        bnd s.lexicalActivations.size (NeedSuspension.expression e ctx env))
        (reCountValueBoundary <$> rec.evalSuppliedAt a e ctx env) (fun _ _ => True) :=
      bsound_map _ (call_bound hr (.evalSuppliedAt a e ctx env) (fun _ h => h.2)) (fun _ _ _ => trivial)
    rw [NeedDemand.suspendedValue]
    split
    · rename_i shape hshape
      have shaped (s : EvalState) (h : AddressInvariant.SuspV s.needs (.expression e ctx env) ∧
          bnd s.lexicalActivations.size (NeedSuspension.expression e ctx env)) : ShapeIn shape s := by
        obtain ⟨hb, hc, hv⟩ := callShape_bnd hshape h.2.1 h.2.2
        exact ⟨⟨hc ▸ h.1.1, hv ▸ h.1.2⟩, hb⟩
      refine bind_keep mono (bsound_withCtx mono _ ((routeOf_bsound (classifyB_rec (rec_of_bounded hr)) a
        shape).weaken shaped)) (fun route => ?_)
      cases route with
      | intrinsic => exact evaluated
      | call => exact (executeAlong_bsound hr a shape .call).weaken shaped
      | algorithm => exact (executeAlong_bsound hr a shape .algorithm).weaken shaped
      | «extension» => exact (executeAlong_bsound hr a shape .extension).weaken shaped
    · exact evaluated

/-- The demand shell on a suspended cell: mark it, run its suspension, store a completed outcome. -/
private theorem step_suspended (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (s : EvalState) (cell : NeedCell)
    (hc : s.needs[a]? = some cell) (hst : cell.state = .suspended) :
    (NeedDemand.step ev route demand a).runState s =
      (let r := (NeedDemand.suspendedValue ev route demand a cell.suspension).runState
          { s with needs := s.needs.modify a (fun c => { c with state := .evaluating }) }
       if r.1.isIncomplete then (.error .fuelExhausted, r.2)
       else (r.1, { r.2 with needs := r.2.needs.modify a (fun c => { c with state := .completed r.1 }) })) := by
  unfold NeedDemand.step
  rw [EvalM.bind_runState]
  simp only [CallPlan.get_run, hc, hst]
  rw [EvalM.bind_runState]
  simp only [CallPlan.modify_run]
  rw [EvalM.bind_runState, CallPlan.evalAttempt_run]
  rcases (NeedDemand.suspendedValue ev route demand a cell.suspension).runState
      { s with needs := s.needs.modify a (fun cell => { cell with state := .evaluating }) } with ⟨o, t⟩
  dsimp only
  cases hi : o.isIncomplete
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [EvalM.bind_runState]
    simp only [CallPlan.modify_run]
    cases o <;> rfl
  · rfl

/-- **THE RECURSIVE VALUE DEMAND KEEPS THE COMBINED CONTRACT** (`EvalBody.demandNeedRecursive`, every address,
    every cell):
    * an address outside the heap, a completed cell (its recorded success or ordinary error) and an
      evaluating cell (`demandCycle`) answer in the entry state;
    * a suspended cell is marked evaluating: the write keeps the suspension, the published identity and the
      prepared supply, and an evaluating state holds no address, so the marked state is reached;
    * its computation then runs from that reached state over the stored suspension, which E-5's invariant
      makes valid in the heap and `Reached.stored` bounds (`suspendedValue_bsound`). On success, on an
      ordinary error and on an incomplete answer it ends in a reached state with both indexes no smaller;
    * a completed outcome is stored in the heap the computation returned, new cells included: that write
      keeps every suspension, identity and supply too, so every cell stays born and bounded. E-5 supplies
      the address validity of the stored outcome (`bodyAt_of_bounds`). -/
theorem demandNeedRecursive_keeps : bornContract.BodyAt (fun c => ∃ a, c = .demandNeedRecursive a) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, rfl⟩ hp
  have hs := hp.1
  have unchanged (o : Except Error CountedResult) : BoundsPost (.demandNeedRecursive a) s (o, s) :=
    ⟨hs.born, hs.stored, Nat.le_refl _, fun _ _ => ⟨trivial, trivial⟩⟩
  show BoundsPost (.demandNeedRecursive a) s
    ((NeedDemand.step (rec.evalSuppliedAt a) rec.planRoute rec.demandNeedRecursive a).runState s)
  cases hc : s.needs[a]? with
  | none =>
    rw [NeedControl.Production.invalid_address _ _ _ _ _ hc]
    exact unchanged _
  | some cell =>
    cases hst : cell.state with
    | completed outcome =>
      rw [NeedControl.Memo.completed_sticky _ _ _ a s cell outcome hc hst]
      exact unchanged _
    | evaluating =>
      rw [NeedControl.Production.evaluating_cycle _ _ _ a s cell hc hst]
      exact unchanged _
    | suspended =>
      rw [step_suspended _ _ _ a s cell hc hst]
      have marked : Reached { s with needs := s.needs.modify a (fun c => { c with state := .evaluating }) } :=
        reached_modify hs a _ (fun c hc' => ⟨rfl, rfl, rfl, ⟨(hs.inv.cells a c hc').susp, trivial,
          (hs.inv.cells a c hc').plan, (hs.inv.cells a c hc').callee, (hs.inv.cells a c hc').receiver⟩⟩)
      have valid : AddressInvariant.SuspV (s.needs.modify a (fun c => { c with state := .evaluating }))
          cell.suspension :=
        AddressInvariant.SuspV.mono (by simp [Array.size_modify]) (hs.inv.cells a cell hc).susp
      obtain ⟨reached, grows, _⟩ := suspendedValue_bsound hr a cell.suspension _ marked
        ⟨valid, (hs.stored a cell hc).1⟩
      dsimp only
      split
      · exact ⟨reached.born, reached.stored, grows.2, fun _ h => nomatch h⟩
      · refine ⟨fun b stored hb => ?_, fun b stored hb => ?_, grows.2, fun _ _ => ⟨trivial, trivial⟩⟩
        all_goals
          change (Array.modify _ a _)[b]? = some stored at hb
          rw [CallPlan.modify_get] at hb
          split at hb
        · rename_i same
          subst same
          cases found : (((NeedDemand.suspendedValue (rec.evalSuppliedAt a) rec.planRoute
              rec.demandNeedRecursive a cell.suspension).runState _).2.needs[a]?) with
          | none => rw [found] at hb; cases hb
          | some before => rw [found] at hb; cases hb; exact reached.born a before found
        · exact reached.born b stored hb
        · rename_i same
          subst same
          cases found : (((NeedDemand.suspendedValue (rec.evalSuppliedAt a) rec.planRoute
              rec.demandNeedRecursive a cell.suspension).runState _).2.needs[a]?) with
          | none => rw [found] at hb; cases hb
          | some before => rw [found] at hb; cases hb; exact reached.stored a before found
        · exact reached.stored b stored hb

/-- info: 'KatLang.HeapInsertionCellsBorn.demandNeedRecursive_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms demandNeedRecursive_keeps

/-! ## The collection binder

`EvalBody.bindSequenceBuiltinArguments`, restated by `HeapInsertionBinderExits.body_eq`: the arity gate, the
retained-collector probe, and on a miss the collection item's demand and the remaining exits. The probe reads
stored suspensions and asks the evaluator for static selections in their stored callers, which
`Reached.stored` bounds. Its own steps write nothing but input records, so a walk that exhausts the entry
heap's size leaves a reached state exactly as a hit and a terminal miss do. -/

/-- The structure callback of a path step carries its enclosing chase's visits. -/
private abbrev chaseStructure (rec : EvalRec) (project : Bool) (visited : List AliasChaseKey)
    (receiver : Algorithm) (stepCtx : EvalCtx) : EvalM (Option Algorithm) := do
  match ← rec.resolveAliasChase false project receiver stepCtx visited none with
  | .identity found _ => pure (some found)
  | _ => pure none

/-- The static structure of a path step's receiver: one structure chase in the step's context. -/
private theorem structureVia_bsound {rec : EvalRec} (hr : BoundedRec rec) (project : Bool) (visited : List AliasChaseKey)
    (receiver : Algorithm) (stepCtx : EvalCtx)
    {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BAlg s.lexicalActivations.size receiver ∧ BCtx s.lexicalActivations.size stepCtx) :
    BSound P (chaseStructure rec project visited receiver stepCtx)
      (fun o s => bnd s.lexicalActivations.size o) := by
  unfold chaseStructure
  refine BSound.bind (call_bound hr (.resolveAliasChase false project receiver stepCtx visited none)
    (fun s h => ⟨(hp s h).1, (hp s h).2, fun _ _ => trivial, fun _ e => nomatch e⟩)) mono (fun chased => ?_)
  cases chased with
  | identity found last => exact BSound.pure _ (fun _ h x e => by cases e; exact h.2.1)
  | valueView alias => exact BSound.pure _ (fun _ _ _ e => nomatch e)
  | runtime alias => exact BSound.pure _ (fun _ _ _ e => nomatch e)

/-- The structure callback of a member edge's route decision (`aliasStepIsRuntime`): the static chase in the
    enclosing chase's visits, whose runtime end is the decision's runtime-receiver failure. -/
private abbrev routeStructure (rec : EvalRec) (visited : List AliasChaseKey)
    (receiver : Algorithm) (stepCtx : EvalCtx) : EvalM (Option Algorithm) := do
  match ← rec.resolveAliasChase false false receiver stepCtx visited none with
  | .identity found _ => pure (some found)
  | _ => .error (Error.illegalInEval aliasRuntimeReceiverMessage)

/-- The route decision's structure of a receiver: one static chase in the step's context. -/
private theorem routeStructureVia_bsound {rec : EvalRec} (hr : BoundedRec rec) (visited : List AliasChaseKey)
    (receiver : Algorithm) (stepCtx : EvalCtx)
    {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BAlg s.lexicalActivations.size receiver ∧ BCtx s.lexicalActivations.size stepCtx) :
    BSound P (routeStructure rec visited receiver stepCtx)
      (fun o s => bnd s.lexicalActivations.size o) := by
  unfold routeStructure
  refine BSound.bind (call_bound hr (.resolveAliasChase false false receiver stepCtx visited none)
    (fun s h => ⟨(hp s h).1, (hp s h).2, fun _ _ => trivial, fun _ e => nomatch e⟩)) mono (fun chased => ?_)
  cases chased with
  | identity found last => exact BSound.pure _ (fun _ h x e => by cases e; exact h.2.1)
  | valueView alias => exact BSound.error _
  | runtime alias => exact BSound.error _

/-- The member steps of a static path: each receiver's structure is asked in the step's context, and each
    declared member is wired to its receiver there. -/
private theorem navigate_bsound {rec : EvalRec} (hr : BoundedRec rec) (project : Bool) (visited : List AliasChaseKey)
    (stepCtx : EvalCtx) (notStatic : Error) :
    ∀ (steps : List Ident) (value : Algorithm) (last : Option ResolvedProperty) (receiverName : String)
      {P : EvalState → Prop}, GMono P →
      (∀ s, P s → BAlg s.lexicalActivations.size value ∧ bnd s.lexicalActivations.size last ∧
        BCtx s.lexicalActivations.size stepCtx) →
      BSound P (aliasStepNavigateWith (chaseStructure rec project visited) stepCtx notStatic value last
        receiverName steps) (fun o s => bnd s.lexicalActivations.size o)
  | [], value, last, _, P, _, hp => by
    rw [aliasStepNavigateWith]
    exact BSound.pure _ (fun s h => (hp s h).2.1)
  | member :: rest, value, last, receiverName, P, mono, hp => by
    rw [aliasStepNavigateWith]
    refine BSound.bind (structureVia_bsound hr project visited value stepCtx mono (fun s h => ⟨(hp s h).1, (hp s h).2.2⟩)) mono
      (fun found => ?_)
    cases found with
    | none => exact BSound.error _
    | some receiver =>
      dsimp only
      cases hprop : Algorithm.lookupPropDefAny? receiver member with
      | none =>
        dsimp only
        split <;> exact BSound.error _
      | some p =>
        dsimp only
        -- A member the receiver declares twice is refused (`memberDuplicate?`).
        cases memberDuplicate? receiver member with
        | some duplicate => exact BSound.error _
        | none =>
        dsimp only
        cases admitMember? stepCtx receiver p with
        | none => exact BSound.error _
        | some reads =>
          dsimp only
          have mr : GMono (fun s => P s ∧ bnd s.lexicalActivations.size (some receiver)) :=
            mono.and (fun _ _ g h => Bnd.mono g.2 (some receiver) h)
          refine bind_keep mr noteMemberAccess_bsound (fun _ => ?_)
          refine navigate_bsound hr project visited stepCtx notStatic rest _ _ _ mr (fun s h => ?_)
          have hrec : BAlg s.lexicalActivations.size receiver := h.2 receiver rfl
          have hb := bnd_lookupPropDefAny hrec hprop
          have wired := childOfInContext_bnd hrec hb (hp s h.1).2.2
          exact ⟨wired, fun x e => by cases e; exact ⟨hrec, bProp_of_alg hb, wired⟩, (hp s h.1).2.2⟩

/-- The member steps of a route decision's receiver path: as `navigate_bsound`, each receiver read through
    the route decision's static structure (`routeStructure`). -/
private theorem routeNavigate_bsound {rec : EvalRec} (hr : BoundedRec rec) (visited : List AliasChaseKey)
    (stepCtx : EvalCtx) (notStatic : Error) :
    ∀ (steps : List Ident) (value : Algorithm) (last : Option ResolvedProperty) (receiverName : String)
      {P : EvalState → Prop}, GMono P →
      (∀ s, P s → BAlg s.lexicalActivations.size value ∧ bnd s.lexicalActivations.size last ∧
        BCtx s.lexicalActivations.size stepCtx) →
      BSound P (aliasStepNavigateWith (routeStructure rec visited) stepCtx notStatic value last
        receiverName steps) (fun o s => bnd s.lexicalActivations.size o)
  | [], value, last, _, P, _, hp => by
    rw [aliasStepNavigateWith]
    exact BSound.pure _ (fun s h => (hp s h).2.1)
  | member :: rest, value, last, receiverName, P, mono, hp => by
    rw [aliasStepNavigateWith]
    refine BSound.bind (routeStructureVia_bsound hr visited value stepCtx mono (fun s h => ⟨(hp s h).1, (hp s h).2.2⟩)) mono
      (fun found => ?_)
    cases found with
    | none => exact BSound.error _
    | some receiver =>
      dsimp only
      cases hprop : Algorithm.lookupPropDefAny? receiver member with
      | none =>
        dsimp only
        split <;> exact BSound.error _
      | some p =>
        dsimp only
        -- A member the receiver declares twice is refused (`memberDuplicate?`).
        cases memberDuplicate? receiver member with
        | some duplicate => exact BSound.error _
        | none =>
        dsimp only
        cases admitMember? stepCtx receiver p with
        | none => exact BSound.error _
        | some reads =>
          dsimp only
          have mr : GMono (fun s => P s ∧ bnd s.lexicalActivations.size (some receiver)) :=
            mono.and (fun _ _ g h => Bnd.mono g.2 (some receiver) h)
          refine bind_keep mr noteMemberAccess_bsound (fun _ => ?_)
          refine routeNavigate_bsound hr visited stepCtx notStatic rest _ _ _ mr (fun s h => ?_)
          have hrec : BAlg s.lexicalActivations.size receiver := h.2 receiver rfl
          have hb := bnd_lookupPropDefAny hrec hprop
          have wired := childOfInContext_bnd hrec hb (hp s h.1).2.2
          exact ⟨wired, fun x e => by cases e; exact ⟨hrec, bProp_of_alg hb, wired⟩, (hp s h.1).2.2⟩

/-- The binding a static path selects: the noted lexical lookup of its head name, or its block head wired to
    the site, then the member steps. -/
private theorem staticPathSelect_bsound {rec : EvalRec} (hr : BoundedRec rec) (project : Bool) (visited : List AliasChaseKey)
    (owner : Algorithm) (target : Expr)
    (stepCtx : EvalCtx) {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BAlg s.lexicalActivations.size owner ∧ BExpr s.lexicalActivations.size target ∧
      BCtx s.lexicalActivations.size stepCtx) :
    BSound P (staticPathSelectWith (chaseStructure rec project visited) owner target stepCtx)
      (fun r s => bnd s.lexicalActivations.size r) := by
  unfold staticPathSelectWith
  split
  · exact BSound.error _
  · rename_i name steps hpath
    refine BSound.bind (lookupNoted_bsound mono (fun s h => ⟨(hp s h).1, (hp s h).2.2⟩)) mono (fun resolved => ?_)
    have mr : GMono (fun s => P s ∧ bnd s.lexicalActivations.size resolved) :=
      mono.and (fun _ _ g h => Bnd.mono g.2 resolved h)
    refine BSound.bind (navigate_bsound hr project visited stepCtx _ steps resolved.alg (some resolved) name mr
      (fun s h => ⟨h.2.2.2, fun x e => by cases e; exact h.2, (hp s h.1).2.2⟩)) mr (fun found => ?_)
    cases found with
    | some r => exact BSound.pure _ (fun _ h => h.2 r rfl)
    | none => exact BSound.error _
  · rename_i block steps hpath
    refine BSound.bind (navigate_bsound hr project visited stepCtx _ steps (wireToCaller stepCtx block) none _ mono
      (fun s h => ⟨wireToCaller_bnd (hp s h).2.2 (bnd_staticAliasPath_head (hp s h).2.1 hpath),
        (fun _ e => nomatch e), (hp s h).2.2⟩)) mono (fun found => ?_)
    cases found with
    | some r => exact BSound.pure _ (fun _ h => h.2 r rfl)
    | none => exact BSound.error _
  · exact BSound.error _

/-- Checking the runtime route of a static receiver navigates with the enclosing visits.
    The final structure projection receives the selected member's current scope bound. -/
private theorem aliasRoute_bsound {rec : EvalRec} (hr : BoundedRec rec) (visited : List AliasChaseKey)
    (receiver : Expr) (member : Ident) (ctx : EvalCtx) {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BExpr s.lexicalActivations.size receiver ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (aliasRouteIsIntrinsicWith (routeStructure rec visited) receiver member ctx) (fun _ _ => True) := by
  let notStatic := Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName receiver))
  have finish (found : Option ResolvedProperty) {R : EvalState → Prop} (mr : GMono R)
      (hb : ∀ t, R t → bnd t.lexicalActivations.size found ∧ BCtx t.lexicalActivations.size ctx) :
      BSound R (do
        let nav ← match found with
          | some p => routeStructure rec visited p.alg ctx
          | none => .error notStatic
        match selectDotEdge ctx receiver member nav with
        | .ok (.miss .algorithm) => pure true
        | _ => pure false) (fun _ _ => True) := by
    cases found with
    | none => exact BSound.throw_bind _ _
    | some p =>
      refine bind_keep mr ((routeStructureVia_bsound hr visited p.alg ctx mr
        (fun s h => ⟨((hb s h).1 p rfl).2.2, (hb s h).2⟩)).post (fun _ _ _ => trivial)) (fun nav => ?_)
      dsimp only
      split <;> exact BSound.pure _ (fun _ _ => trivial)
  unfold aliasRouteIsIntrinsicWith
  dsimp only
  split
  · rename_i name steps path
    split
    · rename_i owner rest stack
      refine BSound.bind (lookupNoted_bsound mono (fun s h => ⟨(hp s h).2.1 owner
        (by rw [stack]; exact List.mem_cons_self), (hp s h).2⟩)) mono (fun resolved => ?_)
      have mr : GMono (fun s => P s ∧ bnd s.lexicalActivations.size resolved) :=
        mono.and (fun _ _ g h => Bnd.mono g.2 resolved h)
      refine BSound.bind (routeNavigate_bsound hr visited ctx _ steps resolved.alg (some resolved) name mr
        (fun s h => ⟨h.2.2.2, fun _ he => by cases he; exact h.2, (hp s h.1).2⟩)) mr (fun found => ?_)
      exact finish found (mr.and (fun _ _ g h => Bnd.mono g.2 found h)) (fun s h => ⟨h.2, (hp s h.1.1).2⟩)
    · exact BSound.throw_bind _ _
  · rename_i block steps path
    refine BSound.bind (routeNavigate_bsound hr visited ctx _ steps (wireToCaller ctx block) none _ mono
      (fun s h => ⟨wireToCaller_bnd (hp s h).2 (bnd_staticAliasPath_head (hp s h).1 path),
        (fun _ he => nomatch he), (hp s h).2⟩)) mono (fun found => ?_)
    exact finish found (mono.and (fun _ _ g h => Bnd.mono g.2 found h)) (fun s h => ⟨h.2, (hp s h.1).2⟩)
  · exact BSound.throw_bind _ _

/-- The runtime-step test preserves the birth invariant when the receiver route succeeds
    and when an ordinary error selects the runtime row. -/
theorem aliasStepIsRuntime_keeps : bornContract.BodyAt (fun c =>
    ∃ a target ctx visited, c = .aliasStepIsRuntime a target ctx visited) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, target, ctx, visited, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.aliasStepIsRuntime a target ctx visited
  have mono := gmono_pre c
  change BSound (Inputs c) (EvalBody.aliasStepIsRuntime rec a target ctx visited) (fun _ _ => True)
  unfold EvalBody.aliasStepIsRuntime
  split
  · exact BSound.pure _ (fun _ _ => trivial)
  · split
    · rename_i receiver name fallback he
      split
      · exact BSound.pure _ (fun _ _ => trivial)
      · split
        · exact BSound.pure _ (fun _ _ => trivial)
        · have hb (t : EvalState) (p : Inputs c t) :
              BExpr t.lexicalActivations.size receiver ∧ BCtx t.lexicalActivations.size (ctx.push a) := by
            exact ⟨p.2.2.1.1, push_bnd p.2.1 p.2.2.2.1⟩
          refine bind_keep mono (BSound.attempt (Q := fun _ _ => True) ?_ |>.post (fun _ _ _ => trivial))
            (fun outcome => ?_)
          · split
            · exact aliasRoute_bsound hr visited receiver name (ctx.push a) mono hb
            · exact call_bound hr (.algorithmIntrinsicRoute receiver (ctx.push a)) hb
          · cases outcome <;> exact BSound.pure _ (fun _ _ => trivial)
    · exact BSound.pure _ (fun _ _ => trivial)

/-- A CALLABLE publication changes only the callable field at its own address.
    A published identity must be bounded by the activations in the post-demand heap. -/
private theorem writeCallable_bsound {P : EvalState → Prop} (a : Nat) (v : NeedCallableState)
    (hv : ∀ s, P s → bnd s.lexicalActivations.size v) :
    BSound P (modify fun s => NeedControl.Projection.setCallable a v s) (fun _ _ => True) := by
  intro s hs ps
  rw [CallPlan.modify_run]
  let f := fun (c : NeedCell) => { c with callable := v }
  have cells (b : Nat) (c : NeedCell) (h : (s.needs.modify a f)[b]? = some c) :
      ∃ old, s.needs[b]? = some old ∧ (c = old ∨ c = f old) := by
    rw [CallPlan.modify_get] at h
    split at h
    · cases hc : s.needs[b]? with
      | none => simp [hc] at h
      | some old => exact ⟨old, rfl, .inr (by simpa [hc] using h.symm)⟩
    · exact ⟨c, h, .inl rfl⟩
  refine ⟨⟨AddressInvariant.inv_modify hs.inv a f (fun old hc =>
    let h := hs.inv.cells a old hc
    ⟨rfl, h.susp, h.state, h.plan, h.callee, h.receiver⟩), ?_, ?_⟩,
    ⟨by simp [NeedControl.Projection.setCallable, Array.size_modify], Nat.le_refl _⟩, fun _ _ => trivial⟩
  · intro b c hc
    obtain ⟨old, atOld, eq | eq⟩ := cells b c hc <;> rw [eq] <;> exact hs.born b old atOld
  · intro b c hc
    obtain ⟨old, atOld, rfl | rfl⟩ := cells b c hc
    · exact hs.stored b _ atOld
    · exact ⟨(hs.stored b old atOld).1, hv s ps, (hs.stored b old atOld).2.2⟩

private theorem projectSuspension_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat)
    (susp : NeedSuspension) {P : EvalState → Prop} (hp : ∀ s, P s → bnd s.lexicalActivations.size susp) :
    BSound P (NeedProjection.suspended (rec.projectNeedWrittenAt a) susp) (fun x t => bnd t.lexicalActivations.size x) := by
  cases susp with
  | expression e ctx env =>
    simp only [NeedProjection.suspended]
    split
    · exact BSound.pure _ (fun _ _ _ he => nomatch he)
    · exact call_bound hr (.projectNeedWrittenAt a e ctx) hp
  | _ => exact BSound.pure _ (fun _ _ _ he => nomatch he)

/-- Projecting a suspended callable preserves birth through the projecting marker, the
    recursive projection, and memoization of its actual outcome. -/
theorem projectNeedCallable_keeps : bornContract.BodyAt (fun c => ∃ a, c = .projectNeedCallable a) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c st ⟨a, rfl⟩ hp
  apply bounds_from_run (s := st) _ hp
  change BSound _ (NeedProjection.step _ a) (fun x s => bnd s.lexicalActivations.size x)
  unfold NeedProjection.step
  refine BSound.get_bind (fun s hs _ => ?_)
  cases hc : s.needs[a]? with
  | none => exact bsoundAt_throw hs _
  | some cell =>
    dsimp only
    cases hcall : cell.callable with
    | projecting => exact bsoundAt_throw hs _
    | projected outcome =>
      have saved := (hs.stored a cell hc).2.1
      rw [hcall] at saved
      cases outcome with
      | ok x => exact bsoundAt_pure hs _ (saved _ rfl)
      | error err => exact bsoundAt_throw hs err
    | unprojected =>
      let P := fun t : EvalState => bnd t.lexicalActivations.size cell.suspension
      have mono : GMono P := fun _ _ g h => Bnd.mono g.2 cell.suspension h
      refine BSound.at (P := P) ?_ hs (hs.stored a cell hc).1
      refine bind_keep mono (writeCallable_bsound a .projecting (fun _ _ => trivial)) (fun _ => ?_)
      refine BSound.bind ((projectSuspension_bsound hr a cell.suspension (fun _ h => h)).attempt) mono
        (fun outcome => ?_)
      have mo : GMono (fun t => P t ∧ bnd t.lexicalActivations.size outcome) :=
        mono.and (fun _ _ g h => Bnd.mono g.2 outcome h)
      refine bind_keep mo (writeCallable_bsound a (.projected outcome) (fun _ h => h.2)) (fun _ => ?_)
      cases outcome with
      | ok x => exact BSound.pure _ (fun _ h => h.2 _ rfl)
      | error err => exact BSound.throw err

/-- The supplied expression bounds its link receiver on the intrinsic route. -/
theorem projectNeedWrittenAt_keeps : bornContract.BodyAt (fun c =>
    ∃ a source caller, c = .projectNeedWrittenAt a source caller) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨a, source, caller, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.projectNeedWrittenAt a source caller
  have ordinary := call_bound (P := Inputs c) hr (.projectNeedWritten source caller) (fun _ h => h.2)
  change BSound (Inputs c) (EvalBody.projectNeedWrittenAt rec a source caller) _
  unfold EvalBody.projectNeedWrittenAt
  cases he : linkEdge? source with
  | none => exact ordinary
  | some p =>
    obtain ⟨receiver, fallback⟩ := p
    refine bind_keep (gmono_pre c) (call_bound hr (.algorithmIntrinsicRoute receiver caller)
      (fun _ h => ⟨(linkEdge_bnd he h.2.1).1, h.2.2⟩)) (fun route => ?_)
    cases route with
    | false => exact ordinary
    | true => exact call_bound hr (.linkCallable a) (fun _ _ => trivial)

/-- Resolve the structure of a written alias. Projection errors that only report absence
    return no identity. A runtime step propagates the structure channel's ordinary failure. -/
private theorem writtenAlias_bsound {rec : EvalRec} (hr : BoundedRec rec) (alias : Algorithm) (caller : EvalCtx)
    {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BAlg s.lexicalActivations.size alias ∧ BCtx s.lexicalActivations.size caller) :
    BSound P (do
      match ← evalAttempt (rec.resolveAliasChase false false alias caller [] none) with
      | .ok (.runtime _) => rec.resolveAliasStructure alias caller
      | _ =>
        match ← evalAttempt (rec.resolveAliasStructure alias caller) with
        | .ok identity => pure identity
        | .error err => if isLiftableArgResolutionError err then pure none else throw err)
      (fun x t => bnd t.lexicalActivations.size x) := by
  refine bind_keep mono ((chase_bound hr false false alias caller hp).attempt.post (fun _ _ _ => trivial))
    (fun outcome => ?_)
  have hs := call_bound hr (.resolveAliasStructure alias caller) hp
  split
  · exact hs
  · refine BSound.bind hs.attempt mono (fun r => ?_)
    cases r with
    | ok x => exact BSound.pure _ (fun _ h => h.2 _ rfl)
    | error err =>
      dsimp only
      split
      · exact BSound.pure _ (fun _ _ _ he => nomatch he)
      · exact BSound.throw _

/-- Written expressions project through their resolved or selected algorithm. Each identity
    returned to the CALLABLE shell is bounded in the state where it is published. -/
theorem projectNeedWritten_keeps : bornContract.BodyAt (fun c =>
    ∃ source caller, c = .projectNeedWritten source caller) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c st ⟨source, caller, rfl⟩ pre
  apply bounds_from_run (s := st) _ pre
  let c := EvalCall.projectNeedWritten source caller
  have mono := gmono_pre c
  change BSound (Inputs c) (EvalBody.projectNeedWritten rec source caller) (fun x t => bnd t.lexicalActivations.size x)
  unfold EvalBody.projectNeedWritten
  split
  · refine BSound.bind (call_bound hr (.projectNeedStructuralMember _ caller) (fun _ h => h.2)) mono
      (fun selected => ?_)
    cases selected with
    | none => exact BSound.pure _ (fun _ _ _ he => nomatch he)
    | some a => exact call_bound hr (.resolveAliasStructure a caller) (fun _ h => ⟨h.2 _ rfl, h.1.2.2⟩)
  · dsimp only
    split
    · rename_i name _
      split
      · rename_i owner rest stack
        refine BSound.bind ((lookupNoted_bsound mono (fun s h => ⟨h.2.2.1 owner
          (by rw [stack]; exact List.mem_cons_self), h.2.2⟩)).attempt) mono (fun r => ?_)
        cases r with
        | ok resolved =>
          dsimp only
          have mb : GMono (fun s => Inputs c s ∧ ∀ x, (Except.ok resolved : Except Error ResolvedProperty) = .ok x →
              bnd s.lexicalActivations.size x) :=
            mono.and (fun _ _ g h x hx => Bnd.mono g.2 x (h x hx))
          split
          · exact writtenAlias_bsound hr resolved.alg caller mb
              (fun _ h => ⟨(h.2 _ rfl).2.2, h.1.2.2⟩)
          · exact BSound.pure _ (fun _ h x hx => by cases hx; exact (h.2 _ rfl).2.2)
        | error err =>
          dsimp only
          split
          · exact BSound.pure _ (fun _ _ _ he => nomatch he)
          · exact BSound.throw _
      · exact BSound.error _
    · rename_i a _
      have wired (s : EvalState) (p : Inputs c s) : BAlg s.lexicalActivations.size (wireToCaller caller a) :=
        wireToCaller_bnd p.2.2 p.2.1
      split
      · rename_i eq
        rw [← eq]
        exact writtenAlias_bsound hr _ caller mono (fun s h => ⟨wired s h, h.2.2⟩)
      · exact BSound.pure _ (fun s h x hx => by cases hx; exact wired s h)
    · refine BSound.bind ((call_bound hr (.resolveAlg _ caller) (fun _ h => h.2)).attempt) mono (fun r => ?_)
      cases r with
      | ok a => exact BSound.pure _ (fun _ h x hx => by cases hx; exact h.2 _ rfl)
      | error err =>
        dsimp only
        split
        · exact BSound.pure _ (fun _ _ _ he => nomatch he)
        · exact BSound.throw _

theorem projectParameterCallable_keeps : bornContract.BodyAt (fun c =>
    ∃ name ctx, c = .projectParameterCallable name ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c st ⟨name, ctx, rfl⟩ pre
  apply bounds_from_run (s := st) _ pre
  refine bind_keep (gmono_pre _) (captured_bsound name ctx (gmono_pre _)) (fun act => ?_)
  split
  · exact call_bound hr (.projectNeedCallable _) (fun _ _ => trivial)
  · exact BSound.pure _ (fun _ _ _ he => nomatch he)

/-- Structural member projection wires the selected property to the structure returned by
    the receiver. Its scope and the caller are bounded when the result is constructed. -/
theorem projectNeedStructuralMember_keeps : bornContract.BodyAt (fun c =>
    ∃ source ctx, c = .projectNeedStructuralMember source ctx) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c st ⟨source, ctx, rfl⟩ pre
  apply bounds_from_run (s := st) _ pre
  let c := EvalCall.projectNeedStructuralMember source ctx
  have mono := gmono_pre c
  change BSound (Inputs c) (EvalBody.projectNeedStructuralMember rec source ctx) (fun x t => bnd t.lexicalActivations.size x)
  unfold EvalBody.projectNeedStructuralMember
  split
  · rename_i receiver name fallback
    refine BSound.bind (call_bound (P := Inputs c) hr (.projectNeedStructuralMember receiver ctx) (fun _ h => ⟨h.2.1.1, h.2.2⟩))
      mono (fun container => ?_)
    cases container with
    | none => exact BSound.pure _ (fun _ _ _ he => nomatch he)
    | some selected =>
      have ms : GMono (fun t => Inputs c t ∧ bnd t.lexicalActivations.size (some selected)) :=
        mono.and (fun _ _ g h => Bnd.mono g.2 (some selected) h)
      refine BSound.bind (call_bound hr (.resolveAliasStructure selected ctx)
        (fun _ h => ⟨h.2 _ rfl, h.1.2.2⟩)) ms (fun structureOf => ?_)
      cases structureOf with
      | none => exact BSound.pure _ (fun _ _ _ he => nomatch he)
      | some a =>
        dsimp only
        cases prop : Algorithm.lookupPropDefAny? a name with
        | none =>
          dsimp only
          split
          · exact BSound.throw _
          · exact BSound.pure _ (fun _ _ _ he => nomatch he)
        | some p =>
          dsimp only
          -- A member the receiver declares twice is refused (`memberDuplicate?`).
          cases memberDuplicate? a name with
          | some duplicate => exact BSound.throw _
          | none =>
          dsimp only
          cases admitMember? ctx a p with
          | none => exact BSound.throw _
          | some reads =>
            refine bind_keep (ms.and (fun _ _ g h => Bnd.mono g.2 (some a) h)) noteMemberAccess_bsound (fun _ => ?_)
            exact BSound.pure _ (fun _ h x hx => by
              cases hx
              have ha := h.2 a rfl
              exact childOfInContext_bnd ha (bnd_lookupPropDefAny ha prop) h.1.1.2.2)
  · rename_i name _
    split
    · rename_i owner rest stack
      refine BSound.bind (lookupNoted_bsound mono (fun s h => ⟨h.2.2.1 owner
        (by rw [stack]; exact List.mem_cons_self), h.2.2⟩)) mono (fun r => ?_)
      exact BSound.pure _ (fun _ h x hx => by cases hx; exact h.2.2.2)
    · exact BSound.throw _
  · exact BSound.pure _ (fun _ h x hx => by cases hx; exact wireToCaller_bnd h.2.2 h.2.1)
  · exact call_bound hr (.projectParameterCallable _ ctx) (fun _ h => h.2.2)
  · exact BSound.pure _ (fun _ _ _ he => nomatch he)

/-- Serving a retained cell changes the input records around its channel. The channel's
    bounded result survives restoration of the reader's serving owners. -/
private theorem serving_bsound {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop}
    {m : EvalM α} (owners : List Nat) (mono : GMono P) (qm : ∀ x, GMono (Q x)) (h : BSound P m Q) :
    BSound P (servingDetached owners m) Q := by
  unfold servingDetached
  refine BSound.get_bind (fun entered hs ps => ?_)
  dsimp only
  apply BSound.at (st := entered) _ hs ps
  refine bind_keep mono cellInputsStep_bsound (fun _ => ?_)
  refine BSound.bind h.attempt mono (fun outcome => ?_)
  have mo : GMono (fun t => P t ∧ ∀ x, outcome = .ok x → Q x t) :=
    mono.and (fun s t g post x hx => qm x s t g (post x hx))
  refine bind_keep mo cellInputsStep_bsound (fun _ => ?_)
  cases outcome with
  | ok x => exact BSound.pure _ (fun _ post => post.2 _ rfl)
  | error err => exact BSound.throw err

private theorem reuse_bsound {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop}
    {m : EvalM α} (cell : Nat) (ctx : EvalCtx) (mono : GMono P) (qm : ∀ x, GMono (Q x)) (h : BSound P m Q) :
    BSound P (reuseRetainedCell cell ctx m) Q :=
  bind_keep mono cellInputsStep_bsound (fun _ => serving_bsound _ mono qm h)

/-- Visiting a runtime alias projects its actual binding cell. If that cell is fresh,
    the alias, row and caller already satisfy the pre-push bounds. -/
private theorem runtimeStep_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Algorithm) (target : Expr)
    (ctx : EvalCtx) {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → HeapAddressValidity.ValidCtx s.needs ctx ∧ BAlg s.lexicalActivations.size a ∧
      BExpr s.lexicalActivations.size target ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (runtimeAliasStepWith rec.projectNeedCallable a target ctx)
      (fun r t => ∀ identity, r = .continue identity → BAlg t.lexicalActivations.size identity) := by
  unfold runtimeAliasStepWith
  refine bind_keep mono ((aliasBindingCell_bsound hp).post (fun _ _ _ => trivial)) (fun addr => ?_)
  refine BSound.bind (reuse_bsound addr ctx mono (fun x _ _ g h => Bnd.mono g.2 x h)
    (call_bound hr (.projectNeedCallable addr) (fun _ _ => trivial))) mono (fun projected => ?_)
  cases projected with
  | none => exact BSound.pure _ (fun _ _ _ he => nomatch he)
  | some alg => exact BSound.pure _ (fun _ h _ he => by cases he; exact h.2 _ rfl)

/-- Every branch of the alias chase preserves birth, including nested structure lookups
    carrying the visited keys and projection of a runtime binding cell. -/
theorem resolveAliasChase_keeps : bornContract.BodyAt (fun c =>
    ∃ fc pr a ctx visited last, c = .resolveAliasChase fc pr a ctx visited last) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨fc, pr, a, ctx, visited, last, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.resolveAliasChase fc pr a ctx visited last
  have mono := gmono_pre c
  change BSound (Inputs c) (EvalBody.resolveAliasChase rec fc pr a ctx visited last) _
  cases a with
  | alias parent opens props target id reference =>
    let step := Algorithm.alias parent opens props target id reference
    have facts (st : EvalState) (p : Inputs (.resolveAliasChase fc pr step ctx visited last) st) :
        HeapAddressValidity.ValidCtx st.needs ctx ∧ BAlg st.lexicalActivations.size step ∧
        BExpr st.lexicalActivations.size target ∧ BCtx st.lexicalActivations.size ctx :=
      ⟨p.1, p.2.1, p.2.1.2.2.2, p.2.2.1⟩
    simp only [EvalBody.resolveAliasChase]
    split
    · exact BSound.pure _ (fun _ h => ⟨h.2.1, h.2.2.2.2⟩)
    · split
      · exact BSound.error _
      · refine bind_keep mono (call_bound hr (.aliasStepIsRuntime step target ctx _)
          (fun st h => ⟨(facts st h).2.1, (facts st h).2.2.1, (facts st h).2.2.2, fun _ _ => trivial⟩))
          (fun rt => ?_)
        split
        · split
          · exact BSound.pure _ (fun _ h => h.2.1)
          · refine BSound.bind (runtimeStep_bsound hr step target ctx mono facts) mono (fun r => ?_)
            cases r with
            | terminal => exact BSound.pure _ (fun _ h => h.1.2.1)
            | «continue» identity =>
              exact call_bound hr (.resolveAliasChase fc pr identity ctx _ none)
                (fun _ h => ⟨h.2 _ rfl, h.1.2.2.1, fun _ _ => trivial, fun _ he => nomatch he⟩)
        · refine BSound.bind (staticPathSelect_bsound hr false _ step target (ctx.push step) mono
            (fun st h => ⟨(facts st h).2.1, (facts st h).2.2.1, push_bnd (facts st h).2.1 (facts st h).2.2.2⟩))
            mono (fun next => ?_)
          exact call_bound hr (.resolveAliasChase fc pr next.alg ctx _ (some (next.owner, next.binding)))
            (fun _ h => ⟨h.2.2.2, h.1.2.2.1, fun _ _ => trivial, fun _ he => by cases he; exact ⟨h.2.1, h.2.2.1⟩⟩)
  | _ => exact BSound.pure _ (fun _ h => ⟨h.2.1, h.2.2.2.2⟩)

/-- The VALUE terminal of a written static reference: a name's VALUE lookup, or a path's selection and the
    VALUE chase of the selected member. -/
private theorem staticReferenceTerminal_bsound {rec : EvalRec} (hr : BoundedRec rec) (owner : Algorithm)
    (reference : Expr) (ctx : EvalCtx) {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BAlg s.lexicalActivations.size owner ∧ BExpr s.lexicalActivations.size reference ∧
      BCtx s.lexicalActivations.size ctx) :
    BSound P (EvalBody.staticReferenceTerminal rec owner reference ctx) (fun _ _ => True) := by
  by_cases named : ∃ name, reference = .resolve name
  · obtain ⟨name, rfl⟩ := named
    rw [HeapInsertionBinderExits.staticReferenceTerminal_name]
    exact (call_bound hr (.lookupLexicalValueProperty owner name ctx)
      (fun s h => ⟨(hp s h).1, (hp s h).2.2⟩)).post (fun _ _ _ => trivial)
  · rw [HeapInsertionBinderExits.staticReferenceTerminal_path _ _ _ _ (fun name h => named ⟨name, h⟩)]
    refine BSound.bind (staticPathSelect_bsound hr false [] owner reference ctx mono hp) mono (fun selected => ?_)
    exact (call_bound hr (.resolveAliasValueTarget selected.alg ctx)
      (fun s h => ⟨h.2.2.2, (hp s h.1).2.2⟩)).post (fun _ _ _ => trivial)

/-- One hop of the retained-collector probe preserves the birth invariant across the terminal
    lookup and the subsequent read of the transparent parameter row's cell address. -/
theorem transparentRetainedCell_bsound {rec : EvalRec} (hr : BoundedRec rec) (reference : Expr)
    (ctx : EvalCtx) {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → BExpr s.lexicalActivations.size reference ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (EvalBody.transparentRetainedCell? rec reference ctx) (fun _ _ => True) := by
  unfold EvalBody.transparentRetainedCell?
  split
  · rename_i path owner rest _ stack
    refine bind_keep mono ((staticReferenceTerminal_bsound hr owner reference ctx mono
      (fun s h => ⟨(hp s h).2.1 owner (stack ▸ List.mem_cons_self), (hp s h).1, (hp s h).2⟩)).attempt.post
        (fun _ _ _ => trivial)) (fun outcome => ?_)
    cases outcome with
    | error _ => exact BSound.pure _ (fun _ _ => trivial)
    | ok terminal =>
      dsimp only
      split
      · split
        · exact BSound.pure _ (fun _ _ => trivial)
        · unfold parameterNeedAddress?
          exact bind_keep mono (captured_bsound _ _ mono) (fun _ => BSound.pure _ (fun _ _ => trivial))
      · exact BSound.pure _ (fun _ _ => trivial)
  · exact BSound.pure _ (fun _ _ => trivial)

/-- **THE RETAINED-COLLECTOR PROBE KEEPS A REACHED STATE**, at every fuel and from every address, hit or miss:
    each hop reads a stored suspended expression in its stored caller (`Reached.stored`). No premise on the
    walk's length or outcome. -/
theorem retainedCellSlice_bsound {rec : EvalRec} (hr : BoundedRec rec) (fuel : Nat) :
    ∀ (address : Nat) {P : EvalState → Prop},
      BSound P (EvalBody.retainedCellSlice? rec fuel address) (fun _ _ => True) := by
  induction fuel with
  | zero =>
    intro address P
    rw [EvalBody.retainedCellSlice?]
    exact BSound.pure _ (fun _ _ => trivial)
  | succ fuel ih =>
    intro address P
    rw [EvalBody.retainedCellSlice?]
    refine BSound.get_bind (fun st hst _ => ?_)
    split
    · exact bsoundAt_pure hst _ trivial
    · rename_i cell hc
      split
      · exact bsoundAt_pure hst _ trivial
      · exact bsoundAt_pure hst _ trivial
      · exact bsoundAt_pure hst _ trivial
      · rename_i source caller values hsusp
        have stored := (hst.stored address cell hc).1
        rw [hsusp] at stored
        have ms : GMono (fun s : EvalState =>
            BExpr s.lexicalActivations.size source ∧ BCtx s.lexicalActivations.size caller) :=
          fun _ _ g h => ⟨BExpr.mono g.2 h.1, BCtx.mono g.2 h.2⟩
        refine (bind_keep ms (transparentRetainedCell_bsound hr source caller ms (fun _ h => h))
          (fun next => ?_)).at hst stored
        cases next with
        | some n => exact ih n
        | none => exact BSound.pure _ (fun _ _ => trivial)

private theorem probeOf_bsound {rec : EvalRec} (hr : BoundedRec rec) (b : Builtin) (ci : CallableCallItem)
    {P : EvalState → Prop} : BSound P (HeapInsertionBinderExits.probeOf rec b ci) (fun _ _ => True) := by
  unfold HeapInsertionBinderExits.probeOf
  split
  · split
    · unfold EvalBody.retainedSliceAt?
      exact BSound.get_bind (fun st hst ps => (retainedCellSlice_bsound hr st.needs.size _).at hst ps)
    · exact BSound.pure _ (fun _ _ => trivial)
  · exact BSound.pure _ (fun _ _ => trivial)

/-- A prepared control holds the item's algorithm or the item itself: bounded with the item. -/
private theorem okPost_suffixItem {top : Nat} (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor)
    (item : CallableCallItem) (h : bnd top item) :
    OkPost (prepareSequenceBuiltinSuffixArgItem b d item) (fun x => bnd top x) := by
  unfold prepareSequenceBuiltinSuffixArgItem demandedSequenceBuiltinValue
  cases d.kind with
  | algorithm =>
    cases item.need? with
    | some a => exact okPost_pure trivial
    | none =>
      cases found : item.algorithm? with
      | some alg => exact okPost_pure (h.1 alg found)
      | none => cases item.error? <;> exact okPost_error _
  | value =>
    cases d.deferred
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases item.value? with
      | some v => exact okPost_bind_any (fun _ => okPost_pure trivial)
      | none =>
        simp only
        split <;> exact okPost_error_bind _
    · exact okPost_pure h
  | wholeNumber =>
    cases item.value? with
    | some v => simp only; split <;> first | exact okPost_pure trivial | exact okPost_error _
    | none => simp only; split <;> exact okPost_error _

/-- **CONTROL PREPARATION** (`prepareControls`): a strictly demanded control is the evaluator's item demand in
    the binder's context, and every prepared control is bounded with its item. -/
private theorem prepareControls_bsound {rec : EvalRec} (hr : BoundedRec rec) (b : Builtin) (ctx : EvalCtx)
    (env : ValEnv) :
    ∀ (descriptors : List SequenceBuiltinSuffixArgDescriptor) (items : List CallableCallItem)
      {P : EvalState → Prop}, GMono P →
      (∀ s, P s → bnd s.lexicalActivations.size items ∧ BCtx s.lexicalActivations.size ctx) →
      BSound P (EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env descriptors items)
        (fun controls s => bnd s.lexicalActivations.size controls)
  | [], [], _, _, _ => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls
    exact BSound.pure _ (fun _ _ _ m => nomatch m)
  | [], _ :: _, _, _, _ => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls internalSequenceBuiltinSuffixArgMetadataError
    exact BSound.error _
  | _ :: _, [], _, _, _ => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls internalSequenceBuiltinSuffixArgMetadataError
    exact BSound.error _
  | d :: ds, x :: xs, P, mono, hp => by
    rw [HeapInsertionPendingCandidates.prepareControls_cons]
    have demanded : BSound P ((match d.kind with
        | .algorithm => pure x
        | _ => if d.deferred then pure x else rec.demandSequenceBuiltinCallItemValue x ctx env) :
          EvalM CallableCallItem) (fun item s => bnd s.lexicalActivations.size item) := by
      have kept : BSound P (pure x : EvalM CallableCallItem) (fun item s => bnd s.lexicalActivations.size item) :=
        BSound.pure x (fun s h => (hp s h).1 x List.mem_cons_self)
      cases d.kind
      · exact kept
      all_goals
        dsimp only
        cases d.deferred
        · exact call_bound hr (.demandSequenceBuiltinCallItemValue x ctx env)
            (fun s h => ⟨(hp s h).1 x List.mem_cons_self, (hp s h).2⟩)
        · exact kept
    refine BSound.bind demanded mono (fun item => ?_)
    have mi : GMono (fun s => P s ∧ bnd s.lexicalActivations.size item) :=
      mono.and (fun _ _ g h => Bnd.mono g.2 item h)
    refine BSound.bind (bsound_stateFree
      (HeapInsertionPendingCandidates.prepareSequenceBuiltinSuffixArgItem_stateless b d item)
      (R := fun prepared s => bnd s.lexicalActivations.size prepared)
      (fun s h => okPost_suffixItem b d item h.2)) mi (fun prepared => ?_)
    have mp : GMono (fun s => (P s ∧ bnd s.lexicalActivations.size item) ∧
        bnd s.lexicalActivations.size prepared) := mi.and (fun _ _ g h => Bnd.mono g.2 prepared h)
    refine BSound.bind (prepareControls_bsound hr b ctx env ds xs mp
      (fun s h => ⟨fun y m => (hp s h.1.1).1 y (List.mem_cons_of_mem _ m), (hp s h.1.1).2⟩)) mp (fun tail => ?_)
    refine BSound.pure _ (fun s h y m => ?_)
    rcases List.mem_cons.mp m with rfl | later
    · exact h.1.2
    · exact h.2 y later

/-- An indexed VALUE demand: a deferred item's own cell, any other item as it is. -/
private theorem forcePosition_bsound {rec : EvalRec} (hr : BoundedRec rec) {P : EvalState → Prop} (mono : GMono P)
    (v : Result) : BSound P (forcePosition rec.demandNeedRecursive v) (fun _ _ => True) := by
  unfold forcePosition
  split
  · exact (bsound_map _ (call_bound hr (.demandNeedRecursive _) (fun _ _ => trivial))
      (fun _ _ _ => trivial)).nested mono
  · exact BSound.pure _ (fun _ _ => trivial)

/-- Position discovery of a pending list: each verdict cell's demand, each accepted position's visit. -/
private theorem discover_bsound {rec : EvalRec} (hr : BoundedRec rec) {P : EvalState → Prop} (mono : GMono P)
    (visit : Nat → EvalM Result) (hv : ∀ cell, BSound P (visit cell) (fun _ _ => True)) :
    ∀ (candidates : List (Nat × Nat)) (limit : Option Nat),
      BSound P (LazyList.discover rec.demandNeedRecursive visit limit candidates) (fun _ _ => True)
  | [], limit => by
    rw [LazyList.discover]
    exact BSound.pure _ (fun _ _ => trivial)
  | (cell, verdictCell) :: rest, limit => by
    rw [LazyList.discover]
    by_cases full : (limit == some 0) = true
    · simp only [full, ↓reduceIte]
      exact BSound.pure _ (fun _ _ => trivial)
    · simp only [full, Bool.false_eq_true, ↓reduceIte]
      refine bind_keep mono ((call_bound hr (.demandNeedRecursive verdictCell) (fun _ _ => trivial)).post
        (fun _ _ _ => trivial)) (fun demanded => ?_)
      have judged : BSound P (LazyList.verdict demanded.fst) (fun _ _ => True) := by
        unfold LazyList.verdict
        split
        · exact BSound.pure _ (fun _ _ => trivial)
        · exact BSound.error _
      refine bind_keep mono judged (fun accepted => ?_)
      cases accepted with
      | true =>
        refine bind_keep mono (hv cell) (fun item => ?_)
        exact bind_keep mono (discover_bsound hr mono visit hv rest _)
          (fun tail => BSound.pure _ (fun _ _ => trivial))
      | false => exact discover_bsound hr mono visit hv rest limit

/-- The one-level collection view the ordinary binding reads: discovered positions, or a forced level. -/
private theorem collectionPositions_bsound {rec : EvalRec} (hr : BoundedRec rec) {P : EvalState → Prop}
    (mono : GMono P) (b : Builtin) (v : Result) :
    BSound P (collectionPositions rec.demandNeedRecursive b v) (fun _ _ => True) := by
  unfold collectionPositions
  split
  · unfold discoveredPositions
    split
    · exact discover_bsound hr mono _ (fun cell => BSound.pure _ (fun _ _ => trivial)) _ _
    · exact BSound.pure _ (fun _ _ => trivial)
  · refine bsound_map _ (Q := fun _ _ => True) ?_ (fun _ _ _ => trivial)
    unfold forceLevel
    split
    · exact bsound_map _ ((BSound.mapM mono (Q := fun _ _ => True) (fun _ _ _ _ h => h) _
        (fun x _ => forcePosition_bsound hr mono x)).post (fun _ _ _ => trivial)) (fun _ _ _ => trivial)
    · exact bsound_map _ (discover_bsound hr mono _ (fun cell => forcePosition_bsound hr mono _) _ _)
        (fun _ _ _ => trivial)
    · exact BSound.pure _ (fun _ _ => trivial)

private theorem collectNumbers_bsound {P : EvalState → Prop} (mono : GMono P) (b : Builtin) :
    ∀ (items : List Result) (index : Nat),
      BSound P (collectSingleAtomicNumbers b index items) (fun _ _ => True)
  | [], _ => by
    rw [collectSingleAtomicNumbers]
    exact BSound.pure _ (fun _ _ => trivial)
  | item :: rest, index => by
    rw [collectSingleAtomicNumbers]
    split
    · exact bind_keep mono (collectNumbers_bsound mono b rest _) (fun _ => BSound.pure _ (fun _ _ => trivial))
    · exact BSound.error _

/-- The prepared input: the empty-collection policy and the numeric projection read and write no state. -/
private theorem prepareInput_bsound {P : EvalState → Prop} (mono : GMono P) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (collected : CollectedSequenceBuiltinInput) :
    BSound P (prepareSequenceBuiltinInput b metadata collected) (fun _ _ => True) := by
  unfold prepareSequenceBuiltinInput applySequenceBuiltinEmptyPolicy
  have policy : BSound P (match metadata.emptyPolicy with
      | .allowEmpty => pure collected
      | .requireAnyItem =>
          if collected.totalItemCount = 0 then
            .error (Error.illegalInEval s!"{builtinDisplayName b} requires a non-empty collection")
          else pure collected
      | .requireSelectablePosition =>
          if collected.totalItemCount = 0 then
            .error (Error.withContext
              s!"{builtinDisplayName b} selects from an empty collection, which has no position to select"
              Error.badIndex)
          else pure collected : EvalM CollectedSequenceBuiltinInput) (fun _ _ => True) := by
    cases metadata.emptyPolicy with
    | allowEmpty => exact BSound.pure _ (fun _ _ => trivial)
    | requireAnyItem => dsimp only; split <;> first | exact BSound.error _ | exact BSound.pure _ (fun _ _ => trivial)
    | requireSelectablePosition =>
      dsimp only; split <;> first | exact BSound.error _ | exact BSound.pure _ (fun _ _ => trivial)
  refine bind_keep mono policy (fun kept => ?_)
  cases metadata.itemShapeConstraint with
  | any => exact BSound.pure _ (fun _ _ => trivial)
  | singleNumeric =>
    dsimp only
    exact bind_keep mono (collectNumbers_bsound mono b _ _) (fun _ => BSound.pure _ (fun _ _ => trivial))

/-- **THE BINDER AFTER A PROBE MISS** (`HeapInsertionBinderExits.afterProbe`), every exit: the collection item's
    demand, a missing value's refusal, an argument view, a pending list a stage keeps, and the ordinary
    preparation with its position reads and controls. -/
private theorem afterProbe_bsound {rec : EvalRec} (hr : BoundedRec rec) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx) (env : ValEnv) (ci : CallableCallItem)
    (rest : List CallableCallItem) {P : EvalState → Prop} (mono : GMono P)
    (hp : ∀ s, P s → bnd s.lexicalActivations.size ci ∧ bnd s.lexicalActivations.size rest ∧
      BCtx s.lexicalActivations.size ctx) :
    BSound P (HeapInsertionBinderExits.afterProbe rec b metadata ctx env ci rest)
      (fun bound s => bnd s.lexicalActivations.size bound) := by
  have controls := prepareControls_bsound hr b ctx env metadata.suffixArgs rest mono
    (fun s h => ⟨(hp s h).2.1, (hp s h).2.2⟩)
  have afterValue (v : Result) : BSound P (match pendingStageCandidates? b v with
      | some candidates => do
        let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs rest
        pure (BoundSequenceBuiltinArguments.pendingCandidates candidates suffixArgs)
      | _ => do
        let collectionValues ← collectionPositions rec.demandNeedRecursive b v
        let preparedInput ← prepareSequenceBuiltinInput b metadata { items := collectionValues }
        let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs rest
        pure (BoundSequenceBuiltinArguments.ordinary preparedInput suffixArgs))
      (fun bound s => bnd s.lexicalActivations.size bound) := by
    cases pendingStageCandidates? b v with
    | some candidates => exact BSound.bind controls mono (fun suffix => BSound.pure _ (fun _ h => h.2))
    | none =>
      refine bind_keep mono (collectionPositions_bsound hr mono b v) (fun values => ?_)
      refine bind_keep mono (prepareInput_bsound mono b metadata _) (fun input => ?_)
      exact BSound.bind controls mono (fun suffix => BSound.pure _ (fun _ h => h.2))
  unfold HeapInsertionBinderExits.afterProbe
  refine bind_keep mono ((call_bound hr (.demandSequenceBuiltinCallItemValue ci ctx env)
    (fun s h => ⟨(hp s h).1, (hp s h).2.2⟩)).post (fun _ _ _ => trivial)) (fun item => ?_)
  cases item.value? with
  | none => cases sequenceBuiltinValueDemandError? item <;> exact BSound.throw_bind _ _
  | some v =>
    simp only [EvalM.pure_bind]
    cases v with
    | argView view =>
      dsimp only
      cases b.readsArgumentView
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact BSound.throw_bind _ _
      · simp only [↓reduceIte]
        exact BSound.pure _ (fun _ _ => trivial)
    | atom n => exact afterValue (.atom n)
    | str t => exact afterValue (.str t)
    | bool x => exact afterValue (.bool x)
    | sequenceValue rs => exact afterValue (.sequenceValue rs)
    | listValue rs => exact afterValue (.listValue rs)
    | callRef c => exact afterValue (.callRef c)
    | deferred c => exact afterValue (.deferred c)
    | pendingList cs => exact afterValue (.pendingList cs)

/-- **EVERY COLLECTION BINDER KEEPS THE COMBINED CONTRACT** (`EvalBody.bindSequenceBuiltinArguments`).
    For every builtin, metadata and argument list, assume the request satisfies `bornContract.Pre` and
    the recursive evaluator preserves the contract.
    * a supply of the wrong cardinality is refused in the entry state;
    * past the arity gate, a builtin that observes a retained collector probes from the collection item's cell
      (`probeOf_bsound`): the walk keeps the state reached whether it finds a slice, misses at a terminal or
      exhausts the entry heap's size;
    * on a hit the controls are prepared and the slice is returned;
    * on a miss the collection item is demanded (`demandSequenceBuiltinCallItemValue`, itself covered, which
      demands the cell through `demandNeedRecursive_keeps`) and the binder returns an argument view, a pending
      list's candidates, or the ordinary prepared input (`afterProbe_bsound`).
    Every answer, an ordinary error included, ends in a reached state, and a bound result's controls are
    bounded by the recorded activations. -/
theorem bindSequenceBuiltinArguments_keeps : bornContract.BodyAt (fun c =>
    ∃ b metadata args ctx env, c = .bindSequenceBuiltinArguments b metadata args ctx env) := by
  apply bodyAt_of_bounds
  rintro rec hr _ c s ⟨b, metadata, args, ctx, env, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.bindSequenceBuiltinArguments b metadata args ctx env
  have mono := gmono_pre c
  change BSound (Inputs c) (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env)
    (fun x t => bnd t.lexicalActivations.size x)
  by_cases arity : (collectSequenceCallableCallItems args).length = 1 + metadata.suffixArgs.length
  · cases items : collectSequenceCallableCallItems args with
    | nil => rw [items, List.length_nil] at arity; omega
    | cons ci rest =>
      have rests : rest.length = metadata.suffixArgs.length := by
        rw [items] at arity
        simpa [Nat.add_comm] using arity
      have itemsB (t : EvalState) (h : Inputs c t) :
          bnd t.lexicalActivations.size (ci :: rest) := by
        rw [← items]
        intro item member
        obtain ⟨arg, found, rfl⟩ := List.mem_map.mp member
        exact ⟨fun _ e => by cases e; exact (h.2.1 arg found).1, (h.2.1 arg found).2, fun _ e => nomatch e⟩
      rw [HeapInsertionBinderExits.body_eq rec b metadata args ctx env ci rest items rests]
      refine bind_keep mono (probeOf_bsound hr b ci) (fun probed => ?_)
      cases probed with
      | some slice =>
        refine BSound.bind (prepareControls_bsound hr b ctx env metadata.suffixArgs rest mono
          (fun t h => ⟨fun y m => itemsB t h y (List.mem_cons_of_mem _ m), h.2.2⟩)) mono (fun suffix => ?_)
        exact BSound.pure _ (fun _ h => h.2)
      | none =>
        exact afterProbe_bsound hr b metadata ctx env ci rest mono
          (fun t h => ⟨itemsB t h ci List.mem_cons_self, fun y m => itemsB t h y (List.mem_cons_of_mem _ m), h.2.2⟩)
  · rw [HeapInsertionBinderExits.body_arity rec b metadata args ctx env arity]
    exact BSound.error _

/-- info: 'KatLang.HeapInsertionCellsBorn.bindSequenceBuiltinArguments_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bindSequenceBuiltinArguments_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.demandSequenceBuiltinCallItemValue_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms demandSequenceBuiltinCallItemValue_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.evalSuppliedAt_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evalSuppliedAt_keeps

/-! ## Zero-argument property access

`EvalBody.evalZeroArgPropertyAccessCounted` enters the publication law in the reader's context or, for an
exported binding, in the detached one, which keeps the reader's call stack and head scope. The law's
calculation is a property-style demand or a fresh zero-supply invocation. Both bind the head over the EMPTY
supply. The binder itself pushes collectors only. A repeated name also runs its two channels, which are the
bodies of the recursive VALUE demand and of the CALLABLE projection. The address facts of the law's own
writes (the activation a body entry records, the published cache entry) are E-5's, read off the same run
(`BSound.addresses`). -/

/-- E-5's address triple and the combined triple of one computation describe the same run. -/
private theorem BSound.addresses {α : Type} {P : EvalState → Prop} {A : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} {R : α → Array NeedCell → Prop} (hb : BSound P m Q) (ha : SoundI A m R)
    (mono : HMono A) : BSound (fun s => P s ∧ A s.needs) m (fun x s => Q x s ∧ R x s.needs) :=
  fun s hs ps =>
    let ⟨v, g, r⟩ := hb s hs ps.1
    ⟨v, g, fun x hx => ⟨r x hx, (ha mono s hs.inv ps.2).2.2 x hx⟩⟩

/-- The binder's VALUE channel is the body of the recursive VALUE demand. -/
private theorem valueChannel_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat) {P : EvalState → Prop} :
    BSound P (rec.bindingChannels.value a) (fun r s => CRV s.needs r) := by
  intro s hs _
  obtain ⟨reached, grows, post⟩ := demandNeedRecursive_keeps rec (rec_of_bounded hr) (.demandNeedRecursive a) s
    ⟨a, rfl⟩ ⟨hs, trivial, trivial⟩
  exact ⟨reached, grows, fun x hx => (post x hx).1⟩

/-- The binder's CALLABLE channel is the body of the CALLABLE projection. -/
private theorem callableChannel_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat) {P : EvalState → Prop} :
    BSound P (rec.bindingChannels.callable a) (fun _ _ => True) := by
  intro s hs _
  obtain ⟨reached, grows, _⟩ := projectNeedCallable_keeps rec (rec_of_bounded hr) (.projectNeedCallable a) s
    ⟨a, rfl⟩ ⟨hs, trivial, trivial⟩
  exact ⟨reached, grows, fun _ _ => trivial⟩

/-- Materialization through any VALUE channel that keeps the contract: two Ready cells and one
    application without a written source, then that application's demand. -/
private theorem materializeVia_bsound {demand : Nat → EvalM CountedResult}
    (hd : ∀ a {P : EvalState → Prop}, BSound P (demand a) (fun r s => CRV s.needs r)) (v : Result) :
    BSound (fun s => RV s.needs v) (materializeVia demand v) (fun r s => RV s.needs r) := by
  have mono : GMono (fun s => RV s.needs v) := fun _ _ g => RV.mono g.1
  unfold materializeVia
  split
  · refine BSound.bind (ready_bsound (fun _ hv => hv)) mono (fun source => ?_)
    have hs : GMono (fun s => RV s.needs v ∧ source < s.needs.size) :=
      mono.and (fun _ _ g h => Nat.lt_of_lt_of_le h g.1)
    refine BSound.bind (ready_bsound (fun _ _ => RV.list (fun _ h => nomatch h))) hs (fun path => ?_)
    have hp := hs.and (fun _ _ (g : Grows _ _) (h : path < _) => Nat.lt_of_lt_of_le h g.1)
    refine BSound.bind (allocateAs_bsound (role := .supplied) (susp := .applied (.builtin .materializedBuiltin)
      [(source, none), (path, none)] EvalCtx.empty [] "materialized value") (fun s ps => ?_)) hp (fun cell => ?_)
    · refine ⟨⟨ValidSourced.pair ps.1.2 (ValidSourced.pair ps.2 (fun _ h => nomatch h)),
        (fun _ h => nomatch h), VEV.nil⟩, trivial, ?_, ?_⟩
      · intro p h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨trivial, fun _ e => nomatch e⟩
        · cases List.mem_singleton.mp h
          exact ⟨trivial, fun _ e => nomatch e⟩
      · exact ⟨(fun _ h => nomatch h), trivial⟩
    · refine BSound.bind (hd cell) (hp.and (fun _ _ g h => Nat.lt_of_lt_of_le h g.1)) (fun pair => ?_)
      exact BSound.pure pair.1 (fun _ ps => ps.2)
  · exact BSound.pure v (fun _ h => h)

/-- The binder's whole-value read: the cell's VALUE, then its materialization through the same channel. -/
private theorem wholeChannel_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Nat) {P : EvalState → Prop}
    (mono : GMono P) : BSound P (rec.bindingChannels.capabilities.whole a) (fun _ _ => True) := by
  refine BSound.bind (valueChannel_bsound hr a) mono (fun pair => ?_)
  obtain ⟨value, count⟩ := pair
  refine BSound.bind (Q := fun _ _ => True) (((materializeVia_bsound (fun b => valueChannel_bsound hr b) value).weaken
    (fun _ h => h.2)).post (fun _ _ _ => trivial)) (mono.and (fun _ _ g h => CRV.mono g.1 h)) (fun r => ?_)
  exact BSound.pure _ (fun _ _ => trivial)

/-- NEED-04's data-anchor check demands whole values only. -/
private theorem checkAnchor_bsound {rec : EvalRec} (hr : BoundedRec rec) (name : Ident) (anchor : CountedResult)
    (family : Bool) {P : EvalState → Prop} (mono : GMono P) :
    ∀ cells : List Nat, BSound P
      (NeedBinder.checkAnchor rec.bindingChannels.capabilities name anchor family cells) (fun _ _ => True)
  | [] => by
    rw [NeedBinder.checkAnchor]
    exact BSound.pure _ (fun _ _ => trivial)
  | cell :: rest => by
    rw [NeedBinder.checkAnchor]
    refine bind_keep mono (wholeChannel_bsound hr cell mono) (fun own => ?_)
    split
    · exact checkAnchor_bsound hr name anchor family mono rest
    · split
      · exact BSound.pure _ (fun _ _ => trivial)
      · exact BSound.throw _

/-- One occurrence of a binder name, repeated or not: the binder's own state holds no scope, and its
    channels keep the contract from every address. -/
private theorem bindName_bsound {rec : EvalRec} (hr : BoundedRec rec) (name : Ident) (address : Nat)
    (repeated : List Ident) (bound : NeedBindState) (family : Bool) {P : EvalState → Prop} (mono : GMono P) :
    BSound P (NeedBinder.bindName rec.bindingChannels.capabilities name address repeated bound family)
      (fun _ _ => True) := by
  have mismatch (e : Error) : BSound P (NeedBinder.repeatedMismatch family e : EvalM (Option NeedBindState))
      (fun _ _ => True) := by
    unfold NeedBinder.repeatedMismatch
    split
    · exact BSound.pure _ (fun _ _ => trivial)
    · exact BSound.throw _
  unfold NeedBinder.bindName
  split
  · dsimp only
    refine bind_keep mono (callableChannel_bsound hr address) (fun identity? => ?_)
    cases identity? with
    | some identity =>
      dsimp only
      split
      · exact mismatch _
      · have tail (agreed : Bool) : BSound P
            (if agreed = true then pure (some (bound.withCallable name address identity))
              else (pure none : EvalM (Option NeedBindState))) (fun _ _ => True) := by
          split <;> exact BSound.pure _ (fun _ _ => trivial)
        split
        · exact bind_keep mono (checkAnchor_bsound hr name _ family mono [address]) tail
        · exact bind_keep mono (BSound.pure _ (fun _ _ => trivial)) tail
    | none =>
      dsimp only
      refine bind_keep mono (wholeChannel_bsound hr address mono) (fun own => ?_)
      split
      · split
        · exact BSound.pure _ (fun _ _ => trivial)
        · exact mismatch _
      · refine bind_keep mono (checkAnchor_bsound hr name own family mono _) (fun agreed => ?_)
        split <;> exact BSound.pure _ (fun _ _ => trivial)
  · exact BSound.pure _ (fun _ _ => trivial)

/-- A pattern that binds one name: a fixed or a collecting binding. -/
private def NameBinding : NeedPattern → Prop
  | .bind .. => True
  | _ => False

/-- A level of name bindings over valid sources: a supplied cell is transported, a collecting binding
    pushes one collector over its slice, and every name is bound through `bindName_bsound`. -/
private theorem bindSources_names {rec : EvalRec} (hr : BoundedRec rec) (repeated : List Ident) (family : Bool) :
    ∀ (patterns : List NeedPattern), (∀ p ∈ patterns, NameBinding p) →
      ∀ (sources : List (NeedSource Nat)) (current : NeedBindState),
        BSound (fun s => SourcesV s.needs sources)
          (NeedBinder.bindSources rec.bindingChannels.capabilities patterns sources repeated current family)
          (fun _ _ => True)
  | [], _, _, _ => by
    rw [NeedBinder.bindSources]
    exact BSound.pure _ (fun _ _ => trivial)
  | pattern :: rest, names, sources, current => by
    have mono : GMono (fun s : EvalState => SourcesV s.needs sources) := fun _ _ g h => SourcesV.mono g.1 h
    have source (x : NeedSource Nat) :
        BSound (fun s => HeapAddressValidity.ValidSource s.needs x) (needSourceAddress x) (fun _ _ => True) := by
      cases x with
      | missing => exact BSound.error _
      | cell a => exact BSound.pure _ (fun _ _ => trivial)
      | collector xs =>
        exact (allocateAs_bsound (role := .supplied) (susp := .collector xs)
          (fun _ h => ⟨h, trivial⟩)).post (fun _ _ _ => trivial)
    rw [NeedBinder.bindSources]
    refine bind_keep mono ((source _).weaken (fun _ h => SourcesV.headD h)) (fun address => ?_)
    cases pattern with
    | bind name collecting =>
      rw [NeedBinder.bindOne]
      refine bind_keep mono (bindName_bsound hr name address repeated current family mono) (fun next => ?_)
      cases next with
      | none => exact BSound.pure _ (fun _ _ => trivial)
      | some state =>
        exact (bindSources_names hr repeated family rest (fun p m => names p (List.mem_cons_of_mem _ m))
          sources.tail state).weaken (fun _ h => SourcesV.tail h)
    | _ => exact False.elim (names _ List.mem_cons_self)

/-- A head that accepts the empty supply consists of collecting bindings. -/
private theorem names_of_acceptsZero {patterns : List NeedPattern}
    (accepted : needAcceptsCardinality patterns 0 = true) : ∀ p ∈ patterns, NameBinding p := by
  have all : (patterns.filter NeedPattern.isCollecting).length = patterns.length := by
    have le := List.length_filter_le NeedPattern.isCollecting patterns
    have zero : needMinimumSuppliedSlots patterns = 0 := by
      simp [needAcceptsCardinality] at accepted
      exact accepted.1
    unfold needMinimumSuppliedSlots at zero
    omega
  intro p member
  have collecting := List.length_filter_eq_length_iff.mp all p member
  cases p <;> first | trivial | cases collecting

/-- **THE BINDER OVER THE EMPTY SUPPLY** (`bindNeedPatterns` at the evaluator's channels over no cell), for
    every head and every recursive answer that keeps the bounds contract. A head that requires a supplied
    cell is refused in the entry state. A head that accepts none consists of collecting bindings: the first
    pushes one empty collector and binds its name, a repeated name through the binder's channels, and a
    further binding finds no source. Every outcome leaves a reached state. -/
theorem emptySupply_bsound {rec : EvalRec} (hr : BoundedRec rec) (patterns : List NeedPattern)
    {P : EvalState → Prop} :
    BSound P (bindNeedPatterns rec.bindingChannels patterns []) (fun _ _ => True) := by
  suffices h : BSound (fun _ => True) (bindNeedPatterns rec.bindingChannels patterns []) (fun _ _ => True) from
    h.weaken (fun _ _ => trivial)
  have mono : GMono (fun _ : EvalState => True) := fun _ _ _ h => h
  unfold bindNeedPatterns NeedBinder.bindPatterns NeedBinder.bindLevel NeedBinder.cardinalityGate
  cases accepted : needAcceptsCardinality patterns 0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact BSound.throw_bind _ _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_keep mono ((bindSources_names hr _ false patterns (names_of_acceptsZero accepted) _ {}).weaken
      (fun s _ => SourcesV.level (cells := []) (fun _ m => nomatch m) patterns)) (fun state => ?_)
    exact BSound.pure _ (fun _ _ => trivial)

/-- The detached context of an exported evaluation keeps the reader's call stack and head scope. -/
private theorem detach_bnd {top : Nat} {ctx : EvalCtx} (h : BCtx top ctx) (activations : Nat)
    (owners : List Nat) : BCtx top (ctx.detach activations owners) := h

/-- A valid and bounded context with valid values and a bounded algorithm: what a zero-argument
    calculation runs in. -/
private abbrev CalcIn (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) : Prop :=
  (HeapAddressValidity.ValidCtx s.needs ctx ∧ VEV s.needs env) ∧
    BAlg s.lexicalActivations.size a ∧ BCtx s.lexicalActivations.size ctx

private theorem calcIn_mono (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) : GMono (CalcIn a ctx env) :=
  fun _ _ g h => ⟨hmono_ctx_env ctx env _ _ g.1 h.1, BAlg.mono g.2 h.2.1, BCtx.mono g.2 h.2.2⟩

/-- A property-style body entry: `enterAlgorithmBody` in the reader's context with the inherited
    binding context, which no bound reads. -/
private theorem enterOwner_bsound {a : Algorithm} {ctx : EvalCtx} {env : ValEnv} (inherited : Nat) :
    BSound (CalcIn a ctx env) (enterPropertyOwnerBody a ctx env inherited)
      (fun entered t => BCtx t.lexicalActivations.size entered) := by
  unfold enterPropertyOwnerBody
  refine BSound.bind (enter_body (ctx := { ctx with bindingContext := inherited, enteringInvocation := false })
    (fun _ h => h)) (calcIn_mono a ctx env) (fun entered => ?_)
  exact BSound.pure _ (fun _ h => h.2)

/-- The owner's body after its entry check: the inherited binding context is read from the state,
    the body is entered, and its rows are requested in the entered context. -/
private theorem ownerRows_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) (fallback : Nat) :
    BSound (CalcIn a ctx env) (do
      ActivatedBody.check a
      let inherited := (propertyOwnerBindingContext a.parent (← get)).getD fallback
      let pushed ← enterPropertyOwnerBody a ctx env inherited
      let out ← rec.evalOutputRowsPreparedCore (Algorithm.output a) pushed env
      pure out.counted) (fun _ _ => True) := by
  have mono := calcIn_mono a ctx env
  refine bind_keep mono (checkedBody a) (fun _ => ?_)
  refine BSound.get_bind (fun st hst ps => ?_)
  refine (BSound.bind (enterOwner_bsound _) mono (fun pushed => ?_)).at hst ps
  refine BSound.bind (Q := fun _ _ => True) ((call_bound hr (.evalOutputRowsPreparedCore a.output pushed env)
    (fun _ h => ⟨bExprs_mem h.1.2.1.output, h.2⟩)).post (fun _ _ _ => trivial))
    (mono.and (fun _ _ g h => BCtx.mono g.2 h)) (fun out => ?_)
  exact BSound.pure _ (fun _ _ => trivial)

/-- **THE PROPERTY-STYLE DEMAND** (`EvalBody.evalPropertyDemandCounted`): a parameterless owner is
    entered and its rows requested, a patterned owner first binds the empty supply and enters over the
    bound context, and every other callable is the ordinary zero-argument demand. -/
private theorem propertyDemand_bsound {rec : EvalRec} (hr : BoundedRec rec) (sound : RecSound rec)
    (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    BSound (CalcIn a ctx env) (EvalBody.evalPropertyDemandCounted rec a ctx env) (fun _ _ => True) := by
  have mono := calcIn_mono a ctx env
  unfold EvalBody.evalPropertyDemandCounted
  split
  · exact ownerRows_bsound hr _ ctx env ctx.bindingContext
  · rename_i parent p ps opens props output id
    let a := Algorithm.mk parent (p :: ps) opens props output id
    let patterns := (Algorithm.parameterPatterns a).map NeedPattern.ofParameter
    have bound := ((emptySupply_bsound hr patterns (P := fun _ => True)).addresses
      (bindNeedPatterns_spec (P := fun _ => True) (channelsSpec_rec sound) (cells := []) (family := false)
        (fun _ _ _ m => nomatch m)) (fun _ _ _ h => h)).weaken (P' := CalcIn a ctx env) (fun _ _ => ⟨trivial, trivial⟩)
    refine BSound.bind bound mono (fun found => ?_)
    cases found with
    | none => exact BSound.throw _
    | some bindings =>
      dsimp only
      have valid : ∀ s, CalcIn a ctx env s ∧ (True ∧ HeapAddressValidity.OptEnvValid (some bindings) s.needs) →
          HeapAddressValidity.ValidCtx s.needs ctx ∧ HeapAddressValidity.ValidNeedEnv s.needs bindings :=
        fun _ h => ⟨h.1.1.1, h.2.2 bindings rfl⟩
      have entered := ((bindingCtx_keep ctx bindings (P := CalcIn a ctx env) (fun _ h => h.2.2)).addresses
        (needBindingContext_spec (P := fun h => HeapAddressValidity.ValidCtx h ctx ∧
          HeapAddressValidity.ValidNeedEnv h bindings) (fun _ h => h))
        (fun _ _ g h => ⟨HeapAddressValidity.ValidCtx.mono g h.1, HeapAddressValidity.ValidNeedEnv.mono g h.2⟩)).weaken
          (P' := fun s => CalcIn a ctx env s ∧ (True ∧ HeapAddressValidity.OptEnvValid (some bindings) s.needs))
          (fun s h => ⟨h.1, valid s h⟩)
      refine BSound.bind entered (mono.and (fun _ _ g h =>
        ⟨trivial, AddressInvariant.OptEnvValid.mono g.1 h.2⟩)) (fun boundCtx => ?_)
      exact (ownerRows_bsound hr a boundCtx (ValEnv.shadow env (Algorithm.params a)) ctx.bindingContext).weaken
        (fun _ h => ⟨⟨h.2.2, VEV.shadow h.1.1.1.2 _⟩, h.1.1.2.1, h.2.1⟩)
  · exact (call_bound hr (.evalZeroArgumentDemandOutputCounted _ ctx env) (fun _ h => h.2)).post
      (fun _ _ _ => trivial)

/-- The equivalent user algorithm of a flat multi-binder family is wired under the family. -/
private theorem flatBinder_bnd {top : Nat} {a simple : Algorithm} (ha : BAlg top a)
    (h : flatBinderUserEquivalent? a = some simple) : BAlg top simple := by
  unfold flatBinderUserEquivalent? at h
  split at h
  · rename_i parent opens branch id
    split at h
    · cases h
      have body : BAlg top branch.body := by
        have branches := ha.branches
        obtain ⟨pattern, inner⟩ := branch
        exact branches.1
      have wired := childOf_bnd ha body
      exact ⟨wired.parent, wired.opens, wired.props, wired.output⟩
    · cases h
  · cases h

/-- The value view's cell is read from the alias records. -/
private theorem valueViewCell_bsound {P : EvalState → Prop} (a : Algorithm) (ctx : EvalCtx) :
    BSound P (valueViewCell? a ctx) (fun _ _ => True) := by
  unfold valueViewCell?
  split
  · exact BSound.get_bind (fun _ hst _ => bsoundAt_pure hst _ trivial)
  · exact BSound.pure _ (fun _ _ => trivial)

/-- **THE FRESH ZERO-SUPPLY INVOCATION** (`EvalBody.evalNeedUserSupplyOutput` over no cell): the head
    binds the empty supply, the bound context is minted, and the value view's cell is demanded while
    serving the reader, or the body is requested under the invocation mark. -/
private theorem zeroSupplyOutput_bsound {rec : EvalRec} (hr : BoundedRec rec) (a : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    BSound (CalcIn a ctx env) (EvalBody.evalNeedUserSupplyOutput rec a [] ctx env) (fun _ _ => True) := by
  have mono := calcIn_mono a ctx env
  have head (patterns : List NeedPattern) :
      BSound (CalcIn a ctx env) (EvalBody.bindUserHead rec patterns []) (fun _ _ => True) := by
    have ordinary : unpackingHead? patterns [] = none := by
      unfold unpackingHead?
      split
      · rename_i heq
        cases heq
      · rfl
    simp only [EvalBody.bindUserHead, EvalBody.unpackedHead, ordinary, EvalM.pure_bind]
    exact emptySupply_bsound hr patterns
  unfold EvalBody.evalNeedUserSupplyOutput
  refine bind_keep mono ((head _).nested mono) (fun found => ?_)
  cases found with
  | none => exact BSound.throw _
  | some bindings =>
    dsimp only
    split
    · exact BSound.throw_bind _ _
    · refine BSound.bind (bindingCtx_keep ctx bindings (fun _ h => h.2.2)) mono (fun next => ?_)
      have mn : GMono (fun s => CalcIn a ctx env s ∧ BCtx s.lexicalActivations.size next) :=
        mono.and (fun _ _ g h => BCtx.mono g.2 h)
      refine bind_keep mn (valueViewCell_bsound a ctx) (fun view => ?_)
      cases view with
      | some address =>
        dsimp only
        exact reuse_bsound address ctx mn (fun _ _ _ _ h => h)
          ((call_bound hr (.demandNeedRecursive address) (fun _ _ => trivial)).post (fun _ _ _ => trivial))
      | none =>
        exact (call_bound hr (.evalAlgOutputCountedCore a { next with enteringInvocation := true } _)
          (fun _ h => ⟨h.1.2.1, h.2⟩)).post (fun _ _ _ => trivial)

/-- **THE PROPERTY-LEVEL CALCULATION OF ONE REQUEST** (`EvalBody.zeroArgPropertyCalculation`), a read and an
    invocation alike, with E-5's validity of its counted result in the heap it returns. -/
private theorem calculation_bsound {rec : EvalRec} (hr : BoundedRec rec) (sound : RecSound rec)
    (request : ZeroArgPropertyRequest) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    BSound (CalcIn a ctx env) (EvalBody.zeroArgPropertyCalculation rec request a ctx env)
      (fun r s => CRV s.needs r) := by
  have bounds : BSound (CalcIn a ctx env) (EvalBody.zeroArgPropertyCalculation rec request a ctx env)
      (fun _ _ => True) := by
    unfold EvalBody.zeroArgPropertyCalculation
    cases request with
    | read => exact propertyDemand_bsound hr sound a ctx env
    | invoke name =>
      dsimp only
      split
      · split
        · rename_i simple flat
          exact (call_bound hr (.evalNeedUserSupply simple [] ctx env)
            (fun _ h => ⟨flatBinder_bnd h.2.1 flat, h.2.2⟩)).post (fun _ _ _ => trivial)
        · exact (call_bound hr (.evalNeedFamilySupply _ [] ctx env name) (fun _ h => h.2)).post
            (fun _ _ _ => trivial)
      · exact zeroSupplyOutput_bsound hr a ctx env
  exact ((bounds.addresses (zeroArgPropertyCalc_spec sound (P := fun h => HeapAddressValidity.ValidCtx h ctx ∧
    VEV h env) (fun _ h => h)) (hmono_ctx_env ctx env)).weaken (fun _ h => ⟨h, h.1⟩)).post (fun _ _ h => h.2)

/-- A state write that keeps the heap, the recorded activations and the alias cells, with E-5's
    invariant of the written state, keeps the state reached. -/
private theorem reached_fields {s t : EvalState} (hs : Reached s) (inv : Inv t) (needs : t.needs = s.needs)
    (activations : t.lexicalActivations = s.lexicalActivations) : Reached t :=
  ⟨inv, fun a c h => by rw [activations]; exact hs.born a c (needs ▸ h),
    fun a c h => by rw [activations]; exact hs.stored a c (needs ▸ h)⟩

private theorem grows_fields {s t : EvalState} (needs : t.needs = s.needs)
    (activations : t.lexicalActivations = s.lexicalActivations) : Grows s t :=
  ⟨by rw [needs]; exact Nat.le_refl _, by rw [activations]; exact Nat.le_refl _⟩

/-- **THE PUBLICATION LAW** (`EvalBody.zeroArgPropertyPublication`), every branch: an established entry is
    returned to a read and ignored by an invocation; a re-entrant request and an uncacheable callable run
    the calculation alone; an owning request marks its key active, runs the calculation, and releases the
    key on success and on an ordinary error. Only a success publishes, and the published counted result is
    valid in the heap the calculation returned. No write changes a cell or an activation. -/
private theorem publication_bsound {rec : EvalRec} (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest)
    {P : EvalState → Prop} (mono : GMono P)
    (calculation : BSound P (EvalBody.zeroArgPropertyCalculation rec request a ctx env)
      (fun r s => CRV s.needs r)) :
    BSound P (EvalBody.zeroArgPropertyPublication rec accessKind owner binding a ctx env request)
      (fun _ _ => True) := by
  have plain := calculation.post (Q' := fun _ _ => True) (fun _ _ _ => trivial)
  unfold EvalBody.zeroArgPropertyPublication
  split
  · intro s hs ps
    rw [HeapInsertionBinderExits.get_bind_run]
    dsimp only
    generalize zeroArgPropertyCacheKey accessKind owner binding ctx env
      (propertyOwnerBindingContext a.parent s) (propertyOwnerInvocation a.parent s) = key
    cases hl : s.zeroArgPropertyCache.lookup key with
    | some cached =>
      simp only []
      cases request with
      | read => exact ⟨hs, Grows.refl _, fun _ _ => trivial⟩
      | invoke name => exact plain s hs ps
    | none =>
      simp only []
      split
      · exact plain s hs ps
      · rw [EvalM.bind_runState, set_run']
        dsimp only
        let marked : EvalState := { s with activeZeroArgProperties := key :: s.activeZeroArgProperties }
        have hm : Reached marked := reached_fields hs (inv_of_fields hs.inv rfl rfl rfl rfl) rfl rfl
        have gm : Grows s marked := grows_fields rfl rfl
        rw [EvalM.bind_runState]
        obtain ⟨v2, g2, r2⟩ := calculation.attempt marked hm (mono _ _ gm ps)
        revert v2 g2 r2
        rcases (evalAttempt (EvalBody.zeroArgPropertyCalculation rec request a ctx env)).runState marked with ⟨o2, t2⟩
        intro v2 g2 r2
        cases o2 with
        | error e => exact ⟨v2, gm.trans g2, fun _ hx => by cases hx⟩
        | ok outcome =>
          dsimp only
          rw [HeapInsertionBinderExits.get_bind_run]
          cases outcome with
          | ok counted =>
            dsimp only
            rw [EvalM.bind_runState, set_run']
            have hc : CRV t2.needs counted := r2 _ rfl counted rfl
            exact ⟨reached_fields v2 (inv_of_fields (inv_cache_insert v2.inv key counted hc) rfl rfl rfl rfl) rfl rfl,
              gm.trans (g2.trans (grows_fields rfl rfl)), fun _ _ => trivial⟩
          | error err =>
            dsimp only
            rw [EvalM.bind_runState, set_run']
            exact ⟨reached_fields v2 (inv_of_fields v2.inv rfl rfl rfl rfl) rfl rfl,
              gm.trans (g2.trans (grows_fields rfl rfl)), fun _ hx => by cases hx⟩
  · exact plain

/-- **THE ZERO-ARGUMENT PROPERTY ACCESS KEEPS THE COMBINED CONTRACT**
    (`EvalBody.evalZeroArgPropertyAccessCounted`), for every access kind, owner, binding, resolved
    algorithm, context, value environment and request:
    * an EXPORTED binding runs the publication law in the detached context while serving the owners it
      detaches. That context keeps the reader's call stack and head scope, so it is bounded with the
      reader's, and its need tier and values are empty. The two serving writes change input records only;
    * a refused LOCAL-ONLY read stops in the entry state;
    * an admitted local-only request runs the law in the reader's own context. A read first notes its input;
    * in the law (`publication_bsound`), a cache hit returns to a read, and a miss, a re-entrant request
      and an invocation run the calculation (`calculation_bsound`): the property-style demand of a
      parameterless or patterned owner, the ordinary zero-argument demand, or a fresh zero-supply
      invocation. An owning read or invocation publishes on success and releases its key on success or
      ordinary error.
    Every answer ends in a reached state. The evaluator's fuel rule is not involved. -/
theorem evalZeroArgPropertyAccessCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ accessKind owner binding a ctx env request,
      c = .evalZeroArgPropertyAccessCounted accessKind owner binding a ctx env request) := by
  apply bodyAt_of_bounds
  rintro rec hr ha c s ⟨accessKind, owner, binding, a, ctx, env, request, rfl⟩ hp
  apply bounds_from_run (s := s) _ hp
  let c := EvalCall.evalZeroArgPropertyAccessCounted accessKind owner binding a ctx env request
  have mono := gmono_pre c
  have sound := addressContract_rec ha
  have law (ctx' : EvalCtx) (env' : ValEnv) : BSound (CalcIn a ctx' env')
      (EvalBody.zeroArgPropertyPublication rec accessKind owner binding a ctx' env' request)
      (fun _ _ => True ∧ True) :=
    (publication_bsound accessKind owner binding a ctx' env' request (calcIn_mono a ctx' env')
      (calculation_bsound hr sound request a ctx' env')).post (fun _ _ _ => ⟨trivial, trivial⟩)
  change BSound (Inputs c) (EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding a ctx env request)
    (fun _ _ => True ∧ True)
  unfold EvalBody.evalZeroArgPropertyAccessCounted
  split
  · refine BSound.get_bind (fun st hst ps => ?_)
    refine (serving_bsound _ (calcIn_mono a _ []) (fun _ _ _ _ h => h) (law _ [])).at hst ?_
    exact ⟨⟨(fun _ m => nomatch m), VEV.nil⟩, ps.2.2.2.1, detach_bnd ps.2.2.2.2 _ _⟩
  · split
    · exact BSound.throw _
    · have noted : BSound (Inputs c) (if request.isRead then noteLocalOnlyRead binding a ctx else pure ())
          (fun _ _ => True) := by
        split
        · unfold noteLocalOnlyRead
          split
          · unfold noteCellInput
            split
            · exact BSound.pure _ (fun _ _ => trivial)
            · exact cellInputsStep_bsound
          · exact BSound.pure _ (fun _ _ => trivial)
        · exact BSound.pure _ (fun _ _ => trivial)
      have hsplit : ((do
          if request.isRead then noteLocalOnlyRead binding a ctx
          EvalBody.zeroArgPropertyPublication rec accessKind owner binding a ctx env request) :
            EvalM CountedResult)
          = ((if request.isRead then noteLocalOnlyRead binding a ctx else pure ()) >>= fun _ =>
              EvalBody.zeroArgPropertyPublication rec accessKind owner binding a ctx env request) := by
        split <;> rfl
      rw [hsplit]
      exact bind_keep mono noted (fun _ => (law ctx env).weaken (fun _ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩))

/-- info: 'KatLang.HeapInsertionCellsBorn.evalZeroArgPropertyAccessCounted_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evalZeroArgPropertyAccessCounted_keeps

/-- The requests covered here, including the earlier supply, dispatch and root-body proofs. -/
def Covered (c : EvalCall) : Prop :=
  Proven c ∨ match c with
    | .evalAlgOutputPreparedCore .. | .evalOutputRowsPreparedCore .. | .resolveAlg .. |
      .resolveCalleeAlg .. | .evalCallCountedExpr .. | .lookupLexicalProperty .. |
      .lookupLexicalValueProperty .. | .resolveAliasTarget .. | .resolveAliasStructure .. |
      .resolveAliasValueTarget .. | .needPlanNormalizeCallee .. | .evalUnaryCounted .. |
      .evalBinaryCounted .. | .evalComparisonCounted .. | .evalSuppliedAt .. |
      .demandSequenceBuiltinCallItemValue .. | .demandNeedRecursive .. |
      .bindSequenceBuiltinArguments .. | .resolveAliasChase .. | .aliasStepIsRuntime .. |
      .projectNeedCallable .. | .projectNeedWrittenAt .. | .projectNeedWritten .. |
      .projectParameterCallable .. | .projectNeedStructuralMember .. |
      .evalZeroArgPropertyAccessCounted .. => True
    | .evalSuppliedCallCounted _ callee cells .. => SuppliedUser callee cells
    | .evalNeedUserSupply a .. => PlainUserHead a
    | .applyBuiltinCountedSequence b .. => b = .countBuiltin
    | .evalCounted e .. => CountedHere e
    | .evalZeroArgumentDemandOutputCounted a .. => DirectZero a
    | _ => False

theorem covered_keeps : bornContract.BodyAt Covered := by
  intro rec hr c s hc hp
  rcases hc with h | h
  · exact proven_keeps rec hr c s h hp
  · cases c <;> try exact False.elim h
    case evalAlgOutputPreparedCore => exact evalAlgOutputPreparedCore_keeps rec hr _ s ⟨_, _, _, rfl⟩ hp
    case evalOutputRowsPreparedCore => exact evalOutputRowsPreparedCore_keeps rec hr _ s ⟨_, _, _, rfl⟩ hp
    case resolveAlg => exact resolveAlg_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case resolveCalleeAlg => exact resolveCalleeAlg_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case evalCallCountedExpr => exact evalCallCountedExpr_keeps rec hr _ s ⟨_, _, _, _, rfl⟩ hp
    case lookupLexicalProperty => exact lookupLexical_keeps rec hr _ s ⟨_, _, _, .inl rfl⟩ hp
    case lookupLexicalValueProperty => exact lookupLexical_keeps rec hr _ s ⟨_, _, _, .inr rfl⟩ hp
    case resolveAliasChase => exact resolveAliasChase_keeps rec hr _ s ⟨_, _, _, _, _, _, rfl⟩ hp
    case aliasStepIsRuntime => exact aliasStepIsRuntime_keeps rec hr _ s ⟨_, _, _, _, rfl⟩ hp
    case projectNeedCallable => exact projectNeedCallable_keeps rec hr _ s ⟨_, rfl⟩ hp
    case projectNeedWrittenAt => exact projectNeedWrittenAt_keeps rec hr _ s ⟨_, _, _, rfl⟩ hp
    case projectNeedWritten => exact projectNeedWritten_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case projectParameterCallable => exact projectParameterCallable_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case projectNeedStructuralMember => exact projectNeedStructuralMember_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case evalZeroArgPropertyAccessCounted =>
      exact evalZeroArgPropertyAccessCounted_keeps rec hr _ s ⟨_, _, _, _, _, _, _, rfl⟩ hp
    case resolveAliasTarget => exact resolveAliasTarget_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case resolveAliasStructure => exact resolveAliasStructure_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case resolveAliasValueTarget => exact resolveAliasValueTarget_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case needPlanNormalizeCallee => exact needPlanNormalizeCallee_keeps rec hr _ s ⟨_, _, rfl⟩ hp
    case evalSuppliedCallCounted =>
      exact evalSuppliedCallCounted_user_keeps rec hr _ s ⟨_, _, _, _, _, _, h, rfl⟩ hp
    case evalNeedUserSupply => exact evalNeedUserSupply_plain_keeps rec hr _ s ⟨_, _, _, _, h, rfl⟩ hp
    case evalUnaryCounted => exact evalUnaryCounted_keeps rec hr _ s ⟨_, _, _, _, rfl⟩ hp
    case evalBinaryCounted => exact evalBinaryCounted_keeps rec hr _ s ⟨_, _, _, _, _, rfl⟩ hp
    case evalComparisonCounted => exact evalComparisonCounted_keeps rec hr _ s ⟨_, _, _, _, rfl⟩ hp
    case evalSuppliedAt => exact evalSuppliedAt_keeps rec hr _ s ⟨_, _, _, _, rfl⟩ hp
    case demandSequenceBuiltinCallItemValue =>
      exact demandSequenceBuiltinCallItemValue_keeps rec hr _ s ⟨_, _, _, rfl⟩ hp
    case demandNeedRecursive => exact demandNeedRecursive_keeps rec hr _ s ⟨_, rfl⟩ hp
    case bindSequenceBuiltinArguments =>
      exact bindSequenceBuiltinArguments_keeps rec hr _ s ⟨_, _, _, _, _, rfl⟩ hp
    case applyBuiltinCountedSequence b md args ctx env =>
      change b = .countBuiltin at h
      subst b
      exact count_consumer_keeps rec hr _ s ⟨md, args, ctx, env, rfl⟩ hp
    case evalCounted => exact evalCounted_keeps rec hr _ s ⟨_, _, _, h, rfl⟩ hp
    case evalZeroArgumentDemandOutputCounted => exact evalZeroArgument_direct_keeps rec hr _ s ⟨_, _, _, h, rfl⟩ hp

/-- Only the bounds and birth obligations on bodies outside `Covered` remain. -/
theorem body_of_remaining_bounds
    (rest : ∀ rec, BoundedRec rec → addressContract.Rec rec → ∀ c s, ¬ Covered c →
      bornContract.Pre c s → BoundsPost c s ((evalStep rec c).runState s)) : bornContract.Body := by
  intro rec hr c s _ hp
  by_cases h : Covered c
  · exact covered_keeps rec hr c s h hp
  · exact bodyAt_of_bounds rest rec hr c s h hp

end KatLang.HeapInsertionCellsBorn
