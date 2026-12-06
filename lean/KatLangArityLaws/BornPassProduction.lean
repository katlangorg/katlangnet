import KatLangArityLaws.BornPassBodies

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue

/-!
# The retained-collector probe is fuel-stable at every reached binder of every public run (ledger E-18.11)

`HeapInsertionCellsBorn.public_binders_probeFuel` gives this result from the per-body obligation of the combined
contract, `bornContract.Body`. `HeapInsertionCellsBornBodies.lean` proves that obligation for the bodies of
`Covered`. `BornPassBodies.lean` proves the combined triple of every other body, and of the six partly covered
ones for every argument. This module puts the two together:

* `remaining_bounds`: the obligation `body_of_remaining_bounds` leaves, on every request outside `Covered`.
* `bornContract_body`: `bornContract.Body`, with no premise.
* `public_entries_reached`: every request of every public run, at every evaluator fuel, is entered in a reached
  state — E-5's address invariant, every cell born, every stored cell bounded — with arguments valid in its heap
  and bounded by its recorded activations.
* `public_probe_fuelStable`: at every reached collection binder that probes an addressed item, the probed
  address is live, production's walk settles within the entry heap's size, and it answers the same result and
  the same full exit state at every larger fuel. `public_probe_fuelStable_iterates` states the same of every
  fuel iterate of the evaluator.

The evaluator and its heap-size fuel rule are unchanged: nothing here edits `lean/KatLang.lean`.
-/

namespace KatLang.BornPass

open KatLang.HeapInsertionCellsBorn
open KatLang.HeapInsertionCellsBorn.AddressLayer (BoundedRec BoundsPost bodyAt_of_bounds)
open KatLang.HeapInsertionProbeSettles (CellsBorn recStatic_evalUnbounded recKeeps_evalUnbounded
  recStatic_evalFuel recKeeps_evalFuel settles_of_born_live fuelStable_of_born)
open KatLang.HeapInsertionBinderExits (FuelStable Settles)

/-- A body's combined triple gives the postcondition `bodyAt_of_bounds` asks: born cells, bounded stored data,
    activation growth and a bounded result. -/
theorem boundsPost_of_csound {rec : EvalRec} {c : EvalCall}
    (h : CSound (CallPre c) (evalStep rec c) (CallPost c)) {s : EvalState} (hp : bornContract.Pre c s) :
    BoundsPost c s ((evalStep rec c).runState s) := by
  obtain ⟨ht, hg, hx⟩ := h (callPre_gmono c) s hp.1 ⟨hp.2.1, hp.2.2⟩
  exact ⟨ht.born, ht.stored, hg.2, fun x e => (hx x e).2⟩

/-- **THE REMAINING PER-BODY OBLIGATION**: every body outside `Covered` keeps the bounds and the birth of cells,
    from the two contracts `bodyAt_of_bounds` supplies. -/
theorem remaining_bounds (rec : EvalRec) (hr : BoundedRec rec) (ha : addressContract.Rec rec) (c : EvalCall)
    (s : EvalState) (hn : ¬ Covered c) (hp : bornContract.Pre c s) :
    BoundsPost c s ((evalStep rec c).runState s) := by
  cases c with
  | whileLoop step ctx env stepName cells =>
    exact boundsPost_of_csound (EvalBody.whileLoop_sound rec (rec_of_bounded hr) step ctx env stepName cells) hp
  | aliasStepIsRuntime step target ctx visited => exact absurd (Or.inr trivial) hn
  | aliasValue wired ctx env =>
    exact boundsPost_of_csound (EvalBody.aliasValue_sound rec (rec_of_bounded hr) wired ctx env) hp
  | resolveAliasChase followCarriers projectRuntime a ctx visited last => exact absurd (Or.inr trivial) hn
  | resolveAliasStructure a ctx => exact absurd (Or.inr trivial) hn
  | aliasOriginBinding? a ctx =>
    exact boundsPost_of_csound (EvalBody.aliasOriginBinding?_sound rec (rec_of_bounded hr) a ctx) hp
  | resolveAliasTarget a ctx => exact absurd (Or.inr trivial) hn
  | resolveAliasValueTarget a ctx => exact absurd (Or.inr trivial) hn
  | lookupLexicalProperty a name ctx => exact absurd (Or.inr trivial) hn
  | lookupLexicalValueProperty a name ctx => exact absurd (Or.inr trivial) hn
  | needPlanNormalizeCallee callee ctx => exact absurd (Or.inr trivial) hn
  | resolveAlg e ctx => exact absurd (Or.inr trivial) hn
  | projectNeedCallable address => exact absurd (Or.inr trivial) hn
  | projectNeedWrittenAt address source caller => exact absurd (Or.inr trivial) hn
  | linkCallable address =>
    exact boundsPost_of_csound (EvalBody.linkCallable_sound rec (rec_of_bounded hr) address) hp
  | projectParameterCallable x ctx => exact absurd (Or.inr trivial) hn
  | projectNeedWritten source caller => exact absurd (Or.inr trivial) hn
  | projectNeedStructuralMember source ctx => exact absurd (Or.inr trivial) hn
  | resolveCalleeAlg f ctx => exact absurd (Or.inr trivial) hn
  | expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index =>
    exact boundsPost_of_csound (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg_sound rec (rec_of_bounded hr) b descriptors args index) hp
  | resolveDotReceiver? e ctx =>
    exact boundsPost_of_csound (EvalBody.resolveDotReceiver?_sound rec (rec_of_bounded hr) e ctx) hp
  | resolveDotReceiver e ctx =>
    exact boundsPost_of_csound (EvalBody.resolveDotReceiver_sound rec (rec_of_bounded hr) e ctx) hp
  | algorithmIntrinsicRoute receiver ctx =>
    exact boundsPost_of_csound (EvalBody.algorithmIntrinsicRoute_sound rec (rec_of_bounded hr) receiver ctx) hp
  | demandNeedRecursive address => exact absurd (Or.inr trivial) hn
  | evalSuppliedAt address e ctx env => exact absurd (Or.inr trivial) hn
  | linkValue address =>
    exact boundsPost_of_csound (EvalBody.linkValue_sound rec (rec_of_bounded hr) address) hp
  | algorithmOfValue val argsOpt ctx env =>
    exact boundsPost_of_csound (EvalBody.algorithmOfValue_sound rec (rec_of_bounded hr) val argsOpt ctx env) hp
  | capturedCallee callee =>
    exact boundsPost_of_csound (EvalBody.capturedCallee_sound rec (rec_of_bounded hr) callee) hp
  | referenceReceiverValue target targetAlg ctx env =>
    exact boundsPost_of_csound (EvalBody.referenceReceiverValue_sound rec (rec_of_bounded hr) target targetAlg ctx env) hp
  | algorithmCalleeOf receiver ctx env =>
    exact boundsPost_of_csound (EvalBody.algorithmCalleeOf_sound rec (rec_of_bounded hr) receiver ctx env) hp
  | evalSuppliedCallCounted origin callee cells ctx env calleeName =>
    exact boundsPost_of_csound (EvalBody.evalSuppliedCallCounted_sound rec (rec_of_bounded hr) origin callee cells ctx env calleeName) hp
  | evalNeedUserSupply callee cells ctx env =>
    exact boundsPost_of_csound (EvalBody.evalNeedUserSupply_sound rec (rec_of_bounded hr) callee cells ctx env) hp
  | evalNeedFamilySupply callee cells ctx env calleeName =>
    exact boundsPost_of_csound (EvalBody.evalNeedFamilySupply_sound rec (rec_of_bounded hr) callee cells ctx env calleeName) hp
  | invokeNeed arg =>
    exact boundsPost_of_csound (EvalBody.invokeNeed_sound rec (rec_of_bounded hr) arg) hp
  | argumentNeed arg ctx env =>
    exact boundsPost_of_csound (EvalBody.argumentNeed_sound rec (rec_of_bounded hr) arg ctx env) hp
  | runNeedStepSlots step ctx env cells stepName =>
    exact boundsPost_of_csound (EvalBody.runNeedStepSlots_sound rec (rec_of_bounded hr) step ctx env cells stepName) hp
  | runNeedWhileRound step ctx env cells stepName =>
    exact boundsPost_of_csound (EvalBody.runNeedWhileRound_sound rec (rec_of_bounded hr) step ctx env cells stepName) hp
  | evalAlgOutputSlots a ctx env =>
    exact boundsPost_of_csound (EvalBody.evalAlgOutputSlots_sound rec (rec_of_bounded hr) a ctx env) hp
  | formOutputRow ctx env e =>
    exact boundsPost_of_csound (EvalBody.formOutputRow_sound rec (rec_of_bounded hr) ctx env e) hp
  | whileVerdictSlots a ctx env =>
    exact boundsPost_of_csound (EvalBody.whileVerdictSlots_sound rec (rec_of_bounded hr) a ctx env) hp
  | evalAlgOutputPreparedCore a ctx env => exact absurd (Or.inr trivial) hn
  | evalOutputRowsPreparedCore rows rowCtx env => exact absurd (Or.inr trivial) hn
  | evalAlgOutputCountedCore a ctx env => exact absurd (Or.inl (by simp [Proven])) hn
  | evalZeroArgumentDemandOutputCounted a ctx env =>
    exact boundsPost_of_csound (EvalBody.evalZeroArgumentDemandOutputCounted_sound rec (rec_of_bounded hr) a ctx env) hp
  | evalArgumentValueCounted arg ctx env =>
    exact boundsPost_of_csound (EvalBody.evalArgumentValueCounted_sound rec (rec_of_bounded hr) arg ctx env) hp
  | evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request => exact absurd (Or.inr trivial) hn
  | evalConditionalCallbackCallCounted callee args ctx env calleeName =>
    exact boundsPost_of_csound (EvalBody.evalConditionalCallbackCallCounted_sound rec (rec_of_bounded hr) callee args ctx env calleeName) hp
  | evalUserCallbackCallCounted callee args ctx env =>
    exact boundsPost_of_csound (EvalBody.evalUserCallbackCallCounted_sound rec (rec_of_bounded hr) callee args ctx env) hp
  | evalResolvedCallbackCallCounted callee args ctx env calleeName =>
    exact boundsPost_of_csound (EvalBody.evalResolvedCallbackCallCounted_sound rec (rec_of_bounded hr) callee args ctx env calleeName) hp
  | demandSequenceBuiltinCallItemValue item ctx env => exact absurd (Or.inr trivial) hn
  | bindSequenceBuiltinArguments b metadata args ctx env => exact absurd (Or.inr trivial) hn
  | evalReduceCounted collection stepAlg start ctx env =>
    exact boundsPost_of_csound (EvalBody.evalReduceCounted_sound rec (rec_of_bounded hr) collection stepAlg start ctx env) hp
  | evalFilterCounted start items predicateAlg ctx env =>
    exact boundsPost_of_csound (EvalBody.evalFilterCounted_sound rec (rec_of_bounded hr) start items predicateAlg ctx env) hp
  | evalMapCounted collection transformAlg ctx env =>
    exact boundsPost_of_csound (EvalBody.evalMapCounted_sound rec (rec_of_bounded hr) collection transformAlg ctx env) hp
  | applyBuiltinCountedSequence b metadata args ctx env =>
    exact boundsPost_of_csound (EvalBody.applyBuiltinCountedSequence_sound rec (rec_of_bounded hr) b metadata args ctx env) hp
  | applyBuiltinCounted b args ctx env =>
    exact boundsPost_of_csound (EvalBody.applyBuiltinCounted_sound rec (rec_of_bounded hr) b args ctx env) hp
  | evalExplicitSequenceValueItems a ctx env =>
    exact boundsPost_of_csound (EvalBody.evalExplicitSequenceValueItems_sound rec (rec_of_bounded hr) a ctx env) hp
  | evalExplicitSequenceValueRowSlots rows rowCtx env =>
    exact boundsPost_of_csound (EvalBody.evalExplicitSequenceValueRowSlots_sound rec (rec_of_bounded hr) rows rowCtx env) hp
  | evalExplicitSequenceValueExprSlots expr ctx env =>
    exact boundsPost_of_csound (EvalBody.evalExplicitSequenceValueExprSlots_sound rec (rec_of_bounded hr) expr ctx env) hp
  | evalUserCallCounted callee args ctx env => exact absurd (Or.inl (by simp [Proven])) hn
  | evalConditionalCallCounted callee args ctx env calleeName => exact absurd (Or.inl (by simp [Proven])) hn
  | evalResolvedCallCounted callee args ctx env calleeName origin => exact absurd (Or.inl (by simp [Proven])) hn
  | evalCallCountedExpr f args ctx env => exact absurd (Or.inr trivial) hn
  | callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env =>
    exact boundsPost_of_csound (EvalBody.callLexicalWithReceiverCounted_sound rec (rec_of_bounded hr) name receiver fallback extraArgs ctx env) hp
  | rejectDotStringIntrinsicArguments argsOpt ctx env =>
    exact boundsPost_of_csound (EvalBody.rejectDotStringIntrinsicArguments_sound rec (rec_of_bounded hr) argsOpt ctx env) hp
  | evalDotStringReceiverValue target targetAlg ctx env =>
    exact boundsPost_of_csound (EvalBody.evalDotStringReceiverValue_sound rec (rec_of_bounded hr) target targetAlg ctx env) hp
  | evalDotCallCounted target name fallback argsOpt ctx env =>
    exact boundsPost_of_csound (EvalBody.evalDotCallCounted_sound rec (rec_of_bounded hr) target name fallback argsOpt ctx env) hp
  | rejectInvokeIntrinsicArguments argsOpt ctx env =>
    exact boundsPost_of_csound (EvalBody.rejectInvokeIntrinsicArguments_sound rec (rec_of_bounded hr) argsOpt ctx env) hp
  | invokeCallReferenceValue val =>
    exact boundsPost_of_csound (EvalBody.invokeCallReferenceValue_sound rec (rec_of_bounded hr) val) hp
  | argumentViewCells a =>
    exact boundsPost_of_csound (EvalBody.argumentViewCells_sound rec (rec_of_bounded hr) a) hp
  | evalArgumentViewBuiltin b a =>
    exact boundsPost_of_csound (EvalBody.evalArgumentViewBuiltin_sound rec (rec_of_bounded hr) b a) hp
  | evalSequenceSpreadOperandValue e ctx env =>
    exact boundsPost_of_csound (EvalBody.evalSequenceSpreadOperandValue_sound rec (rec_of_bounded hr) e ctx env) hp
  | evalRunValue e ctx env => exact absurd (Or.inl (by simp [Proven])) hn
  | evalSequenceSpreadCounted e ctx env =>
    exact boundsPost_of_csound (EvalBody.evalSequenceSpreadCounted_sound rec (rec_of_bounded hr) e ctx env) hp
  | evalSupplySpread e ctx env =>
    exact boundsPost_of_csound (EvalBody.evalSupplySpread_sound rec hr ha e ctx env) hp
  | evalListLiteralCounted elements ctx env => exact absurd (Or.inl (by simp [Proven])) hn
  | evalSequenceConstructCounted e ctx env =>
    exact boundsPost_of_csound (EvalBody.evalSequenceConstructCounted_sound rec (rec_of_bounded hr) e ctx env) hp
  | evalUnaryCounted op operand ctx env => exact absurd (Or.inr trivial) hn
  | evalBinaryCounted op a b ctx env => exact absurd (Or.inr trivial) hn
  | evalComparisonCounted first links ctx env => exact absurd (Or.inr trivial) hn
  | evalComparisonLinksCounted previousExpr previous holds links ctx env =>
    exact boundsPost_of_csound (EvalBody.evalComparisonLinksCounted_sound rec (rec_of_bounded hr) previousExpr previous holds links ctx env) hp
  | evalCounted e ctx env =>
    exact boundsPost_of_csound (EvalBody.evalCounted_sound rec hr ha e ctx env) hp

/-- **THE PER-BODY OBLIGATION OF THE COMBINED CONTRACT, ON EVERY CALL.** Every evaluator body keeps
    `bornContract` whenever its recursive answer does. -/
theorem bornContract_body : bornContract.Body := body_of_remaining_bounds remaining_bounds

/-- info: 'KatLang.BornPass.bornContract_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bornContract_body

/-- **EVERY REQUEST OF EVERY PUBLIC RUN IS ENTERED INSIDE THE COMBINED CONTRACT.** Every public program, with its
    actual root-row input facts, from the empty state: the wrapper refuses before its first request, or every
    request the run makes, at every evaluator fuel, is entered in a reached state with arguments valid in its heap
    and bounded by its recorded activations. No premise remains. -/
theorem public_entries_reached (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        bornContract.Pre e.call e.state := by
  rcases public_entry program rows with ⟨err, he⟩ | ⟨root, k, ⟨hpre, hbnd⟩, _, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  · exact .inr ⟨root, k, fun rec => he rec _, fun n e hm =>
      history_reached bornContract_body n root EvalState.empty ⟨reached_empty, hpre _, hbnd _⟩ e hm⟩

/-- The address a collection binder probes is a cell of its entry heap: the binder's arguments are valid there
    (E-5's `CallPre`). -/
theorem probed_address_live {b : Builtin} {metadata : SequenceBuiltinMetadata}
    {args : List ResolvedArgumentAlgorithm} {ctx : EvalCtx} {env : ValEnv} {s : EvalState}
    (hpre : bornContract.Pre (.bindSequenceBuiltinArguments b metadata args ctx env) s)
    {ci : CallableCallItem} {rest : List CallableCallItem} {a : Nat}
    (hitems : collectSequenceCallableCallItems args = ci :: rest) (hneed : ci.need? = some a) :
    a < s.needs.size :=
  ((AddressInvariant.collectItems_valid hpre.2.1.1) ci (by rw [hitems]; exact List.mem_cons_self)).1 a hneed

/-- **THE RETAINED-COLLECTOR PROBE IS FUEL-STABLE AT EVERY REACHED BINDER OF EVERY PUBLIC RUN.** Every public
    program, with its actual root-row input facts, from the empty state: the wrapper refuses before its first
    request, or at every collection binder the run reaches, at every evaluator fuel, for a builtin that reads a
    retained collector and a collection item supplied as a cell `a`:

    * `a` is a cell of the entry heap;
    * production's walk from `a` settles within the entry heap's size `N` (`Settles`: it ends by itself, on a
      hit, a terminal miss or an error, in at most `N` inspections);
    * for every `k`, production's probe fuelled by `N + k` returns the same answer and the same full exit state
      as the probe fuelled by `N` (`FuelStable`).

    No premise remains: not `bornContract.Body`, not `CellsBorn` at the binder, not a completed replay, not
    membership in `Covered`. -/
theorem public_probe_fuelStable (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        ∀ b metadata args ctx env, e.call = .bindSequenceBuiltinArguments b metadata args ctx env →
          ∀ ci rest a, collectSequenceCallableCallItems args = ci :: rest → b.readsRetainedCollector = true →
            ci.need? = some a →
              a < e.state.needs.size ∧
              (∃ m, m ≤ e.state.needs.size ∧ Settles evalUnbounded m a e.state) ∧
              ∀ k, FuelStable evalUnbounded k a e.state := by
  rcases public_entries_reached program rows with h | ⟨root, k, hrun, hentries⟩
  · exact .inl h
  · refine .inr ⟨root, k, hrun, fun n e hm b metadata args ctx env hcall ci rest a hitems _ hneed => ?_⟩
    have hpre := hentries n e hm
    rw [hcall] at hpre
    have hlive := probed_address_live hpre hitems hneed
    exact ⟨hlive, settles_of_born_live recStatic_evalUnbounded recKeeps_evalUnbounded hpre.1.born hlive,
      fun k => fuelStable_of_born recStatic_evalUnbounded recKeeps_evalUnbounded hpre.1.born k a⟩

/-- info: 'KatLang.BornPass.public_probe_fuelStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_probe_fuelStable

/-- The same of every fuel iterate of the evaluator as the probe's recursive answer. -/
theorem public_probe_fuelStable_iterates (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        ∀ b metadata args ctx env, e.call = .bindSequenceBuiltinArguments b metadata args ctx env →
          ∀ ci rest a, collectSequenceCallableCallItems args = ci :: rest → b.readsRetainedCollector = true →
            ci.need? = some a →
              ∀ d, (∃ m, m ≤ e.state.needs.size ∧ Settles (evalFuel d) m a e.state) ∧
                ∀ k, FuelStable (evalFuel d) k a e.state := by
  rcases public_entries_reached program rows with h | ⟨root, k, hrun, hentries⟩
  · exact .inl h
  · refine .inr ⟨root, k, hrun, fun n e hm b metadata args ctx env hcall ci rest a hitems _ hneed d => ?_⟩
    have hpre := hentries n e hm
    rw [hcall] at hpre
    have hlive := probed_address_live hpre hitems hneed
    exact ⟨settles_of_born_live (recStatic_evalFuel d) (recKeeps_evalFuel d) hpre.1.born hlive,
      fun k => fuelStable_of_born (recStatic_evalFuel d) (recKeeps_evalFuel d) hpre.1.born k a⟩

end KatLang.BornPass
