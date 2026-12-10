import KatLangArityLaws.HeapInsertionPrefixReplay
import CoreTests.Common

/-!
# Reached public collection binders (ledger E-18.11)

The public root calls `count` by name. Its callee lookup completes before the argument is supplied.
`public_count_written` locates the push and binder in the ordinary history, before the argument runs.
`public_count_forwarded` locates the inner supply and binder of `G(*xs) = count(xs)` called with `G()`.
Both theorems use the public root-row inputs and prove fuel stability for every insertion length.
`public_count_pair` covers the entire history of two consecutive count calls, including a failed
second demand. Its all-fuel proof uses `entrySettles_allFuel`.
`public_count_pair_born` uses tagged runs to locate both binders. The preservation proofs carry the
combined contract from the empty state through the first binder's execution to the second binder.
`written_prefix` locates the very same binder within the certified public prefix.
`public_consumer_binder` locates the binder of every collection consumer in that prefix in the ordinary history.
`public_count_after_property` orders three entries of `X = { 5 }`, `count(X)`, `count(1)` at fuel 48: the
first count binder, the property read its argument's demand makes, and the second count binder. The second
binder is entered with born cells, so its probe is fuel-stable for every insertion length.
-/

namespace KatLang.HeapInsertionPublicCount

open EvaluatorCore EvaluatorDialogue HeapInsertionCellsBorn HeapInsertionProbeSettles

/-- If the designated child's history contains an entry, walking the parent either visits that
    entry or is unaffected by changing the answer at that child. -/
private theorem mem_or_unchanged (stop : Stop) (n : Nat) (child : EvalCall) (t bad : EvalState) (e : Entry)
    (he : e ∈ (history stop n child t).entries) {α : Type} (d : Dialogue α) :
    e ∈ (d.walk (history stop n)).entries ∨
      d.run (override (BreakpointReplay.openBreakAt stop n) child t bad) = d.run (BreakpointReplay.openBreakAt stop n) := by
  induction d with
  | done r => exact .inr rfl
  | ask c s k ih =>
    by_cases same : c = child ∧ s = t
    · obtain ⟨rfl, rfl⟩ := same
      left
      simp only [Dialogue.walk, History.continueWith]
      split
      · exact he
      · exact List.mem_append_left _ he
    · have off := override_off (BreakpointReplay.openBreakAt stop n) child t bad c s same
      simp only [Dialogue.run, off, Dialogue.walk, History.continueWith,
        BreakpointReplay.history_answer]
      split
      · exact .inr rfl
      · rcases ih ((BreakpointReplay.openBreakAt stop n c).runState s) with hm | eq
        · exact .inl (List.mem_append_right _ hm)
        · exact .inr eq

/-- If the breakpoint lets the parent proceed and an incomplete reply from the child propagates in
    its full state, the child's history is part of the parent's, even when the child exhausts fuel. -/
private theorem child_entries (stop : Stop) (n : Nat) (parent child : EvalCall) (s t : EvalState) (proceed : stop parent s = false)
    (h : ∀ bad, (evalStep (override (BreakpointReplay.openBreakAt stop n) child t bad) parent).runState s =
      (.error .fuelExhausted, bad)) :
    (history stop n child t).entries ⊆
      (history stop (n + 1) parent s).entries := by
  intro e he
  let actual := (evalStep (BreakpointReplay.openBreakAt stop n) parent).runState s
  let bad := { actual.2 with tickCounter := actual.2.tickCounter + 1 }
  rcases mem_or_unchanged stop n child t bad e he (body parent s) with hm | eq
  · simp only [history, proceed, Bool.false_eq_true, ↓reduceIte, History.enter]
    exact List.mem_cons_of_mem _ hm
  · rw [body_run, body_run, h] at eq
    have impossible := congrArg (fun r => r.2.tickCounter) eq
    exact absurd impossible (Nat.succ_ne_self actual.2.tickCounter)

abbrev caller : EvalCtx := { callStack := [preludeAlg] }
private abbrev callee : Expr := .resolve "count"
abbrev program (arg : Expr) := Expr.call callee [arg]
abbrev root (arg : Expr) := EvalCall.evalRunValue (program arg) caller []
private abbrev origin := CalleeOrigin.written callee caller
private abbrev resolved (arg : Expr) :=
  EvalCall.evalResolvedCallCounted (.builtin .countBuiltin) [arg] caller [] "count" origin

abbrev writtenState (arg : Expr) : EvalState :=
  { EvalState.empty with needs := #[{ suspension := .expression arg caller [] }] }
private abbrev cells (arg : Expr) : List NeedSupply.Sourced := [(0, some arg)]
abbrev binderArgs (arg : Expr) := suppliedArguments (cells arg)
abbrev binder (arg : Expr) := EvalCall.bindSequenceBuiltinArguments .countBuiltin {} (binderArgs arg) caller []

/-- The arity-checked count binder lies in the certified public prefix, and its own body is covered
    (`bindSequenceBuiltinArguments_keeps`). How far the prefix extends into its execution depends on
    which requests its probe and item demand make. -/
theorem written_prefix (arg : Expr) (n : Nat) (hn : ∀ name, arg ≠ .param name)
    (hs : ∀ operand, arg ≠ .sequenceSpread operand) :
    (⟨n + 8, binder arg, writtenState arg⟩ : Entry) ∈
      (history firstUncovered (n + 15) (root arg) EvalState.empty).entries ∧
      firstUncovered (binder arg) (writtenState arg) = false := by
  refine ⟨?_, rfl⟩
  let counted := EvalCall.evalCounted (program arg) caller []
  let call := EvalCall.evalCallCountedExpr callee [arg] caller []
  let dispatch := EvalCall.evalSuppliedCallCounted origin (.builtin .countBuiltin) (cells arg) caller [] "count"
  let applyCall := EvalCall.applyBuiltinCounted .countBuiltin (binderArgs arg) caller []
  let sequenceCall := EvalCall.applyBuiltinCountedSequence .countBuiltin {} (binderArgs arg) caller []
  apply child_entries firstUncovered (n + 14) (root arg) counted EvalState.empty EvalState.empty rfl
  · intro bad
    change ((_ >>= _) : EvalM Result).runState _ = _
    simp only [EvalM.bind_runState, EvalRec.eval, EvalRec.evalCounted, counted, override_at]
  apply child_entries firstUncovered (n + 13) counted call _ EvalState.empty rfl
  · exact fun bad => override_at _ call _ bad
  apply child_entries firstUncovered (n + 12) call (resolved arg) _ EvalState.empty rfl
  · intro bad
    let answer := override (BreakpointReplay.openBreakAt firstUncovered (n + 12)) (resolved arg) EvalState.empty bad
    have lookup : (answer (.resolveCalleeAlg callee caller)).runState EvalState.empty =
        (.ok (.builtin .countBuiltin), EvalState.empty) := by
      rw [override_off _ _ _ _ _ _ (by rintro ⟨eq, _⟩; cases eq)]
      rfl
    change ((withCtx _ (answer (.resolveCalleeAlg callee caller)) >>= _) : EvalM CountedResult).runState _ = _
    rw [EvalM.bind_runState, CallPlan.withCtx_run, lookup]
    simp only [show openExprName callee = "count" by simp [callee, openExprName]]
    change (withCtx (CtxMsg.call callee) (answer (resolved arg))).runState EvalState.empty = _
    rw [CallPlan.withCtx_run, override_at]
    rfl
  apply child_entries firstUncovered (n + 11) (resolved arg) dispatch _ (writtenState arg) rfl
  · intro bad
    let answer := override (BreakpointReplay.openBreakAt firstUncovered (n + 11)) dispatch (writtenState arg) bad
    change ((NeedSupply.form answer.evalSupplySpread caller [] [arg] >>= _) : EvalM CountedResult).runState _ = _
    simp only [NeedSupply.form, slot_ordinary _ _ _ _ hs, EvalM.bind_runState,
      NeedControl.Allocation.supply_nonparameter _ _ _ _ hn]
    exact override_at _ dispatch _ bad
  apply child_entries firstUncovered (n + 10) dispatch applyCall _ (writtenState arg) rfl
  · exact fun bad => override_at _ applyCall _ bad
  apply child_entries firstUncovered (n + 9) applyCall sequenceCall _ (writtenState arg) rfl
  · intro bad
    rw [applyBuiltinCounted_sequence _ _ {} rfl, withNestedMissingOutput,
      EvalM.bind_runState, HeapInsertionBinderExits.evalAttempt_run, override_at]
    rfl
  apply child_entries firstUncovered (n + 8) sequenceCall (binder arg) _ (writtenState arg) rfl
  · intro bad
    obtain ⟨k, hk⟩ := applyBuiltinCountedSequence_binder
      (override (BreakpointReplay.openBreakAt firstUncovered (n + 8)) (binder arg) (writtenState arg) bad)
      .countBuiltin {} (binderArgs arg) caller []
    rw [hk, EvalM.bind_runState, override_at]
  exact List.mem_cons_self

private theorem firstStop_subset (stop : Stop) : ∀ {xs pre : List Entry}, firstStop stop xs = some pre → pre ⊆ xs := by
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons e es ih =>
    intro pre eq x hx
    unfold firstStop at eq
    split at eq
    · cases eq; exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hx))
    · cases h : firstStop stop es with
      | none => simp [h] at eq
      | some tail =>
        simp only [h, Option.map_some, Option.some.injEq] at eq
        subst pre
        rcases List.mem_cons.mp hx with same | later
        · exact List.mem_cons.mpr (.inl same)
        · exact List.mem_cons_of_mem _ (ih h later)

private def ContainsSubtrees (es : List Entry) : Prop :=
  ∀ e ∈ es, (history (fun _ _ => false) e.fuel e.call e.state).entries ⊆ es

private theorem walk_subtrees (n : Nat) (child : ∀ c s, ContainsSubtrees (history (fun _ _ => false) n c s).entries)
    {α : Type} (d : Dialogue α) : ContainsSubtrees (d.walk (history (fun _ _ => false) n)).entries := by
  induction d with
  | done r => intro e he; cases he
  | ask c s k ih =>
    simp only [Dialogue.walk, History.continueWith]
    split
    · exact child c s
    · intro e he x hx
      rcases List.mem_append.mp he with left | right
      · exact List.mem_append_left _ (child c s e left hx)
      · exact List.mem_append_right _ (ih _ e right hx)

private theorem history_subtrees : ∀ n c s, ContainsSubtrees (history (fun _ _ => false) n c s).entries := by
  intro n
  induction n with
  | zero => intro c s e he; cases he
  | succ n ih =>
    intro c s e he
    change e ∈ _ :: _ at he
    rcases List.mem_cons.mp he with rfl | child
    · exact fun _ h => h
    · exact fun _ hx => List.mem_cons_of_mem _ (walk_subtrees n ih (body c s) _ child hx)

/-- Every collection consumer in the certified prefix with fuel for its first child enters
    its binder in the ordinary history of the same public run. Supply formation has already
    completed at this entry, including any spreads. The consumer can itself be the first
    uncovered request. Its continuation and the result of the probe are unrestricted. -/
theorem public_consumer_binder (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ ((history (fun _ _ => false) n root EvalState.empty).truncate firstUncovered).entries,
        ∀ fuel b md args ctx env, e.fuel = fuel + 2 → e.call = .applyBuiltinCountedSequence b md args ctx env →
          (⟨fuel + 1, .bindSequenceBuiltinArguments b md args ctx env, e.state⟩ : Entry) ∈
            (history (fun _ _ => false) n root EvalState.empty).entries ∧
          CellsBorn e.state ∧ ∀ extra, HeapInsertionBinderExits.ProbeFuel evalUnbounded b args extra e.state := by
  rcases public_prefix_probeFuel program rows with early | ⟨root, k, run, entries⟩
  · exact .inl early
  refine .inr ⟨root, k, run, ?_⟩
  intro n e he fuel b md args ctx env remaining consumer
  have born := (entries n e he).1.1.born
  refine ⟨?_, born, probeFuel_evalUnbounded born b args⟩
  have ordinary : e ∈ (history (fun _ _ => false) n root EvalState.empty).entries := by
    unfold History.truncate at he
    split at he
    · exact he
    · exact firstStop_subset _ (by assumption) he
  apply history_subtrees n root EvalState.empty e ordinary
  rw [remaining, consumer]
  let binder := EvalCall.bindSequenceBuiltinArguments b md args ctx env
  apply child_entries (fun _ _ => false) (fuel + 1) _ binder e.state e.state rfl
  · intro bad
    obtain ⟨cont, eq⟩ := applyBuiltinCountedSequence_binder
      (override (BreakpointReplay.openBreakAt (fun _ _ => false) (fuel + 1)) binder e.state bad)
      b md args ctx env
    rw [eq, EvalM.bind_runState, override_at]
  · exact List.mem_cons_self

private theorem written_history (arg : Expr) (n : Nat) (hn : ∀ name, arg ≠ .param name)
    (hs : ∀ operand, arg ≠ .sequenceSpread operand) :
    (⟨n + 8, binder arg, writtenState arg⟩ : Entry) ∈
      (history (fun _ _ => false) (n + 15) (root arg) EvalState.empty).entries := by
  have reached := (written_prefix arg n hn hs).1
  rw [history_prefix, History.truncate] at reached
  split at reached
  · exact reached
  · exact firstStop_subset _ (by assumption) reached

/-- Every admitted public `count(arg)` with one fresh written slot enters its arity-checked binder
    on exactly the singleton heap. The argument can itself fail or diverge. Public admission (the
    received argument holds no activated host level, and the identified program passes the public
    admission check) and the slot's syntactic form are the only premises. -/
theorem public_count_written (arg : Expr) (rows : RootRowInputs)
    (incoming : arg.holdsActivatedHostLevel = false)
    (admit : checkProgramAdmission (program ((identifyPropertyExpr arg).run' 0)) = .ok ())
    (hn : ∀ name, (identifyPropertyExpr arg).run' 0 ≠ .param name)
    (hs : ∀ operand, (identifyPropertyExpr arg).run' 0 ≠ .sequenceSpread operand) :
    let source := (identifyPropertyExpr arg).run' 0
    (∀ rec, (PublicRunBridge.runResultWith rec (program arg) rows).runState EvalState.empty =
      (rec (root source) >>= exportRunValue).runState EvalState.empty) ∧
    (∀ n, (⟨n + 8, binder source, writtenState source⟩ : Entry) ∈
      (history (fun _ _ => false) (n + 15) (root source) EvalState.empty).entries) ∧
    CellsBorn (writtenState source) ∧
    ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded .countBuiltin (binderArgs source) k (writtenState source) := by
  let source := (identifyPropertyExpr arg).run' 0
  have hb : BExpr 0 source := bExpr_of_minted (w := ActivationChainMinting.MintWorld.empty)
    (ActivationChainMinting.identified_minted _ arg 0)
  have hc : BCtx 0 caller := bCtx_of_minted (w := ActivationChainMinting.MintWorld.empty)
    (ActivationChainMinting.entry_ctx_minted _)
  have step := supply_bsound (P := fun s => s = EvalState.empty) (source := source) (caller := caller)
    (values := []) (fun s he => by subst he; exact ⟨⟨AddressInvariant.entry_ctx_valid _, AddressInvariant.VEV.nil⟩,
      hb, hc⟩) EvalState.empty reached_empty rfl
  rw [NeedControl.Allocation.supply_nonparameter _ _ _ _ hn] at step
  have born : CellsBorn (writtenState source) := step.1.born
  refine ⟨fun rec => ?_, fun n => written_history source n hn hs, born, fun k => probeFuel_evalUnbounded born _ _ k⟩
  rw [ValidationFrame.runResultWith_split_pure,
    ValidationFrame.admitReceived_of_clean (by simp [program, callee, Expr.holdsActivatedHostLevel, incoming])]
  have identified : (identifyPropertyExpr (program arg)).run' 0 = program source := by
    simp only [program, callee, identifyPropertyExpr, List.mapM, List.mapM.loop]
    rfl
  rw [identified, admit]
  rfl

/-- The literal family requires no admission, reachability or heap premise. -/
theorem public_count_literal (value : Int) (rows : RootRowInputs) :
    (∀ rec, (PublicRunBridge.runResultWith rec (program (.num value)) rows).runState EvalState.empty =
      (rec (root (.num value)) >>= exportRunValue).runState EvalState.empty) ∧
    (∀ n, (⟨n + 8, binder (.num value), writtenState (.num value)⟩ : Entry) ∈
      (history (fun _ _ => false) (n + 15) (root (.num value)) EvalState.empty).entries) ∧
    CellsBorn (writtenState (.num value)) ∧ ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded .countBuiltin
      (binderArgs (.num value)) k (writtenState (.num value)) := by
  have identified : (identifyPropertyExpr (.num value)).run' 0 = .num value := by
    rw [identifyPropertyExpr]; rfl
  have admit : checkProgramAdmission (program (.num value)) = .ok () := by
    simp [program, callee, checkProgramAdmission, hostProvenanceViolation?, scanHostProvenanceExpr,
      aliasDeclarationViolation?, aliasDeclarationConflictExpr?, aliasOccurrencesExpr,
      aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go, aliasDeclarationFieldViolation?,
      aliasDeclarationFieldConflictExpr?, aliasFieldOccurrencesExpr, aliasDeclarationFieldConflictIn?,
      aliasDeclarationFieldConflictIn?.go, declarationIdentityViolation?, propertyIdentityViolation?,
      propertyIdentityConflictExpr?, declaredPropertiesExpr, propertyIdentityConflictIn?,
      propertyIdentityConflictIn?.go, ownerViewViolation?, ownerViewConflictExpr?, ownerViewConflictIn?,
      ownerViewConflictIn?.go, ownerViewOccurrencesExpr, internalStepViolation?, Expr.holdsInternalMaterializer,
      Expr.holdsBuiltin, declarationStructureViolation?, ownerOpensViolation?, ownerOpensConflictIn?,
      ownerOpensConflictIn?.go, algorithmBodyViolation?, algorithmBodyConflictIn?, algorithmBodyConflictIn?.go,
      structureOccurrencesExpr, duplicateNameViolation?, Algorithm.findDuplicatePropName.firstDuplicateName,
      validateExprTree, List.attach_cons]
    rfl
  have h := public_count_written (.num value) rows (by simp [Expr.holdsActivatedHostLevel])
    (by rw [identified]; exact admit)
    (by rw [identified]; intro _ h; cases h) (by rw [identified]; intro _ h; cases h)
  dsimp only at h
  rw [identified] at h
  exact h

/-- The singleton supply passes the arity check and the probe starts at cell zero. -/
theorem written_probe_address (source : Expr) :
    ∃ ci, collectSequenceCallableCallItems (binderArgs source) = [ci] ∧ ci.need? = some 0 :=
  ⟨_, rfl, rfl⟩

/-- `G(*xs) = count(xs)`, called with no supplied items. The user's call allocates the
    collector. The parameter slot of the inner call forwards it at address zero. -/
def forwardedProgram : Expr :=
  .algorithmExpr (algPrivate [] [] [("G", algWithParameters [{ name := "xs", kind := .collecting }]
    [] [] [program (.param "xs")])] [.call (.resolve "G") []])

/-- The sole cell of this run is the empty collector owned by `G`. -/
private def soleCollector (s : EvalState) : Bool :=
  match s.needs.toList with
  | [{ suspension := .collector [], .. }] => true
  | _ => false

private theorem soleCollector_born {s : EvalState} (h : soleCollector s = true) : CellsBorn s := by
  intro a c hc
  have hm : c ∈ s.needs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc)
  unfold soleCollector at h
  split at h
  · rename_i eq
    rw [eq, List.mem_singleton] at hm
    subst c
    trivial
  · contradiction

private def forwardedSlot : Stop
  | .evalResolvedCallCounted (.builtin .countBuiltin) [.param x] ctx env _ _, s =>
    x == "xs" && soleCollector s &&
      match (supplyNeed (.param x) ctx env).runState s with
      | (.ok 0, t) => soleCollector t
      | _ => false
  | _, _ => false

private def forwardedBinder : Stop
  | .bindSequenceBuiltinArguments .countBuiltin md args _ _, s =>
    soleCollector s && md.suffixArgs.isEmpty && match collectSequenceCallableCallItems args with
      | [ci] => ci.need? == some 0 && (match ci.source? with | some (.param x) => x == "xs" | _ => false)
      | _ => false
  | _, _ => false

private def forwardedPrepared : Expr :=
  .algorithmExpr (.mk none [] [] [{ (privateProp "G" (.mk none
    [.capture { name := "xs", kind := .collecting }] [] [] [program (.param "xs")] (some (.syntax 2)))) with
    identity := some (.syntax 1) }] [.call (.resolve "G") []] (some (.syntax 0)))

private theorem forward_identified : (identifyPropertyExpr forwardedProgram).run' 0 = forwardedPrepared := by
  simp only [forwardedProgram, forwardedPrepared, algPrivate, propsPrivate, List.map_cons, List.map_nil,
    algWithParameters, privateProp, program, callee, identifyPropertyExpr, identifyPropertyAlgorithm,
    identifyPropertyDefinition, List.mapM, List.mapM.loop]
  rfl

private theorem forward_entry (rec : EvalRec) (rows : RootRowInputs) :
    (PublicRunBridge.runResultWith rec forwardedProgram rows).runState EvalState.empty =
      (rec (.evalRunValue forwardedPrepared caller []) >>= exportRunValue).runState EvalState.empty := by
  rw [ValidationFrame.runResultWith_split_pure,
    ValidationFrame.admitReceived_of_clean (by decide +kernel : forwardedProgram.holdsActivatedHostLevel = false),
    forward_identified]
  have admission : checkProgramAdmission forwardedPrepared = .ok () := by
    cbv
    simp [scanHostProvenanceExpr, aliasDeclarationViolation?, aliasDeclarationConflictExpr?,
      aliasOccurrencesExpr, aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go,
      aliasDeclarationFieldViolation?, aliasDeclarationFieldConflictExpr?, aliasFieldOccurrencesExpr,
      aliasFieldOccurrencesAlgorithm, aliasDeclarationFieldConflictIn?, aliasDeclarationFieldConflictIn?.go,
      declarationIdentityViolation?, propertyIdentityViolation?, propertyIdentityConflictExpr?,
      declaredPropertiesExpr, propertyIdentityConflictIn?, propertyIdentityConflictIn?.go, ownerViewViolation?,
      ownerViewConflictExpr?, ownerViewConflictIn?, ownerViewConflictIn?.go, ownerViewOccurrencesExpr,
      validateExprTree, List.attach_cons] <;> first | rfl | cbv
    simp only [scanHostProvenanceExpr]
    cbv
  rw [admission]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem forwarded_observation :
    ((PublicRunBridge.runResultWith (evalFuel 48) forwardedProgram []).runState EvalState.empty).1 =
      .ok (.atom 0) ∧
    ((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt forwardedSlot 48) forwardedProgram []).runState
      EvalState.empty).1.isIncomplete = true ∧
    ((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt forwardedBinder 48) forwardedProgram []).runState
      EvalState.empty).1.isIncomplete = true := by
  rw [forward_entry, forward_entry, forward_entry]
  cbv
  exact ⟨rfl, trivial⟩

private theorem matched_entry (stop : Stop) {entries pre : List Entry} (h : firstStop stop entries = some pre) :
    ∃ e ∈ entries, stop e.call e.state = true := by
  induction entries generalizing pre with
  | nil => cases h
  | cons e es ih =>
    unfold firstStop at h
    split at h
    · exact ⟨e, List.mem_cons_self, by assumption⟩
    · cases tail : firstStop stop es with
      | none => simp [tail] at h
      | some p =>
        obtain ⟨x, hx, hit⟩ := ih tail
        exact ⟨x, List.mem_cons_of_mem _ hx, hit⟩

private theorem forwarded_hit (stop : Stop)
    (hit : ((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt stop 48) forwardedProgram []).runState
      EvalState.empty).1.isIncomplete = true) :
    ∃ e ∈ (history (fun _ _ => false) 48 (.evalRunValue forwardedPrepared caller []) EvalState.empty).entries,
      stop e.call e.state = true := by
  have eq := congrArg Prod.snd
    (BreakpointReplay.openBreakAt_ordered_prefix stop 48 (.evalRunValue forwardedPrepared caller []) EvalState.empty)
  cases h : firstStop stop _ with
  | some pre => exact matched_entry stop h
  | none =>
    simp only [h] at eq
    have ordinary := forwarded_observation.1
    rw [forward_entry, EvalM.bind_runState] at ordinary hit
    rw [eq, ordinary] at hit
    cases hit

/-- In the ordinary execution of `G()`, the inner call supplies the existing collector at zero.
    Its arity-correct binder probes that same address on a born heap at every insertion length. -/
theorem public_count_forwarded (rows : RootRowInputs) :
    ∃ (r : EvalCall) (k : r.Ret → EvalM Result),
    (∀ rec, (PublicRunBridge.runResultWith rec forwardedProgram rows).runState EvalState.empty =
      (rec r >>= k).runState EvalState.empty) ∧
    (∃ e ∈ (history (fun _ _ => false) 48 r EvalState.empty).entries,
      ∃ ctx env name orig t, e.call = .evalResolvedCallCounted (.builtin .countBuiltin) [.param "xs"] ctx env name orig ∧
        (supplyNeed (.param "xs") ctx env).runState e.state = (.ok 0, t) ∧
        e.state.needs.size = 1 ∧ t.needs.size = 1 ∧ CellsBorn t) ∧
    (∃ e ∈ (history (fun _ _ => false) 48 r EvalState.empty).entries,
      ∃ md args ctx env ci, e.call = .bindSequenceBuiltinArguments .countBuiltin md args ctx env ∧
        md.suffixArgs = [] ∧ collectSequenceCallableCallItems args = [ci] ∧ ci.need? = some 0 ∧
        CellsBorn e.state ∧ ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded .countBuiltin args k e.state) := by
  refine ⟨.evalRunValue forwardedPrepared caller [], exportRunValue, fun rec => forward_entry rec rows, ?_, ?_⟩
  · obtain ⟨e, he, obs⟩ := forwarded_hit _ forwarded_observation.2.1
    unfold forwardedSlot at obs
    split at obs <;> try contradiction
    rename_i x ctx env name orig hc
    simp only [Bool.and_eq_true, beq_iff_eq] at obs
    obtain ⟨⟨rfl, before⟩, after⟩ := obs
    split at after <;> try contradiction
    rename_i t hr
    have size {s : EvalState} (h : soleCollector s = true) : s.needs.size = 1 := by
      unfold soleCollector at h
      split at h <;> try contradiction
      rename_i eq
      rw [← Array.length_toList, eq]
      rfl
    exact ⟨e, he, ctx, env, name, orig, t, hc, hr, size before, size after, soleCollector_born after⟩
  · obtain ⟨e, he, obs⟩ := forwarded_hit _ forwarded_observation.2.2
    unfold forwardedBinder at obs
    split at obs <;> try contradiction
    rename_i md args ctx env hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at obs
    obtain ⟨⟨born, arity⟩, item⟩ := obs
    split at item <;> try contradiction
    rename_i ci hi
    simp only [Bool.and_eq_true, beq_iff_eq] at item
    exact ⟨e, he, md, args, ctx, env, ci, hc, arity, hi, item.1, soleCollector_born born,
      fun k => probeFuel_evalUnbounded (soleCollector_born born) _ _ k⟩

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_written

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_literal

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_forwarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_forwarded

/-- info: 'KatLang.HeapInsertionPublicCount.written_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPublicCount.written_prefix

open BreakpointReplay

private def finalSlot (j : Int) (fails : Bool) : Expr :=
  if fails then .binary .div (.num 1) (.num 0) else .num j

/-- Two consecutive count rows. The last slot is either an integer or a division by zero. -/
def countPair (i j : Int) (fails : Bool) : Expr :=
  .algorithmExpr (alg [] [] [] [program (.num i), program (finalSlot j fails)])

private def preparedPair (i j : Int) (fails : Bool) : Expr :=
  .algorithmExpr (.mk none [] [] [] [program (.num i), program (finalSlot j fails)] (some (.syntax 0)))

/-- The root request produced by public identification and admission for these two rows. -/
def pairRoot (i j : Int) (fails : Bool) := EvalCall.evalRunValue (preparedPair i j fails) caller []

private theorem pair_identified (i j : Int) (fails : Bool) :
    (identifyPropertyExpr (countPair i j fails)).run' 0 = preparedPair i j fails := by
  cases fails <;> simp only [finalSlot, countPair, preparedPair, alg, program, identifyPropertyExpr, identifyPropertyAlgorithm,
    List.mapM, List.mapM.loop, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

private theorem pair_entry (rec : EvalRec) (i j : Int) (fails : Bool) (rows : RootRowInputs) :
    (PublicRunBridge.runResultWith rec (countPair i j fails) rows).runState EvalState.empty =
      (rec (pairRoot i j fails) >>= exportRunValue).runState EvalState.empty := by
  rw [ValidationFrame.runResultWith_split_pure,
    ValidationFrame.admitReceived_of_clean (by
      cases fails <;> simp [countPair, finalSlot, alg, program, callee, Expr.holdsActivatedHostLevel,
        Algorithm.holdsActivatedHostLevel, ScopeCtx.parentHoldsActivatedHostLevel]),
    pair_identified]
  have admission : checkProgramAdmission (preparedPair i j fails) = .ok () := by
    cases fails <;> cbv
    all_goals simp [scanHostProvenanceExpr, aliasDeclarationViolation?, aliasDeclarationConflictExpr?,
      aliasOccurrencesExpr, aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go,
      aliasDeclarationFieldViolation?, aliasDeclarationFieldConflictExpr?, aliasFieldOccurrencesExpr,
      aliasFieldOccurrencesAlgorithm, aliasDeclarationFieldConflictIn?, aliasDeclarationFieldConflictIn?.go,
      declarationIdentityViolation?, propertyIdentityViolation?, propertyIdentityConflictExpr?,
      declaredPropertiesExpr, propertyIdentityConflictIn?, propertyIdentityConflictIn?.go, ownerViewViolation?,
      ownerViewConflictExpr?, ownerViewConflictIn?, ownerViewConflictIn?.go, ownerViewOccurrencesExpr,
      validateExprTree, List.attach_cons] <;> first | rfl | cbv
    all_goals simp only [scanHostProvenanceExpr]
    all_goals cbv
  rw [admission]
  rfl

/-- At this arity-correct count binder the freshly supplied cell is the last heap entry. -/
def countAt (a : Nat) : Stop
  | .bindSequenceBuiltinArguments .countBuiltin md args _ _, s =>
    s.needs.size == a + 1 && md.suffixArgs.isEmpty && match collectSequenceCallableCallItems args with
      | [ci] => ci.need? == some a
      | _ => false
  | _, _ => false

/-- The run keeps both cells. Its outcome and the second cell's memo record whether the
    final argument succeeded or raised an ordinary error. -/
def pairOutcome (i j : Int) (fails : Bool) : Prop :=
  let r := (evalFuel 48 (pairRoot i j fails)).runState EvalState.empty
  r.2.needs.size = 2 ∧
  match r.1, (r.2.needs[1]?).map NeedCell.state, fails with
  | .ok _, some (.completed (.ok _)), false => True
  | .error outer, some (.completed (.error stored)), true =>
    KatLangTests.innermostIsDivByZero outer = true ∧ KatLangTests.innermostIsDivByZero stored = true
  | _, _, _ => False

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem pair_observation (i j : Int) (fails : Bool) :
    ((openBreakAt exhaustedBinder 48 (pairRoot i j fails)).runState EvalState.empty).1.isIncomplete = false ∧
    ((evalFuel 48 (pairRoot i j fails)).runState EvalState.empty).1.isIncomplete = false ∧
    ((openBreakAt (countAt 0) 48 (pairRoot i j fails)).runState EvalState.empty).1.isIncomplete = true ∧
    ((openBreakAt (countAt 1) 48 (pairRoot i j fails)).runState EvalState.empty).1.isIncomplete = true ∧
    pairOutcome i j fails := by
  unfold pairOutcome
  cases fails <;> cbv

private theorem pair_hit {i j : Int} {fails : Bool} (stop : Stop)
    (completed : ((evalFuel 48 (pairRoot i j fails)).runState EvalState.empty).1.isIncomplete = false)
    (hit : ((openBreakAt stop 48 (pairRoot i j fails)).runState EvalState.empty).1.isIncomplete = true) :
    ∃ e ∈ (history (fun _ _ => false) 48 (pairRoot i j fails) EvalState.empty).entries,
      stop e.call e.state = true := by
  have eq := congrArg Prod.snd (openBreakAt_ordered_prefix stop 48 (pairRoot i j fails) EvalState.empty)
  cases h : firstStop stop _ with
  | some pre => exact matched_entry stop h
  | none =>
    simp only [h] at eq
    rw [eq, completed] at hit
    cases hit

/-- Both consecutive count binders occur in the ordinary public run. Every probing binder
    at every evaluator fuel is stable for every insertion length, including on the run
    that ends in a memoized division-by-zero error. -/
theorem public_count_pair (i j : Int) (fails : Bool) (rows : RootRowInputs) :
    (∀ rec, (PublicRunBridge.runResultWith rec (countPair i j fails) rows).runState EvalState.empty =
      (rec (pairRoot i j fails) >>= exportRunValue).runState EvalState.empty) ∧
    (∀ a ∈ [0, 1], ∃ e ∈ (history (fun _ _ => false) 48 (pairRoot i j fails) EvalState.empty).entries,
      countAt a e.call e.state = true) ∧ pairOutcome i j fails ∧
    ∀ n, ∀ e ∈ (history (fun _ _ => false) n (pairRoot i j fails) EvalState.empty).entries,
      ∀ b md args ctx env, e.call = .bindSequenceBuiltinArguments b md args ctx env →
        (collectSequenceCallableCallItems args).length = 1 + md.suffixArgs.length →
        ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded b args k e.state := by
  obtain ⟨quiet, completed, first, second, outcome⟩ := pair_observation i j fails
  refine ⟨fun rec => pair_entry rec i j fails rows, ?_, outcome, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact pair_hit _ completed first
    · exact pair_hit _ completed second
  · intro n e he b md args ctx env hc arity k
    exact HeapInsertionBinderExits.probeFuel_of_settles
      (entrySettles_allFuel quiet n e he b md args ctx env hc arity) k

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_pair

/-! ## Birth at the second binder, carried through the first binder's execution -/

/-- An arity-correct count binder over one supplied cell, the last cell of its entry heap. -/
theorem countAt_spec {a : Nat} {c : EvalCall} {s : EvalState} (h : countAt a c s = true) :
    ∃ md args ctx env ci, c = .bindSequenceBuiltinArguments .countBuiltin md args ctx env ∧ md.suffixArgs = [] ∧
      collectSequenceCallableCallItems args = [ci] ∧ ci.need? = some a ∧ s.needs.size = a + 1 := by
  unfold countAt at h
  split at h <;> try contradiction
  rename_i md args ctx env
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨size, arity⟩, item⟩ := h
  split at item <;> try contradiction
  rename_i ci items
  exact ⟨md, args, ctx, env, ci, rfl, arity, items, by simpa using item, size⟩

/-- The public root request of the two rows is made inside the combined contract: the empty state is
    reached, and the identified program and the root caller hold no activation. -/
private theorem pair_root_pre (i j : Int) (fails : Bool) :
    bornContract.Pre (pairRoot i j fails) EvalState.empty := by
  refine ⟨reached_empty, ⟨AddressInvariant.entry_ctx_valid _, AddressInvariant.VEV.nil⟩, ?_, ?_⟩
  · have identified := bExpr_of_minted (w := ActivationChainMinting.MintWorld.empty)
      (ActivationChainMinting.identified_minted _ (countPair i j fails) 0)
    rw [pair_identified] at identified
    exact identified
  · exact bCtx_of_minted (w := ActivationChainMinting.MintWorld.empty)
      (ActivationChainMinting.entry_ctx_minted _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- The tagged interpreter stops at each count binder before any request outside the proved domain: its
    final state carries the tag. -/
private theorem pair_tagged (i j : Int) (fails : Bool) (tag : Nat) :
    ((prefixRunWith firstUnchecked (countAt 0) tag 48 (pairRoot i j fails)).runState EvalState.empty).2.tickCounter = tag ∧
    ((prefixRunWith firstUnchecked (countAt 1) tag 48 (pairRoot i j fails)).runState EvalState.empty).2.tickCounter = tag := by
  cases fails <;> cbv <;> exact ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Both rows use covered request bodies, including projection after the second slot fails. -/
private theorem pair_covered (i j : Int) (fails : Bool) :
    ((openBreakAt firstUnchecked 48 (pairRoot i j fails)).runState EvalState.empty).1.isIncomplete = false := by
  cases fails <;> cbv

/-- **THE SECOND COUNT BINDER IS REACHED WITH BORN CELLS, CARRIED FROM THE EMPTY STATE THROUGH THE FIRST
    BINDER'S ACTUAL EXECUTION.** The public program `{ count(i), count(final) }`, for all integers and for a
    final slot that is an integer or a division by zero, with arbitrary root-row inputs:
    * the public wrapper issues the root request from `EvalState.empty`;
    * each arity-correct count binder occurs in the ordinary history at fuel 48, the first over cell zero on
      a one-cell heap and the second over cell one on a two-cell heap;
    * each is entered inside the combined contract, so its entry state is `Reached` and every cell there is
      born. The contract is carried from the empty state by `covered_keeps` alone (`prefix_target`): every
      request before the binder has a preservation proof. For the second binder that is the first binder's
      whole execution: its arity check, its retained-slice probe, the miss, the collection item's demand
      (`demandNeedRecursive_keeps`: marking cell zero, its computation, storing the outcome in the returned
      heap) and the binder's return (`bindSequenceBuiltinArguments_keeps`);
    * hence `ProbeFuel evalUnbounded` at each binder for every insertion length (`probeFuel_evalUnbounded`):
      here fuel stability follows from birth, not from an observed settled walk;
    * with two integer slots, every request at EVERY evaluator fuel is covered and entered inside the
      contract. `public_count_pair_reached` below also covers the full failing history and the exit heap.
    No premise: no replay, no `CellsBorn` at either binder, no `bornContract.Body`. -/
theorem public_count_pair_born (i j : Int) (fails : Bool) (rows : RootRowInputs) :
    (∀ rec, (PublicRunBridge.runResultWith rec (countPair i j fails) rows).runState EvalState.empty =
      (rec (pairRoot i j fails) >>= exportRunValue).runState EvalState.empty) ∧
    (∀ a ∈ [0, 1], ∃ e ∈ (history (fun _ _ => false) 48 (pairRoot i j fails) EvalState.empty).entries,
      ∃ md args ctx env ci, e.call = .bindSequenceBuiltinArguments .countBuiltin md args ctx env ∧
        md.suffixArgs = [] ∧ collectSequenceCallableCallItems args = [ci] ∧ ci.need? = some a ∧
        e.state.needs.size = a + 1 ∧ bornContract.Pre e.call e.state ∧ CellsBorn e.state ∧
        ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded .countBuiltin args k e.state) ∧
    (fails = false → ∀ n, ∀ e ∈ (history (fun _ _ => false) n (pairRoot i j fails) EvalState.empty).entries,
      Covered e.call ∧ bornContract.Pre e.call e.state) := by
  have root := pair_root_pre i j fails
  refine ⟨fun rec => pair_entry rec i j fails rows, fun a member => ?_, fun integer => ?_⟩
  · have distinct : (prefixRunWith firstUnchecked (countAt a) 0 48 (pairRoot i j fails)).runState EvalState.empty ≠
        (prefixRunWith firstUnchecked (countAt a) 1 48 (pairRoot i j fails)).runState EvalState.empty := by
      intro same
      have ticks := congrArg (fun r => r.2.tickCounter) same
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [(pair_tagged i j fails 0).1, (pair_tagged i j fails 1).1] at ticks
        cases ticks
      · rw [(pair_tagged i j fails 0).2, (pair_tagged i j fails 1).2] at ticks
        cases ticks
    obtain ⟨e, certified, binder, pre⟩ := prefix_target firstUnchecked firstUnchecked_within (countAt a) 48 0 1
      (pairRoot i j fails) EvalState.empty root distinct
    have ordinary : e ∈ (history (fun _ _ => false) 48 (pairRoot i j fails) EvalState.empty).entries := by
      unfold History.truncate at certified
      split at certified
      · exact certified
      · exact firstStop_subset _ (by assumption) certified
    obtain ⟨md, args, ctx, env, ci, call, arity, items, need, size⟩ := countAt_spec binder
    exact ⟨e, ordinary, md, args, ctx, env, ci, call, arity, items, need, size, pre, pre.1.born,
      fun k => probeFuel_evalUnbounded pre.1.born _ _ k⟩
  · subst integer
    exact covered_run_pre firstUnchecked firstUnchecked_within root (pair_covered i j false)

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_pair_born' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_pair_born

/-- On each of the two-count programs, every request in every ordinary history starts in a
    reached state, and the completed root retains a born heap even after the second demand fails. -/
theorem public_count_pair_reached (i j : Int) (fails : Bool) (rows : RootRowInputs) :
    (∀ rec, (PublicRunBridge.runResultWith rec (countPair i j fails) rows).runState EvalState.empty =
      (rec (pairRoot i j fails) >>= exportRunValue).runState EvalState.empty) ∧
    (∀ n, ∀ e ∈ (history (fun _ _ => false) n (pairRoot i j fails) EvalState.empty).entries,
      Covered e.call ∧ bornContract.Pre e.call e.state) ∧
    CellsBorn ((evalFuel 48 (pairRoot i j fails)).runState EvalState.empty).2 := by
  have hp := pair_root_pre i j fails
  have quiet := pair_covered i j fails
  exact ⟨fun rec => pair_entry rec i j fails rows,
    covered_run_pre firstUnchecked firstUnchecked_within hp quiet,
    (covered_run_post firstUnchecked firstUnchecked_within hp quiet (pair_observation i j fails).2.1).1.born⟩

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_pair_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_pair_reached

/-! ## A count binder after a property read

`X = { 5 }`, `count(X)`, `count(1)`. The first count's argument is the written name `X`: its binder probes
the suspended reference, misses, and demands the cell, whose evaluation reads the property through
`evalZeroArgPropertyAccessCounted`. That read publishes `X` and returns. The second count's binder is entered
afterwards, over the literal's cell. Every request of the run is covered, so each is entered inside the
combined contract at every evaluator fuel. -/

/-- `X = { 5 }`, `count(X)`, `count(1)`: the block of `HeapInsertionCellsBornGuards.blockProperty` with a
    second count row. -/
def propertyThenCount : Expr :=
  .algorithmExpr (algPrivate [] [] [("X", alg [] [] [] [.num 5])] [program (.resolve "X"), program (.num 1)])

private def propertyPrepared : Expr :=
  .algorithmExpr (.mk none [] [] [{ (privateProp "X" (.mk none [] [] [] [.num 5] (some (.syntax 2)))) with
    identity := some (.syntax 1) }] [program (.resolve "X"), program (.num 1)] (some (.syntax 0)))

/-- The root request public identification and admission issue for this program. -/
def propertyRoot : EvalCall := .evalRunValue propertyPrepared caller []

private theorem property_identified : (identifyPropertyExpr propertyThenCount).run' 0 = propertyPrepared := by
  simp only [propertyThenCount, propertyPrepared, algPrivate, propsPrivate, List.map_cons, List.map_nil,
    alg, privateProp, program, callee, identifyPropertyExpr, identifyPropertyAlgorithm,
    identifyPropertyDefinition, List.mapM, List.mapM.loop]
  rfl

private theorem property_entry (rec : EvalRec) (rows : RootRowInputs) :
    (PublicRunBridge.runResultWith rec propertyThenCount rows).runState EvalState.empty =
      (rec propertyRoot >>= exportRunValue).runState EvalState.empty := by
  rw [ValidationFrame.runResultWith_split_pure,
    ValidationFrame.admitReceived_of_clean (by decide +kernel : propertyThenCount.holdsActivatedHostLevel = false),
    property_identified]
  have admission : checkProgramAdmission propertyPrepared = .ok () := by
    cbv
    simp [scanHostProvenanceExpr, aliasDeclarationViolation?, aliasDeclarationConflictExpr?,
      aliasOccurrencesExpr, aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go,
      aliasDeclarationFieldViolation?, aliasDeclarationFieldConflictExpr?, aliasFieldOccurrencesExpr,
      aliasFieldOccurrencesAlgorithm, aliasDeclarationFieldConflictIn?, aliasDeclarationFieldConflictIn?.go,
      declarationIdentityViolation?, propertyIdentityViolation?, propertyIdentityConflictExpr?,
      declaredPropertiesExpr, propertyIdentityConflictIn?, propertyIdentityConflictIn?.go, ownerViewViolation?,
      ownerViewConflictExpr?, ownerViewConflictIn?, ownerViewConflictIn?.go, ownerViewOccurrencesExpr,
      validateExprTree, List.attach_cons] <;> first | rfl | cbv
    simp only [scanHostProvenanceExpr]
    cbv
  rw [admission]
  rfl

private theorem property_root_pre : bornContract.Pre propertyRoot EvalState.empty := by
  refine ⟨reached_empty, ⟨AddressInvariant.entry_ctx_valid _, AddressInvariant.VEV.nil⟩, ?_, ?_⟩
  · have identified := bExpr_of_minted (w := ActivationChainMinting.MintWorld.empty)
      (ActivationChainMinting.identified_minted _ propertyThenCount 0)
    rw [property_identified] at identified
    exact identified
  · exact bCtx_of_minted (w := ActivationChainMinting.MintWorld.empty)
      (ActivationChainMinting.entry_ctx_minted _)

/-- The first count binder: over cell zero, written `X`, on a one-cell heap, before any publication. -/
def countOfProperty : Stop
  | .bindSequenceBuiltinArguments .countBuiltin md args _ _, s =>
    s.needs.size == 1 && s.zeroArgPropertyCache.isEmpty && md.suffixArgs.isEmpty &&
      match collectSequenceCallableCallItems args with
      | [ci] => ci.need? == some 0 && match ci.source? with
        | some (.resolve x) => x == "X"
        | _ => false
      | _ => false
  | _, _ => false

/-- The property-style read of `X`, requested while cell zero is being evaluated and nothing is published. -/
def readOfProperty : Stop
  | .evalZeroArgPropertyAccessCounted _ _ binding _ _ _ request, s =>
    binding.name == "X" && request.isRead && s.needs.size == 1 && s.zeroArgPropertyCache.isEmpty &&
      match s.needs[0]? with
      | some cell => (match cell.state with
        | .evaluating => true
        | _ => false)
      | none => false
  | _, _ => false

/-- The second count binder: over cell one, written `1`, on a two-cell heap whose property cache holds
    one published entry. -/
def countAfterProperty : Stop
  | .bindSequenceBuiltinArguments .countBuiltin md args _ _, s =>
    s.needs.size == 2 && s.zeroArgPropertyCache.length == 1 && md.suffixArgs.isEmpty &&
      match collectSequenceCallableCallItems args with
      | [ci] => ci.need? == some 1 && match ci.source? with
        | some (.num v) => v == 1
        | _ => false
      | _ => false
  | _, _ => false

theorem countOfProperty_spec {c : EvalCall} {s : EvalState} (h : countOfProperty c s = true) :
    ∃ md args ctx env ci, c = .bindSequenceBuiltinArguments .countBuiltin md args ctx env ∧ md.suffixArgs = [] ∧
      collectSequenceCallableCallItems args = [ci] ∧ ci.need? = some 0 ∧ ci.source? = some (.resolve "X") ∧
      s.needs.size = 1 ∧ s.zeroArgPropertyCache = [] := by
  unfold countOfProperty at h
  split at h <;> try contradiction
  rename_i md args ctx env
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨size, cache⟩, arity⟩, item⟩ := h
  split at item <;> try contradiction
  rename_i ci items
  simp only [Bool.and_eq_true, beq_iff_eq] at item
  obtain ⟨need, source⟩ := item
  split at source <;> try contradiction
  rename_i x written
  rw [beq_iff_eq] at source
  subst source
  exact ⟨md, args, ctx, env, ci, rfl, arity, items, need, written, size, cache⟩

theorem readOfProperty_spec {c : EvalCall} {s : EvalState} (h : readOfProperty c s = true) :
    ∃ kind owner binding alg ctx env request,
      c = .evalZeroArgPropertyAccessCounted kind owner binding alg ctx env request ∧ binding.name = "X" ∧
      request.isRead = true ∧ s.needs.size = 1 ∧ s.zeroArgPropertyCache = [] ∧
      ∃ cell, s.needs[0]? = some cell ∧ cell.state = .evaluating := by
  unfold readOfProperty at h
  split at h <;> try contradiction
  rename_i kind owner binding alg ctx env request
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨name, read⟩, size⟩, cache⟩, evaluating⟩ := h
  split at evaluating <;> try contradiction
  rename_i cell found
  split at evaluating <;> try contradiction
  rename_i marked
  exact ⟨kind, owner, binding, alg, ctx, env, request, rfl, name, read, size, cache, cell, found, marked⟩

theorem countAfterProperty_spec {c : EvalCall} {s : EvalState} (h : countAfterProperty c s = true) :
    ∃ md args ctx env ci, c = .bindSequenceBuiltinArguments .countBuiltin md args ctx env ∧ md.suffixArgs = [] ∧
      collectSequenceCallableCallItems args = [ci] ∧ ci.need? = some 1 ∧ ci.source? = some (.num 1) ∧
      s.needs.size = 2 ∧ s.zeroArgPropertyCache.length = 1 := by
  unfold countAfterProperty at h
  split at h <;> try contradiction
  rename_i md args ctx env
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨size, cache⟩, arity⟩, item⟩ := h
  split at item <;> try contradiction
  rename_i ci items
  simp only [Bool.and_eq_true, beq_iff_eq] at item
  obtain ⟨need, source⟩ := item
  split at source <;> try contradiction
  rename_i v written
  rw [beq_iff_eq] at source
  subst source
  exact ⟨md, args, ctx, env, ci, rfl, arity, items, need, written, size, cache⟩

/-- A property read is covered and is no count binder. -/
private theorem read_passes {c : EvalCall} {s : EvalState} (h : readOfProperty c s = true) :
    (firstUnchecked c s || countAfterProperty c s) = false := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := readOfProperty_spec h
  rfl

/-- The first count binder is covered and is no property read. -/
private theorem first_passes {c : EvalCall} {s : EvalState} (h : countOfProperty c s = true) :
    (firstUnchecked c s || readOfProperty c s) = false := by
  obtain ⟨_, _, _, _, _, rfl, _⟩ := countOfProperty_spec h
  rfl

/-- The entries through the first match: those before it are quiet, and it matches. -/
private theorem firstStop_split (stop : Stop) : ∀ {es pre : List Entry}, firstStop stop es = some pre →
    ∃ init f rest, es = init ++ f :: rest ∧ pre = init ++ [f] ∧ stop f.call f.state = true ∧
      ∀ x ∈ init, stop x.call x.state = false
  | [], _, h => by cases h
  | e :: es, pre, h => by
    unfold firstStop at h
    split at h
    · cases h
      exact ⟨[], e, es, rfl, rfl, by assumption, fun _ m => nomatch m⟩
    · rename_i quiet
      cases tail : firstStop stop es with
      | none => simp [tail] at h
      | some p =>
        simp only [tail, Option.map_some, Option.some.injEq] at h
        subst pre
        obtain ⟨init, f, rest, eq, pre, hit, before⟩ := firstStop_split stop tail
        refine ⟨e :: init, f, rest, by rw [eq]; rfl, by rw [pre]; rfl, hit, fun x m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact Bool.eq_false_iff.mpr quiet
        · exact before x m

/-- A target the tagged interpreter reaches under the breakpoint `stop`, and which `stop` passes, lies
    strictly before the first entry at which `stop` fires. -/
private theorem before_first {α : Type} {stop : Stop} {h : History α} {target : Entry}
    (member : target ∈ (h.truncate stop).entries) (passes : stop target.call target.state = false)
    (later : ∃ e ∈ h.entries, stop e.call e.state = true) :
    ∃ init f rest, h.entries = init ++ f :: rest ∧ target ∈ init ∧ stop f.call f.state = true ∧
      ∀ x ∈ init, stop x.call x.state = false := by
  unfold History.truncate at member
  cases found : firstStop stop h.entries with
  | none =>
    obtain ⟨e, he, fires⟩ := later
    have quiet : ∀ {xs : List Entry}, firstStop stop xs = none → ∀ x ∈ xs, stop x.call x.state = false := by
      intro xs
      induction xs with
      | nil => intro _ _ m; cases m
      | cons y ys ih =>
        intro none x m
        unfold firstStop at none
        split at none
        · cases none
        · rename_i silent
          rcases List.mem_cons.mp m with rfl | m
          · exact Bool.eq_false_iff.mpr silent
          · cases tail : firstStop stop ys with
            | none => exact ih tail x m
            | some p => simp [tail] at none
    rw [quiet found e he] at fires
    cases fires
  | some pre =>
    simp only [found] at member
    obtain ⟨init, f, rest, eq, shape, hit, before⟩ := firstStop_split stop found
    refine ⟨init, f, rest, eq, ?_, hit, before⟩
    rw [shape] at member
    rcases List.mem_append.mp member with inside | last
    · exact inside
    · rw [List.mem_singleton] at last
      subst last
      rw [passes] at hit
      cases hit

/-- A breakpoint that stops the replay of a completed ordinary run fires at an entry of that run. -/
private theorem completed_hit {n : Nat} {c : EvalCall} {s : EvalState} (stop : Stop)
    (completed : ((evalFuel n c).runState s).1.isIncomplete = false)
    (hit : ((openBreakAt stop n c).runState s).1.isIncomplete = true) :
    ∃ e ∈ (history (fun _ _ => false) n c s).entries, stop e.call e.state = true := by
  have eq := congrArg Prod.snd (openBreakAt_ordered_prefix stop n c s)
  cases h : firstStop stop _ with
  | some pre => exact matched_entry stop h
  | none =>
    simp only [h] at eq
    rw [eq, completed] at hit
    cases hit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Kernel observations at evaluator fuel 48: the ordinary run completes, no request of it is outside the
    constructor-level test of the proved domain, and the second count binder is entered. -/
private theorem property_observation :
    ((evalFuel 48 propertyRoot).runState EvalState.empty).1.isIncomplete = false ∧
    ((openBreakAt firstUnchecked 48 propertyRoot).runState EvalState.empty).1.isIncomplete = false ∧
    ((openBreakAt countAfterProperty 48 propertyRoot).runState EvalState.empty).1.isIncomplete = true := by
  cbv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- The tagged interpreter reaches the property read before the second count binder, and the first count
    binder before the property read: each final state carries the tag. -/
private theorem property_tagged (tag : Nat) :
    ((prefixRunWith (fun c s => firstUnchecked c s || countAfterProperty c s) readOfProperty tag 48
      propertyRoot).runState EvalState.empty).2.tickCounter = tag ∧
    ((prefixRunWith (fun c s => firstUnchecked c s || readOfProperty c s) countOfProperty tag 48
      propertyRoot).runState EvalState.empty).2.tickCounter = tag := by
  cbv <;> exact ⟨rfl, rfl⟩

/-- **A LATER COUNT BINDER, AFTER A PROPERTY READ, IS ENTERED WITH BORN CELLS AND A FUEL-STABLE PROBE.**
    The public program `X = { 5 }`, `count(X)`, `count(1)`, with arbitrary root-row inputs (the wrapper
    issues the same root request for all of them, so in particular for the program's own), from
    `EvalState.empty`. At evaluator fuel 48 the ordinary history is `before₁ ++ first :: between₁ ++ read ::
    between₂ ++ second :: later`, in this order:
    * `first` is the count binder over cell zero, the written name `X`, on a one-cell heap with an empty
      property cache;
    * `read` is the property-style read of the binding `X` (`evalZeroArgPropertyAccessCounted`), requested
      while cell zero is being evaluated and before anything is published: the first count's VALUE demand of
      its argument;
    * `second` is the count binder over cell one, the literal `1`, on a two-cell heap whose property cache
      holds the one entry that read published. No earlier entry is this binder. Its request and its entry
      state differ from the first binder's in the probed cell, the written source, the heap size and the
      cache.
    Each of the three is entered inside the combined contract, which `covered_keeps` carries from the empty
    state through the first binder's probe and miss, the cell's demand, the property read with its
    publication, and the first binder's return. So `CellsBorn` holds at the second binder and its retained-collector probe
    satisfies `ProbeFuel evalUnbounded` for every insertion length: fuel stability follows from birth, not
    from an observed settled walk.
    Moreover, at EVERY evaluator fuel every request of the run is covered and entered inside the contract,
    and the heap the completed run leaves at fuel 48 is born. No premise: no replay, no `CellsBorn`
    assumption, no `bornContract.Body`. -/
theorem public_count_after_property (rows : RootRowInputs) :
    (∀ rec, (PublicRunBridge.runResultWith rec propertyThenCount rows).runState EvalState.empty =
      (rec propertyRoot >>= exportRunValue).runState EvalState.empty) ∧
    (∃ before₁ first between₁ read between₂ second later,
      (history (fun _ _ => false) 48 propertyRoot EvalState.empty).entries =
        before₁ ++ first :: between₁ ++ read :: between₂ ++ second :: later ∧
      (∃ md args ctx env ci, first.call = .bindSequenceBuiltinArguments .countBuiltin md args ctx env ∧
        md.suffixArgs = [] ∧ collectSequenceCallableCallItems args = [ci] ∧ ci.need? = some 0 ∧
        ci.source? = some (.resolve "X") ∧ first.state.needs.size = 1 ∧ first.state.zeroArgPropertyCache = [] ∧
        bornContract.Pre first.call first.state) ∧
      (∃ kind owner binding alg ctx env request,
        read.call = .evalZeroArgPropertyAccessCounted kind owner binding alg ctx env request ∧
        binding.name = "X" ∧ request.isRead = true ∧ read.state.needs.size = 1 ∧
        read.state.zeroArgPropertyCache = [] ∧
        (∃ cell, read.state.needs[0]? = some cell ∧ cell.state = .evaluating) ∧
        bornContract.Pre read.call read.state) ∧
      (∃ md args ctx env ci, second.call = .bindSequenceBuiltinArguments .countBuiltin md args ctx env ∧
        md.suffixArgs = [] ∧ collectSequenceCallableCallItems args = [ci] ∧ ci.need? = some 1 ∧
        ci.source? = some (.num 1) ∧ second.state.needs.size = 2 ∧
        second.state.zeroArgPropertyCache.length = 1 ∧
        (∀ e ∈ before₁ ++ first :: between₁ ++ read :: between₂, countAfterProperty e.call e.state = false) ∧
        bornContract.Pre second.call second.state ∧ CellsBorn second.state ∧
        ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded .countBuiltin args k second.state)) ∧
    (∀ n, ∀ e ∈ (history (fun _ _ => false) n propertyRoot EvalState.empty).entries,
      Covered e.call ∧ bornContract.Pre e.call e.state) ∧
    CellsBorn ((evalFuel 48 propertyRoot).runState EvalState.empty).2 := by
  have root := property_root_pre
  obtain ⟨completed, quiet, entered⟩ := property_observation
  have covered := covered_run_pre firstUnchecked firstUnchecked_within root quiet
  have checked := allFuel_quiet firstUnchecked 48 propertyRoot EvalState.empty quiet 48
  have pre := fun e m => (covered 48 e m).2
  refine ⟨fun rec => property_entry rec rows, ?_, covered,
    (covered_run_post firstUnchecked firstUnchecked_within root quiet completed).1.born⟩
  -- A tag-dependent answer locates its target before the first request at which the breakpoint fires.
  have tagged (target other : Stop)
      (ticks : ∀ tag, ((prefixRunWith (fun c s => firstUnchecked c s || other c s) target tag 48
        propertyRoot).runState EvalState.empty).2.tickCounter = tag) :
      ∃ e ∈ ((history (fun _ _ => false) 48 propertyRoot EvalState.empty).truncate
        (fun c s => firstUnchecked c s || other c s)).entries, target e.call e.state = true := by
    have distinct : (prefixRunWith (fun c s => firstUnchecked c s || other c s) target 0 48
        propertyRoot).runState EvalState.empty ≠
        (prefixRunWith (fun c s => firstUnchecked c s || other c s) target 1 48
          propertyRoot).runState EvalState.empty := by
      intro same
      have t := congrArg (fun r => r.2.tickCounter) same
      simp only [ticks 0, ticks 1] at t
      cases t
    obtain ⟨e, member, hit, _⟩ := prefix_target (fun c s => firstUnchecked c s || other c s)
      (fun c s h => firstUnchecked_within c s (by rw [Bool.or_eq_false_iff] at h; exact h.1))
      target 48 0 1 propertyRoot EvalState.empty root distinct
    exact ⟨e, member, hit⟩
  -- The property read lies strictly before the first second-count binder.
  obtain ⟨read₀, readMember, readHit⟩ := tagged readOfProperty countAfterProperty
    (fun tag => (property_tagged tag).1)
  obtain ⟨init₂, second, later, split₂, readBefore, secondFires, quiet₂⟩ := before_first readMember
    (read_passes readHit) (by
      obtain ⟨e, m, h⟩ := completed_hit countAfterProperty completed entered
      exact ⟨e, m, by rw [h, Bool.or_true]⟩)
  have secondMember : second ∈ (history (fun _ _ => false) 48 propertyRoot EvalState.empty).entries := by
    rw [split₂]
    exact List.mem_append_right _ List.mem_cons_self
  have secondHit : countAfterProperty second.call second.state = true := by
    rw [checked second secondMember, Bool.false_or] at secondFires
    exact secondFires
  -- The first count binder lies strictly before the first property read.
  obtain ⟨first, firstMember, firstHit⟩ := tagged countOfProperty readOfProperty
    (fun tag => (property_tagged tag).2)
  obtain ⟨init₁, read, rest₁, split₁, firstBefore, readFires, quiet₁⟩ := before_first firstMember
    (first_passes firstHit) ⟨read₀, by rw [split₂]; exact List.mem_append_left _ readBefore,
      by rw [readHit, Bool.or_true]⟩
  have readEntry : read ∈ (history (fun _ _ => false) 48 propertyRoot EvalState.empty).entries := by
    rw [split₁]
    exact List.mem_append_right _ List.mem_cons_self
  have readFirst : readOfProperty read.call read.state = true := by
    rw [checked read readEntry, Bool.false_or] at readFires
    exact readFires
  -- The first property read lies before the second binder: no read precedes it.
  have nested : ∃ between₂, init₂ = init₁ ++ read :: between₂ := by
    have same : init₂ ++ second :: later = init₁ ++ read :: rest₁ := split₂.symm.trans split₁
    rcases List.append_eq_append_iff.mp same with ⟨extra, longer, _⟩ | ⟨extra, shorter, tail⟩
    · have silent := quiet₁ read₀ (by rw [longer]; exact List.mem_append_left _ readBefore)
      rw [readHit, Bool.or_true] at silent
      cases silent
    · cases extra with
      | nil =>
        rw [List.append_nil] at shorter
        have silent := quiet₁ read₀ (shorter ▸ readBefore)
        rw [readHit, Bool.or_true] at silent
        cases silent
      | cons x more =>
        rw [List.cons_append, List.cons.injEq] at tail
        exact ⟨more, by rw [shorter, tail.1]⟩
  obtain ⟨between₂, shape₂⟩ := nested
  obtain ⟨before₁, between₁, shape₁⟩ := List.append_of_mem firstBefore
  refine ⟨before₁, first, between₁, read, between₂, second, later, by rw [split₂, shape₂, shape₁], ?_, ?_, ?_⟩
  · obtain ⟨md, args, ctx, env, ci, call, arity, items, need, source, size, cache⟩ := countOfProperty_spec firstHit
    exact ⟨md, args, ctx, env, ci, call, arity, items, need, source, size, cache,
      pre first (by rw [split₁]; exact List.mem_append_left _ firstBefore)⟩
  · obtain ⟨kind, owner, binding, alg, ctx, env, request, call, name, isRead, size, cache, evaluating⟩ :=
      readOfProperty_spec readFirst
    exact ⟨kind, owner, binding, alg, ctx, env, request, call, name, isRead, size, cache, evaluating,
      pre read readEntry⟩
  · obtain ⟨md, args, ctx, env, ci, call, arity, items, need, source, size, cache⟩ :=
      countAfterProperty_spec secondHit
    have contract := pre second secondMember
    refine ⟨md, args, ctx, env, ci, call, arity, items, need, source, size, cache, fun e m => ?_, contract,
      contract.1.born, fun k => probeFuel_evalUnbounded contract.1.born _ _ k⟩
    have silent := quiet₂ e (by rw [shape₂, shape₁]; exact m)
    rw [Bool.or_eq_false_iff] at silent
    exact silent.2

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_after_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_after_property

end KatLang.HeapInsertionPublicCount
