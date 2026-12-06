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
    on exactly the singleton heap. The argument can itself fail or diverge. Public admission and
    the slot's syntactic form are the only premises. -/
theorem public_count_written (arg : Expr) (rows : RootRowInputs)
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
  rw [ValidationFrame.runResultWith_split_pure]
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
      aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go, validateExprTree, List.attach_cons]
    rfl
  have h := public_count_written (.num value) rows (by rw [identified]; exact admit)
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
  rw [ValidationFrame.runResultWith_split_pure, forward_identified]
  have admission : checkProgramAdmission forwardedPrepared = .ok () := by
    cbv
    simp [scanHostProvenanceExpr, aliasDeclarationViolation?, aliasDeclarationConflictExpr?,
      aliasOccurrencesExpr, aliasOccurrencesAlgorithm, aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go,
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
  rw [ValidationFrame.runResultWith_split_pure, pair_identified]
  have admission : checkProgramAdmission (preparedPair i j fails) = .ok () := by
    cases fails <;> cbv
    all_goals simp [scanHostProvenanceExpr, aliasDeclarationViolation?, aliasDeclarationConflictExpr?,
      aliasOccurrencesExpr, aliasOccurrencesAlgorithm, aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go,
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
/-- With two integer slots, the E-26 replay that stops at the first request outside the proved domain
    completes: no request of that run is outside `Covered`. -/
private theorem pair_covered (i j : Int) :
    ((openBreakAt firstUnchecked 48 (pairRoot i j false)).runState EvalState.empty).1.isIncomplete = false := by
  cbv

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
      contract. The failing fixture in `HeapInsertionCellsBornGuards` first leaves the proved domain
      inside the second binder, when its item demand asks for the CALLABLE projection after the VALUE error.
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
    exact covered_run_pre firstUnchecked firstUnchecked_within root (pair_covered i j)

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_pair_born' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_count_pair_born

end KatLang.HeapInsertionPublicCount
