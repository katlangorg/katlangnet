import KatLangArityLaws.HeapInsertionCellsBornBodies

/-!
# Birth at each request through the first uncovered body (ledger E-18.11)

The breakpoint includes the entry of the first uncovered request. Earlier completed children
return their actual answer. An incomplete child stops the dialogue before the continuation.
E-26 identifies this history with a prefix of the ordinary public run at the same fuel.
A collection builtin's call in that prefix reaches its binder in a born state
(`public_prefix_builtin_calls`). `prefix_pre` states the prefix for any breakpoint that passes only covered
requests, and `covered_run_pre` certifies every entry at every fuel of a run whose replay under such a
breakpoint completes. `coveredB` is a constructor-level test of the domain that the kernel evaluates cheaply.
-/

namespace KatLang.HeapInsertionCellsBorn

open EvaluatorCore EvaluatorDialogue

private noncomputable def prefixRec (stop : Stop) (n : Nat) : EvalRec := fun c =>
  ⟨fun s => let r := (history stop n c s).answer
            if r.1.isIncomplete then (.error .fuelExhausted, s) else r⟩

private theorem prefixRec_agrees (stop : Stop) (n : Nat) (c : EvalCall) (s : EvalState)
    (h : (history stop n c s).answer.1.isIncomplete = false) :
    (history stop n c s).answer = (prefixRec stop n c).runState s := by simp [prefixRec, h]

private theorem walk_complete (stop : Stop) (n : Nat) {α : Type} : ∀ d : Dialogue α,
    (d.walk (history stop n)).answer.1.isIncomplete = false →
    (d.walk (history stop n)).answer = d.run (prefixRec stop n)
  | .done _, _ => rfl
  | .ask c s k, h => by
    cases hi : (history stop n c s).answer.1.isIncomplete with
    | true => simp only [Dialogue.walk, History.continueWith, hi, ↓reduceIte] at h; contradiction
    | false =>
      simp only [Dialogue.walk, History.continueWith, hi, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [Dialogue.run, ← prefixRec_agrees stop n c s hi, hi, Bool.false_eq_true, ↓reduceIte]
      exact walk_complete stop n _ h

/-- The entry at which the breakpoint fires is included. Only earlier bodies need the
    preservation proof. An ordinary error may retain allocations and continue in its caller. -/
theorem Contract.prefix_entries (K : Contract) {domain : EvalCall → Prop} (hbody : K.BodyAt domain)
    (bad : ∀ c s, K.Pre c s → ∃ t, ¬ K.Post c s (.error .fuelExhausted, t))
    (stay : ∀ c s, K.Pre c s → K.Post c s (.error .fuelExhausted, s))
    (stop : Stop) (within : ∀ c s, stop c s = false → domain c) :
    ∀ n c s, K.Pre c s →
      (∀ e ∈ (history stop n c s).entries, K.Pre e.call e.state) ∧
      ((history stop n c s).answer.1.isIncomplete = false → K.Post c s (history stop n c s).answer) := by
  intro n
  induction n with
  | zero =>
    intro c s _
    exact ⟨(fun e h => nomatch h), (fun h => nomatch h)⟩
  | succ n ih =>
    intro c s hp
    cases hs : stop c s with
    | true => simp only [history, hs, ↓reduceIte, List.mem_singleton, forall_eq,
        Except.isIncomplete, Bool.true_eq_false, false_implies, and_true]; exact hp
    | false =>
      have hr : K.Rec (prefixRec stop n) := by
        intro q t hq
        cases hi : (history stop n q t).answer.1.isIncomplete with
        | true => simpa [prefixRec, hi] using stay q t hq
        | false => rw [← prefixRec_agrees stop n q t hi]; exact (ih q t hq).2 hi
      have hd := within c s hs
      simp only [history, hs, Bool.false_eq_true, ↓reduceIte, History.enter]
      constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hp
        · exact walk_entries (history stop n) (fun q t hq => (ih q t hq).1) (prefixRec_agrees stop n)
            (body c s) (K.asks hbody bad _ hr c s hd hp) e he
      · cases hw : ((body c s).walk (history stop n)).answer.1.isIncomplete with
        | true => simp [Except.isIncomplete]
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte]
          intro _
          rw [walk_complete stop n _ hw, body_run]
          exact hbody _ hr c s hd hp

/-- Decide the existing body proofs by inspecting the request. This lets the E-26 replay
    report a first uncovered request for concrete programs. -/
private def decideProven (c : EvalCall) : Decidable (Proven c) := by
  cases c <;> first | (apply isFalse; simp [Proven]; done) | (apply isTrue; simp [Proven]; done) | skip
  case evalSuppliedCallCounted _ a _ _ _ _ =>
    cases a <;> first | (apply isFalse; simp [Proven]; done) | (apply isTrue; simp [Proven]; done)
  case applyBuiltinCounted b args ctx env =>
    cases h : sequenceBuiltinMetadata? b <;> first | (apply isFalse; simp [Proven, h]; done) | (apply isTrue; simp [Proven, h]; done)

private def decideCollector : (ps : List NeedPattern) → Decidable (∃ name, ps = [.bind name true])
  | [.bind name true] => isTrue ⟨name, rfl⟩
  | [] | _ :: _ :: _ => isFalse (by rintro ⟨_, h⟩; cases h)
  | [.metaRef _] | [.literal _] | [.unpack _] | [.list _] | [.sequence _] | [.bind _ false] =>
    isFalse (by rintro ⟨_, h⟩; cases h)

private instance (ps : List NeedPattern) : Decidable (∃ name, ps = [.bind name true]) := decideCollector ps

private def decideZero (a : Algorithm) : Decidable (DirectZero a) := by
  cases a <;> first | exact isTrue True.intro | unfold DirectZero; infer_instance

private def decideUser (callee : Algorithm) : (cells : List NeedSupply.Sourced) → Decidable (SuppliedUser callee cells)
  | [] => isFalse (fun h => h.1 rfl)
  | _ :: _ => by
    unfold SuppliedUser
    cases callee <;> first | exact isTrue ⟨(fun h => nomatch h), True.intro⟩ | exact isFalse (fun h => h.2)

private def decideCovered (c : EvalCall) : Decidable (Covered c) := by
  unfold Covered
  refine @instDecidableOr _ _ (decideProven c) ?_
  cases c <;> first | exact isFalse (fun h => h) | exact isTrue True.intro | infer_instance | skip
  case evalSuppliedCallCounted origin callee cells ctx env name => exact decideUser callee cells
  case evalNeedUserSupply a cells ctx env => unfold PlainUserHead; infer_instance
  case evalCounted e ctx env => cases e <;> first | exact isTrue True.intro | exact isFalse (fun h => h)
  case evalZeroArgumentDemandOutputCounted a ctx env => exact decideZero a

/-- Stop at the first request whose body lacks a preservation proof. -/
def firstUncovered : Stop := fun c _ => !(@decide _ (decideCovered c))

theorem firstUncovered_eq_false (c : EvalCall) (s : EvalState) :
    firstUncovered c s = false ↔ Covered c := by
  unfold firstUncovered
  rw [Bool.not_eq_false']
  exact @decide_eq_true_iff _ (decideCovered c)

/-- A kernel-evaluable test for `Covered` (`coveredB_sound`). The supplied-call case inspects both the
    callee and its supply. The test omits `evalNeedUserSupply` and some user algorithms accepted by
    `DirectZero`. -/
def coveredB : EvalCall → Bool
  | .evalResolvedCallCounted .. | .evalUserCallCounted .. | .evalConditionalCallCounted .. |
    .evalListLiteralCounted .. | .evalRunValue .. | .evalAlgOutputCountedCore .. |
    .evalAlgOutputPreparedCore .. | .evalOutputRowsPreparedCore .. | .resolveAlg .. |
    .resolveCalleeAlg .. | .evalCallCountedExpr .. | .lookupLexicalProperty .. |
    .lookupLexicalValueProperty .. | .resolveAliasTarget .. | .resolveAliasStructure .. |
    .resolveAliasValueTarget .. | .needPlanNormalizeCallee .. | .evalUnaryCounted .. |
    .evalBinaryCounted .. | .evalComparisonCounted .. | .evalSuppliedAt .. |
    .demandSequenceBuiltinCallItemValue .. | .demandNeedRecursive .. | .bindSequenceBuiltinArguments .. |
    .resolveAliasChase .. | .aliasStepIsRuntime .. | .projectNeedCallable .. | .projectNeedWrittenAt .. |
    .projectNeedWritten .. | .projectParameterCallable .. | .projectNeedStructuralMember .. |
    .evalZeroArgPropertyAccessCounted .. => true
  | .evalSuppliedCallCounted _ callee cells .. =>
    match callee, cells with
    | .builtin _, _ | .alias .., _ | .mk .., _ :: _ => true
    | _, _ => false
  | .applyBuiltinCounted b .. => (sequenceBuiltinMetadata? b).isSome
  | .applyBuiltinCountedSequence b .. =>
    match b with
    | .countBuiltin => true
    | _ => false
  | .evalCounted e .. =>
    match e with
    | .index .. => false
    | _ => true
  | .evalZeroArgumentDemandOutputCounted a .. =>
    match a with
    | .alias .. | .conditional .. => true
    | other => other.parameterPatterns.isEmpty
  | _ => false

theorem coveredB_sound {c : EvalCall} (h : coveredB c = true) : Covered c := by
  cases c <;> first
    | (cases h; done)
    | (apply Or.inl; simp [Proven]; done)
    | exact .inr True.intro
    | skip
  case evalSuppliedCallCounted origin callee cells ctx env name =>
    cases callee <;> first
      | (apply Or.inl; simp [Proven]; done)
      | (cases cells <;> first | (cases h; done) | exact .inr ⟨(fun e => nomatch e), True.intro⟩)
  case applyBuiltinCounted b args ctx env =>
    cases found : sequenceBuiltinMetadata? b with
    | none => simp [coveredB, found] at h
    | some metadata => exact .inl (by simp [Proven, found])
  case applyBuiltinCountedSequence b metadata args ctx env =>
    cases b <;> first | (cases h; done) | exact .inr rfl
  case evalCounted e ctx env =>
    cases e <;> first | (cases h; done) | exact .inr True.intro
  case evalZeroArgumentDemandOutputCounted a ctx env =>
    cases a <;> first | exact .inr True.intro | exact .inr (.inl h)

/-- Stop at the first request the constructor-level test does not accept. Every earlier request is covered. -/
def firstUnchecked : Stop := fun c _ => !coveredB c

theorem firstUnchecked_within (c : EvalCall) (s : EvalState) (h : firstUnchecked c s = false) : Covered c :=
  coveredB_sound (by simpa [firstUnchecked] using h)

theorem firstUncovered_within (c : EvalCall) (s : EvalState) (h : firstUncovered c s = false) : Covered c :=
  (firstUncovered_eq_false c s).1 h

/-- From a request made inside the combined contract, every entry of the ordinary history through the first
    request at which `stop` fires is made inside it, for every `stop` that passes only covered requests. -/
theorem prefix_pre (stop : Stop) (within : ∀ c s, stop c s = false → Covered c) (n : Nat) (c : EvalCall)
    (s : EvalState) (hp : bornContract.Pre c s) :
    ∀ e ∈ ((history (fun _ _ => false) n c s).truncate stop).entries, bornContract.Pre e.call e.state := by
  rw [← history_prefix]
  exact (Contract.prefix_entries bornContract covered_keeps
    (fun c s _ => ⟨outsideInv, bornContract_refuses c s⟩)
    (fun _ _ hp => ⟨hp.1, Grows.refl _, fun _ h => nomatch h⟩) stop within n c s hp).1

private theorem firstStop_none {stop : Stop} : ∀ {es : List Entry}, (∀ e ∈ es, stop e.call e.state = false) →
    firstStop stop es = none
  | [], _ => rfl
  | e :: es, quiet => by
    simp only [firstStop, quiet e List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      firstStop_none (fun x m => quiet x (List.mem_cons_of_mem _ m)), Option.map_none]

/-- **A RUN WHOSE EVERY REQUEST IS COVERED IS CERTIFIED AT EVERY FUEL.** If the E-26 replay that stops at the
    first request outside the proved domain completes at one fuel, then at every evaluator fuel every request
    of the ordinary history is covered and made inside the combined contract: its entry state is reached, in
    particular every cell is born. The replay's completion is decidable for a concrete request. -/
theorem covered_run_pre (stop : Stop) (within : ∀ c s, stop c s = false → Covered c) {d : Nat} {c : EvalCall}
    {s : EvalState} (hp : bornContract.Pre c s)
    (quiet : ((BreakpointReplay.openBreakAt stop d c).runState s).1.isIncomplete = false) :
    ∀ n, ∀ e ∈ (history (fun _ _ => false) n c s).entries, Covered e.call ∧ bornContract.Pre e.call e.state := by
  intro n e member
  have covered := HeapInsertionProbeSettles.allFuel_quiet stop d c s quiet n
  refine ⟨within e.call e.state (covered e member), prefix_pre stop within n c s hp e ?_⟩
  unfold History.truncate
  rw [firstStop_none covered]
  exact member

/-- A completed ordinary run exits inside the contract, including after a memoized ordinary
    error, if one replay has established that all its request bodies are covered. -/
theorem covered_run_post (stop : Stop) (within : ∀ c s, stop c s = false → Covered c) {d n : Nat} {c : EvalCall}
    {s : EvalState} (hp : bornContract.Pre c s)
    (quiet : ((BreakpointReplay.openBreakAt stop d c).runState s).1.isIncomplete = false)
    (completed : ((evalFuel n c).runState s).1.isIncomplete = false) :
    bornContract.Post c s ((evalFuel n c).runState s) := by
  have post := (Contract.prefix_entries bornContract covered_keeps
    (fun c s _ => ⟨outsideInv, bornContract_refuses c s⟩)
    (fun _ _ hp => ⟨hp.1, Grows.refl _, fun _ h => nomatch h⟩) stop within n c s hp).2
  rw [history_prefix, History.truncate,
    firstStop_none (HeapInsertionProbeSettles.allFuel_quiet stop d c s quiet n)] at post
  simp only [BreakpointReplay.ordinary_history_answer] at post
  exact post completed

/-- Every ordinary public history has a certified prefix up to and including its first
    uncovered request. Every collection binder in this prefix is fuel-stable for all insertion
    lengths, even when the program later fails or exhausts evaluator fuel. Every collection binder and
    recursive VALUE demand is in `Covered`. A recursive request inside either body can end the prefix. -/
theorem public_prefix_probeFuel (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ ((history (fun _ _ => false) n root EvalState.empty).truncate firstUncovered).entries,
        bornContract.Pre e.call e.state ∧ EntryProbeFuel e := by
  rcases public_entry program rows with ⟨err, he⟩ | ⟨root, k, ⟨hv, hb⟩, _, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  · refine .inr ⟨root, k, fun rec => he rec _, fun n e hm => ?_⟩
    rw [← history_prefix] at hm
    have entry := Contract.prefix_entries bornContract covered_keeps
      (fun c s _ => ⟨outsideInv, bornContract_refuses c s⟩)
      (fun _ _ hp => ⟨hp.1, Grows.refl _, fun _ h => nomatch h⟩)
      firstUncovered (fun c s h => by simpa [firstUncovered] using h) n root EvalState.empty
      ⟨reached_empty, hv _, hb _⟩
    have pre := entry.1 e hm
    exact ⟨pre, entryProbeFuel_of_born pre.1.born⟩

/-- **EVERY COLLECTION-BUILTIN CALL OF THE CERTIFIED PREFIX REACHES A BORN BINDER STATE**, whichever builtin it
    is: the call's entry satisfies `builtin_call_binder_born`'s premises. Over arguments with no spread, the supply
    formation refuses for every evaluator answer, or it ends in a reached state `t` from which the dispatch
    continues to the binder (`evalSuppliedCallCounted_builtin`, `applyBuiltinCounted_sequence`,
    `applyBuiltinCountedSequence_binder`). The binder's arguments are valid in `t` and its probe there is
    fuel-stable for every insertion length. Only the count consumer is in the covered domain, so for another
    collection builtin the binder itself lies past the prefix's last entry. -/
theorem public_prefix_builtin_calls (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ ((history (fun _ _ => false) n root EvalState.empty).truncate firstUncovered).entries,
        ∀ b metadata args ctx env name origin, sequenceBuiltinMetadata? b = some metadata →
          e.call = .evalResolvedCallCounted (.builtin b) args ctx env name origin →
          (∀ a ∈ args, ∀ operand, a ≠ .sequenceSpread operand) →
          (∃ err t, ∀ rec, (evalStep rec (.evalResolvedCallCounted (.builtin b) args ctx env name origin)).runState
            e.state = (.error err, t)) ∨
          ∃ cells t, Reached t ∧
            (∀ rec, (evalStep rec (.evalResolvedCallCounted (.builtin b) args ctx env name origin)).runState e.state =
              (rec (.evalSuppliedCallCounted origin (.builtin b) cells ctx env name)).runState t) ∧
            AddressInvariant.CallPre
              (.bindSequenceBuiltinArguments b metadata (suppliedArguments cells) ctx env) t.needs ∧
            ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded b (suppliedArguments cells) k t := by
  rcases public_prefix_probeFuel program rows with h | ⟨root, k, hk, entries⟩
  · exact .inl h
  refine .inr ⟨root, k, hk, fun n e he b metadata args ctx env name origin hmeta call plain => ?_⟩
  have pre := (entries n e he).1
  rw [call] at pre
  rcases builtin_call_binder_born b metadata hmeta args ctx env name origin plain e.state pre.1 pre.2.1
      ⟨pre.2.2.2.1, pre.2.2.2.2.1⟩ with ⟨err, t, h⟩ | ⟨cells, t, ht, _, h, _, _, _, valid, probe⟩
  · exact .inl ⟨err, t, h⟩
  · exact .inr ⟨cells, t, ht, h, valid, probe⟩

end KatLang.HeapInsertionCellsBorn
