import KatLangArityLaws.BooleanOperands
import KatLangArityLaws.HeapInsertionCellsBorn

open KatLang KatLang.EvaluatorCore KatLang.CanonicalValues KatLang.EvaluatorDialogue

/-!
# Q-54 (BOOL-02): every operand a public run checks is canonical

`BooleanOperands` makes the truth view a parameter of the live evaluator step. Here:

1. `Supplied rec c s v`: the body of the request `c` from `s` hands `v` to the truth view. It is a
   breakpoint: with the reading that answers as production does on every other value and stops at `v`, the
   body stops there, in whatever state the breakpoint chose.
2. `mem_checked_iff_supplied`: the breakpoint is exact. The body's checks form one ordered dialogue,
   whose answer along the production reading is the production answer (`checked_run`), and `v` is supplied
   exactly when it is one of the operands that dialogue checks (`checked`). A rejected operand and a check
   before a later failure are in that list. A skipped operand is not.
3. `supplied_canonical`: an operand supplied from a `CInv` state by a call with canonical value inputs is
   canonical, over every answer that keeps the contract: every fuel and production.
4. `public_operands_canonical`: every request of every public run at every fuel (`EvaluatorDialogue.history`,
   whose answer is the run at that fuel) is made from such a state with such inputs, so each of its operands
   is canonical, and one with a truth value is that Boolean. The
   program is any Lean `Expr` with any root-row input facts, so the elaborated form of every source program
   Lean models is an instance. No premise says that a tree came from source.
-/

namespace KatLang.BooleanOperands

/-! ## 1. The operands a request supplies -/

/-- The production reading, except that the operand `v` stops the run in the state `mark`. -/
def stopAt (v : Result) (mark : EvalState) : View := fun w =>
  if w == v then ⟨fun _ => (.error .fuelExhausted, mark)⟩ else live w

theorem stopAt_self (v : Result) (mark : EvalState) :
    stopAt v mark v = ⟨fun _ => (.error .fuelExhausted, mark)⟩ := by
  simp [stopAt]

theorem stopAt_other {v w : Result} (h : w ≠ v) (mark : EvalState) : stopAt v mark w = live w := by
  simp [stopAt, h]

/-- The computation `f` hands `v` to the truth view when it runs from `s`: a breakpoint there stops it, for
    every state the breakpoint leaves. -/
def SuppliedBy {α : Type} (f : View → EvalM α) (s : EvalState) (v : Result) : Prop :=
  ∀ mark, (f (stopAt v mark)).runState s = (.error .fuelExhausted, mark)

/-- **THE OPERAND `v` IS SUPPLIED TO THE TRUTH VIEW** by the body of the request `c` from `s`, over the
    recursive answer `rec`. -/
def Supplied (rec : EvalRec) (c : EvalCall) (s : EvalState) (v : Result) : Prop :=
  SuppliedBy (fun view => At.evalStep view rec c) s v

/-! ## 2. The breakpoint is exact

A body asks the truth view one question at a time, so its run is a dialogue of those questions. The
dialogue is derived by the procedure of `EvaluatorDialogue` from the abstracted step. A question is written
as the one call that carries a bare value. -/

def decode (r : CountedResult) : Option Bool := match r.1 with | .bool b => some b | _ => none
def encode : Option Bool → CountedResult | some b => (.bool b, 1) | none => (.sequenceValue [], 0)
theorem decode_encode (o : Option Bool) : decode (encode o) = o := by cases o <;> rfl

def asked (q : EvalRec) : View := fun v => decode <$> q (.invokeCallReferenceValue v)
def answering (view : View) : EvalRec
  | .invokeCallReferenceValue v => encode <$> view v
  | _ => .error .badArity

theorem asked_answering (view : View) : asked (answering view) = view := by
  funext v
  apply EvalM.ext
  intro s
  show (decode <$> encode <$> view v).runState s = _
  rw [KatLang.CallPlan.map_run, KatLang.CallPlan.map_run]
  rcases (view v).runState s with ⟨o, t⟩
  cases o with
  | error e => rfl
  | ok x => simp only [decode_encode]

macro "checks_dialogue" : tactic =>
  `(tactic| without_info_trees
    repeat' (first
      | dialogue_step
      | dialogue_hyp
      | dialogue_unfold))

macro "checks_dialogue_capabilities" : tactic =>
  `(tactic| without_info_trees
    repeat' (first
      | dialogue_step
      | dialogue_hyp
      | dsimp only [At.NeedChannels.capabilities]
      | dialogue_unfold))

noncomputable section

def _root_.KatLang.EvaluatorDialogue.Proofs.KatLang.BooleanOperands.asked (v : Result) :
    Sequential (fun q => asked q v) := seq_map _ _ (seq_ask _)

def _root_.KatLang.EvaluatorDialogue.Proofs.KatLang.BooleanOperands.At.LazyList.discover
    (demand : Nat → EvalM CountedResult) (visit : Nat → EvalM Result) (limit : Option Nat)
    (candidates : List (Nat × Nat)) :
    Sequential (fun q => At.LazyList.discover (asked q) demand visit limit candidates) := by
  induction candidates generalizing limit with
  | nil => exact seq_const _
  | cons c rest ih =>
    obtain ⟨cell, verdictCell⟩ := c
    simp only [discover_cons]
    checks_dialogue

def _root_.KatLang.EvaluatorDialogue.Proofs.KatLang.BooleanOperands.At.EvalBody.evalFilterCounted.filterLoop
    (rec : EvalRec) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) (index : Nat)
    (items : List CountedResult) :
    Sequential (fun q =>
      At.EvalBody.evalFilterCounted.filterLoop (asked q) rec predicateAlg ctx env index items) := by
  induction items generalizing index with
  | nil => exact seq_const _
  | cons i rest ih =>
    show Sequential (fun q => (do
      match <- evalAttempt (withCtx _ (rec.evalSequenceCallbackCall predicateAlg i ctx env "filter predicate")) with
      | .error err => .error err
      | .ok pr =>
        match ← asked q pr with
        | some true => do
            let kept <- At.EvalBody.evalFilterCounted.filterLoop (asked q) rec predicateAlg ctx env (index + 1) rest
            pure (i.fst :: kept)
        | some false => At.EvalBody.evalFilterCounted.filterLoop (asked q) rec predicateAlg ctx env (index + 1) rest
        | none => .error (Error.typeMismatch (booleanRequiredMessage "filter predicate result" pr))))
    checks_dialogue

private def bindSourcesChecks (channels : NeedChannels) (ps : List NeedPattern) (sources : List (NeedSource Nat))
    (repeated : List Ident) (current : NeedBindState) (family : Bool) :
    Sequential (fun q => NeedBinder.bindSources (At.NeedChannels.capabilities (asked q) channels) ps sources
      repeated current family) := by
  revert sources current
  refine NeedPattern.rec_1
    (motive_1 := fun p => ∀ address bound, Sequential (fun q =>
      NeedBinder.bindOne (At.NeedChannels.capabilities (asked q) channels) p address repeated bound family))
    (motive_2 := fun ps => ∀ sources current, Sequential (fun q =>
      NeedBinder.bindSources (At.NeedChannels.capabilities (asked q) channels) ps sources repeated current family))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ps <;> intros <;> simp only [NeedBinder.bindOne, NeedBinder.bindSources] <;>
    (try dsimp only [At.NeedChannels.capabilities] at *) <;> checks_dialogue_capabilities <;> solve_by_elim

private def chooseBranchChecks {β : Type} (channels : NeedChannels)
    (hb : ∀ ps sources repeated current family, Sequential (fun q =>
      NeedBinder.bindSources (At.NeedChannels.capabilities (asked q) channels) ps sources repeated current family))
    (cells : List Nat) (name : String) (activate : CondBranch → NeedEnv → EvalM β) (branches : List CondBranch) :
    Sequential (fun q =>
      NeedBinder.chooseBranch (At.NeedChannels.capabilities (asked q) channels) cells name activate branches) := by
  induction branches <;> unfold NeedBinder.chooseBranch <;> checks_dialogue

set_option maxHeartbeats 4000000 in
private def stepChecksOf (rec : EvalRec)
    (hb : ∀ channels ps sources repeated current family, Sequential (fun q =>
      NeedBinder.bindSources (At.NeedChannels.capabilities (asked q) channels) ps sources repeated current family))
    (hc : ∀ {β : Type} (channels : NeedChannels) (cells : List Nat) (name : String)
      (activate : CondBranch → NeedEnv → EvalM β) (branches : List CondBranch), Sequential (fun q =>
        NeedBinder.chooseBranch (At.NeedChannels.capabilities (asked q) channels) cells name activate branches))
    (c : EvalCall) : Sequential (fun q => At.evalStep (asked q) rec c) := by
  cases c <;> dsimp only [At.evalStep] <;> checks_dialogue

/-- The checks of the body of `c`, as one ordered dialogue. -/
def stepChecks (rec : EvalRec) (c : EvalCall) : Sequential (fun q => At.evalStep (asked q) rec c) :=
  stepChecksOf rec bindSourcesChecks (fun ch => chooseBranchChecks ch (bindSourcesChecks ch)) c

/-- The operand a question carries. -/
def operandOf : EvalCall → List Result
  | .invokeCallReferenceValue v => [v]
  | _ => []

/-- The operands a dialogue checks, in order, along the answers of the production reading. -/
def operandsOf {α : Type} : Dialogue α → List Result
  | .done _ => []
  | .ask c s k => operandOf c ++ operandsOf (k ((answering live c).runState s))

/-- **THE OPERANDS THE BODY OF `c` CHECKS FROM `s`**, in the order it checks them. -/
def checked (rec : EvalRec) (c : EvalCall) (s : EvalState) : List Result := operandsOf (stepChecks rec c s).1

theorem stepChecks_run (view : View) (rec : EvalRec) (c : EvalCall) (s : EvalState) :
    (stepChecks rec c s).1.run (answering view) = (At.evalStep view rec c).runState s := by
  have h := (stepChecks rec c s).2 (answering view)
  simp only [asked_answering] at h
  exact h

/-- Along the production reading the dialogue's answer is the production answer of the body. -/
theorem checked_run (rec : EvalRec) (c : EvalCall) (s : EvalState) :
    (stepChecks rec c s).1.run (answering live) = (evalStep rec c).runState s := by
  rw [stepChecks_run, evalStep_live]

private theorem question_cases (c : EvalCall) :
    (∃ w, c = .invokeCallReferenceValue w) ∨
      operandOf c = [] ∧ ∀ view, answering view c = .error .badArity := by
  cases c <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, fun _ => rfl⟩

private theorem answering_live_run (w : Result) (s : EvalState) :
    (answering live (.invokeCallReferenceValue w)).runState s = (.ok (encode (Result.asBool? w)), s) := rfl

/-- A state no canonical run leaves: a Ready cell holding a one-item sequence. -/
def uncanonicalState : EvalState :=
  { needs := #[{ suspension := .ready (.sequenceValue [.atom 7], 1) }] }

theorem uncanonicalState_not_cinv : ¬ CInv uncanonicalState := fun h =>
  canon_seq_length (h.cell (a := 0) rfl).1.1 rfl

/-- One answer does not end in every state a breakpoint can choose. -/
theorem not_every_mark {α : Type} (r : Answer α) : ¬ ∀ mark, r = (.error .fuelExhausted, mark) := fun h => by
  have heq : ({} : EvalState) = uncanonicalState :=
    (congrArg Prod.snd (h {})).symm.trans (congrArg Prod.snd (h uncanonicalState))
  exact uncanonicalState_not_cinv (heq ▸ cinv_default)

/-- A dialogue that does not check an operand where two readings differ has one answer for both. -/
theorem run_agrees {view : View} {α : Type} : ∀ d : Dialogue α,
    (∀ v ∈ operandsOf d, view v = live v) → d.run (answering view) = d.run (answering live)
  | .done _, _ => rfl
  | .ask c s k, h => by
    have heq : answering view c = answering live c := by
      rcases question_cases c with ⟨w, rfl⟩ | ⟨_, hc⟩
      · simp only [answering, h w (by simp [operandsOf, operandOf])]
      · rw [hc, hc]
    simp only [Dialogue.run, heq]
    split
    · rfl
    · exact run_agrees _ (fun v hv => h v (List.mem_append_right _ hv))

/-- A breakpoint at `v` stops a dialogue exactly when the dialogue checks `v`. -/
theorem mem_operandsOf_iff {α : Type} (v : Result) : ∀ d : Dialogue α,
    v ∈ operandsOf d ↔ ∀ mark, d.run (answering (stopAt v mark)) = (.error .fuelExhausted, mark)
  | .done r => ⟨fun h => (by cases h), fun h => absurd h (not_every_mark r)⟩
  | .ask c s k => by
    have ih := mem_operandsOf_iff v (k ((answering live c).runState s))
    by_cases hc : v ∈ operandOf c
    · refine ⟨fun _ mark => ?_, fun _ => List.mem_append_left _ hc⟩
      rcases question_cases c with ⟨w, rfl⟩ | ⟨hn, _⟩
      · obtain rfl : v = w := by simpa [operandOf] using hc
        have hstop : (answering (stopAt v mark) (.invokeCallReferenceValue v)).runState s =
            (.error .fuelExhausted, mark) := by
          show (encode <$> stopAt v mark v).runState s = _
          rw [stopAt_self]; rfl
        simp only [Dialogue.run, hstop]; rfl
      · rw [hn] at hc; cases hc
    · have heq : ∀ mark, answering (stopAt v mark) c = answering live c := fun mark => by
        rcases question_cases c with ⟨w, rfl⟩ | ⟨_, hc'⟩
        · have : w ≠ v := fun h => hc (by simp [operandOf, h])
          simp only [answering, stopAt_other this]
        · rw [hc', hc']
      have hdone : ((answering live c).runState s).1.isIncomplete = false := by
        rcases question_cases c with ⟨w, rfl⟩ | ⟨_, hc'⟩
        · rw [answering_live_run]; rfl
        · rw [hc']; rfl
      simp only [operandsOf, List.mem_append, hc, false_or, ih, Dialogue.run, heq, hdone, Bool.false_eq_true,
        ↓reduceIte]

/-- **THE BREAKPOINT IS EXACT**: an operand is supplied exactly when the body checks it. -/
theorem mem_checked_iff_supplied {rec : EvalRec} {c : EvalCall} {s : EvalState} {v : Result} :
    v ∈ checked rec c s ↔ Supplied rec c s v := by
  unfold Supplied SuppliedBy checked
  simp only [mem_operandsOf_iff, stepChecks_run]

/-- **THE SUPPLIED OPERANDS ARE ALL THE TRUTH VIEW DOES TO A BODY**: a reading that agrees with production on
    them gives the production outcome. -/
theorem run_of_agrees {view : View} {rec : EvalRec} {c : EvalCall} {s : EvalState}
    (h : ∀ v, Supplied rec c s v → view v = live v) :
    (At.evalStep view rec c).runState s = (evalStep rec c).runState s := by
  rw [← stepChecks_run, ← checked_run]
  exact run_agrees _ (fun v hv => h v (mem_checked_iff_supplied.mp hv))

/-! ## 3. A supplied operand is canonical -/

theorem stopAt_viewC {v : Result} (hv : ¬ canon v) (mark : EvalState) : ViewC (stopAt v mark) :=
  ⟨fun w hw => by rw [stopAt_other (fun h : w = v => hv (h ▸ hw))]; exact live_viewC.check w hw⟩

/-- **EVERY OPERAND SUPPLIED FROM A CANONICAL STATE IS CANONICAL.** Otherwise the breakpoint at it is a
    reading that keeps the contract on canonical operands (`stopAt_viewC`), so the body keeps the state
    invariant (`evalStep_at`), yet it ends in the state the breakpoint chose. -/
theorem supplied_canonical {rec : EvalRec} (hrec : RecCanon rec) {c : EvalCall} {s : EvalState} {v : Result}
    (hs : CInv s) (hc : CallPreC c) (h : Supplied rec c s v) : canon v := by
  refine Classical.byContradiction fun hv => uncanonicalState_not_cinv ?_
  have := (evalStep_at (stopAt_viewC hv uncanonicalState) hrec c hc s hs).1
  rwa [h] at this

/-- Every fuel keeps the contract: an incomplete run leaves the empty state. -/
theorem evalFuel_recCanon : ∀ n, RecCanon (evalFuel n)
  | 0 => fun _ _ _ _ => ⟨cinv_default, fun _ h => by cases h⟩
  | Nat.succ n => fun c hc s hs => by
    rw [evalFuel_succ]
    by_cases h : ((evalStep (evalFuel n) c).runState s).1 = .error .fuelExhausted
    · rw [normalize_of_incomplete _ s h]; exact ⟨cinv_default, fun _ h => by cases h⟩
    · rw [normalize_of_complete _ s h]; exact evalStep_canon _ (evalFuel_recCanon n) c hc s hs

/-- What Q-54 asks of one operand: it is canonical, and if it has a truth value it is that Boolean. -/
def BooleanOrRejected (v : Result) : Prop :=
  v.normalize = v ∧ ∀ b, Result.asBool? v = some b → v = Result.bool b

theorem booleanOrRejected {v : Result} (h : canon v) : BooleanOrRejected v :=
  ⟨h, fun _ hb => asBool_of_canonical h hb⟩

/-- From every state production reaches from the empty one, a request with canonical value inputs supplies
    canonical operands only, over the production answer. -/
theorem reachable_operands_canonical {s : EvalState} (hs : Reachable s) {c : EvalCall} (hc : CallPreC c)
    {v : Result} (h : Supplied evalUnbounded c s v) : BooleanOrRejected v :=
  booleanOrRejected (supplied_canonical production_recCanon_all hs.cinv hc h)

/-! ## 4. Every request of every public run -/

/-- The canonical-value contract as a request contract of `HeapInsertionCellsBorn`. -/
def canonicalContract : HeapInsertionCellsBorn.Contract where
  Pre c s := CInv s ∧ CallPreC c
  Post c _ r := CInv r.2 ∧ ∀ x, r.1 = .ok x → CallPostC c x

theorem canonicalContract_body : canonicalContract.Body := fun rec hrec c s _ hp =>
  evalStep_canon rec (fun c' hc' s' hs' => hrec c' s' ⟨hs', hc'⟩) c hp.2 s hp.1

/-- Every request a run makes, at every fuel, is made from a `CInv` state with canonical value inputs. -/
theorem history_canonical (n : Nat) {c : EvalCall} {s : EvalState} (hs : CInv s) (hc : CallPreC c) :
    ∀ e ∈ (history (fun _ _ => false) n c s).entries, CInv e.state ∧ CallPreC e.call :=
  (canonicalContract.history_entries canonicalContract_body
    (fun _ _ _ => ⟨uncanonicalState, fun h => uncanonicalState_not_cinv h.1⟩)
    (fun _ _ hp => ⟨hp.1, fun _ h => by cases h⟩) n c s ⟨hs, hc⟩).1

/-- The public wrapper refuses before its first request, or issues one request with canonical value inputs. -/
def PublicRoot (entry : EvalRec → EvalM Result) : Prop :=
  (∃ err : Error, ∀ rec s, (entry rec).runState s = (.error err, s)) ∨
    ∃ (c : EvalCall) (k : c.Ret → EvalM Result), CallPreC c ∧
      ∀ rec s, (entry rec).runState s = (rec c >>= k).runState s

private theorem missingRootInputs_root (wired : Algorithm) (rows : RootRowInputs) :
    PublicRoot (fun rec => missingRootInputsWith
      (fun a => EvalRec.evalAlgOutputCountedCore rec a { callStack := [preludeAlg] } []) wired rows) := by
  unfold missingRootInputsWith
  cases rootRowGate? wired rows with
  | none => exact .inl ⟨_, fun _ _ => rfl⟩
  | some pair =>
    obtain ⟨earlier, names⟩ := pair
    cases earlier with
    | nil => exact .inl ⟨_, fun _ _ => rfl⟩
    | cons row rest =>
      exact .inr ⟨.evalAlgOutputCountedCore (wired.withOutput (row :: rest)) { callStack := [preludeAlg] } [],
        fun _ => .error (.unresolvedImplicitParams names), canon_nil, fun _ _ => rfl⟩

theorem public_root (program : Expr) (rows : RootRowInputs) :
    PublicRoot (fun rec => PublicRunBridge.runResultWith rec program rows) := by
  unfold PublicRoot
  simp only [ValidationFrame.runResultWith_split_pure]
  generalize (identifyPropertyExpr program).run' 0 = prepared
  cases ValidationFrame.admitReceived program with
  | error v => exact .inl ⟨v.toError, fun _ _ => rfl⟩
  | ok admitted =>
    cases admitted
    have hrun (x : Expr) : PublicRoot (fun rec =>
        EvalRec.evalRunValue rec x { callStack := [preludeAlg] } [] >>= exportRunValue) :=
      .inr ⟨.evalRunValue x { callStack := [preludeAlg] } [], exportRunValue, canon_nil, fun _ _ => rfl⟩
    simp only [PublicRunBridge.rootRun]
    cases prepared with
    | algorithmExpr a =>
      dsimp only
      split
      · exact hrun _
      · exact missingRootInputs_root _ rows
    | _ => exact hrun _

/-- **Q-54. Every operand a public run hands to the truth view is canonical.** An operand with a truth
    value is that Boolean. For any program and any root-row input facts, the wrapper refuses before its
    first request or issues one root request from the empty state. A completed root, including an ordinary
    error, has a finite history with its exact answer, and that fuel gives the public outcome and state.
    Independently of completion, every entry at every fuel checks only canonical operands. Its body runs
    over `evalFuel (e.fuel - 1)`. The breakpoint property also holds over every other fuel and production. -/
theorem public_operands_canonical (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      (ProductionCompletes (evalUnbounded root) EvalState.empty → ∃ n,
        (history (fun _ _ => false) n root EvalState.empty).answer =
          (evalUnbounded root).runState EvalState.empty ∧
        (runResultM program rows).runState EvalState.empty = (evalFuel n root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        (∀ v ∈ checked (evalFuel (e.fuel - 1)) e.call e.state, BooleanOrRejected v) ∧
        ∀ v, ((∃ m, Supplied (evalFuel m) e.call e.state v) ∨ Supplied evalUnbounded e.call e.state v) →
          BooleanOrRejected v := by
  rcases public_root program rows with ⟨err, he⟩ | ⟨root, k, hc, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  · refine .inr ⟨root, k, fun rec => he rec _, ?_, fun n e hm => ?_⟩
    · intro hdone
      obtain ⟨n, hn, _⟩ := (production_completes_iff root EvalState.empty _).mp ⟨rfl, hdone⟩
      refine ⟨n, (BreakpointReplay.ordinary_history_answer n root _).trans hn, ?_⟩
      rw [PublicRunBridge.runResultM_is_production, he evalUnbounded, EvalM.bind_runState, EvalM.bind_runState, hn]
    obtain ⟨hs, hp⟩ := history_canonical n cinv_empty hc e hm
    have atFuel (m : Nat) {v : Result} (hv : Supplied (evalFuel m) e.call e.state v) : BooleanOrRejected v :=
      booleanOrRejected (supplied_canonical (evalFuel_recCanon m) hs hp hv)
    refine ⟨fun _ hv => atFuel _ (mem_checked_iff_supplied.mp hv), fun v hv => ?_⟩
    rcases hv with ⟨m, hv⟩ | hv
    · exact atFuel m hv
    · exact booleanOrRejected (supplied_canonical production_recCanon_all hs hp hv)

end

end KatLang.BooleanOperands
