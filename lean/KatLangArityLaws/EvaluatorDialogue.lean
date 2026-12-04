import Lean
import KatLang

/-!
# Ordered recursive requests of the fuel evaluator

A dialogue starts by returning an answer or by asking one recursive question at one entry state.
Its continuation receives that question's outcome and final state. The body witnesses below are
data built from the definitions of the production bodies. Each recursive oracle application
contributes one request. Bind, exception handlers and structural recursion compose the witnesses
in evaluation order. The constructed witness carries the requests as data.

`body_run` identifies this interpretation with `evalStep` for every recursive oracle.
Consequently both the ordinary interpreter and the breakpoint interpreter can run the same body
at every fuel. The proof-only history records their calls and states. The executable differential
continues to use its bounded, one-bit replay.

Interpretation is monotone in the recursive oracle (`Dialogue.run_approx`): over a lower oracle in
`EvalM.Approx` a dialogue's answer is THE incomplete outcome or exactly its answer over the upper
oracle. So every sequential computation is monotone, for every pair of oracles
(`Sequential.monotone`), and `EvaluatorCore.evalStep_monotone` is derived from `evalStep_sequential`
instead of from a second enumeration of the bodies. This module therefore precedes
`EvaluatorCore` and imports only the model. It also owns `without_info_trees`, which its
`dialogue` procedure and the downstream whole-body procedures use.

Interpretation also follows an eventually agreeing family of oracles (`Dialogue.run_eventually`):
if, on every request that `p` completes, `q m` gives exactly `p`'s answer from some index on, then
every run that completes over `p` is the run over `q m` from some index on, outcome and exit state.
The induction follows the executed path only, so the index is the largest of finitely many request
indices. Every sequential computation inherits this (`Sequential.eventually`). `EvaluatorCore`
instantiates it with the fuel iterates and the production evaluator (finite use,
`Sequential.fuel_eventually`, and `production_folds`).
-/

open KatLang
namespace KatLang.EvaluatorDialogue

open Lean Elab Tactic in
/-- Runs a tactic without recording info trees; the proof it builds is unchanged. The command-line
    driver keeps every command's info tree until the end of the module, and backtracking through
    `first` keeps the info nodes of the alternatives that failed, each pinning a
    metavariable-context snapshot. The downstream whole-body procedures (`pres_tac`, `disc_tac`,
    `link_tac`, `ht_tac`) try dozens of alternatives at every step of a large evaluator body, so
    recording them made `EvaluatorCacheLaws` alone commit about 13 GB, and the 16 GB CI runner ran
    out of memory building two such modules at once; unrecorded it stays under 3 GB. Only the
    editor's goal view inside the procedure is lost. -/
elab "without_info_trees " tac:tacticSeq : tactic => withEnableInfoTree false (evalTactic tac)

noncomputable section

abbrev Answer (α : Type) := Except Error α × EvalState

/-- A body may return, or ask for one recursive answer in a specified state. Its next
    request can depend on that answer. An incomplete answer has no continuation. -/
inductive Dialogue (α : Type) where
  | done (result : Answer α)
  | ask (call : EvalCall) (entry : EvalState) (next : Answer call.Ret → Dialogue α)

def Dialogue.run (rec : EvalRec) : Dialogue α → Answer α
  | .done r => r
  | .ask c s k =>
      let r := (rec c).runState s
      if r.1.isIncomplete then (.error .fuelExhausted, r.2) else (k r).run rec

def Dialogue.after (f : Answer α → Dialogue β) : Dialogue α → Dialogue β
  | .done r => f r
  | .ask c s k => .ask c s (fun r => (k r).after f)

theorem Dialogue.run_after {rec : EvalRec} (f : Answer α → Dialogue β)
    (strict : ∀ s, (f (.error .fuelExhausted, s)).run rec = (.error .fuelExhausted, s))
    (d : Dialogue α) : (d.after f).run rec = (f (d.run rec)).run rec := by
  induction d with
  | done => rfl
  | ask c s k ih =>
    simp only [after, run]
    split <;> first | exact (strict _).symm | apply ih

/-- An ordered request tree for each entry state, with a proof of its answer for every recursive oracle. -/
def Sequential (f : EvalRec → EvalM α) :=
  (s : EvalState) → {d : Dialogue α // ∀ rec, d.run rec = (f rec).runState s}

def seq_const (m : EvalM α) : Sequential (fun _ => m) :=
  fun s => ⟨.done (m.runState s), fun _ => rfl⟩

def seq_ask (c : EvalCall) : Sequential (fun rec => rec c) := by
  intro s
  refine ⟨.ask c s Dialogue.done, fun rec => ?_⟩
  simp only [Dialogue.run]
  split
  · next h => exact Prod.ext (Except.isIncomplete_eq_true h).symm rfl
  · rfl

/-- A handler for a completed ordinary answer; a recursive stop exits before the handler.
    This covers bind, error handling and state restoration with the same composition law. -/
def seq_after (m : EvalRec → EvalM α) (h : Sequential m)
    (k : Answer α → EvalRec → EvalM β) (hk : ∀ r, Sequential (k r))
    (f : EvalRec → EvalM β)
    (eqn : ∀ rec s, (f rec).runState s = (k ((m rec).runState s) rec).runState s)
    (strict : ∀ rec s t, (k (.error .fuelExhausted, t) rec).runState s = (.error .fuelExhausted, t)) :
    Sequential f := by
  intro s
  let d := fun r => (hk r s).1
  have hd := fun r => (hk r s).2
  let p := (h s).1
  have hp := (h s).2
  refine ⟨p.after d, fun rec => ?_⟩
  rw [Dialogue.run_after _ (fun t => (hd _ _).trans (strict rec s t)), hp, hd, eqn]

def saved (r : Answer α) : EvalM α := ⟨fun _ => r⟩
def atState (m : EvalM α) (t : EvalState) : EvalM α := ⟨fun _ => m.runState t⟩
def seq_atState (m : EvalRec → EvalM α) (h : Sequential m) (t : EvalState) :
    Sequential (fun rec => atState (m rec) t) := fun _ => h t

def seq_bind (m : EvalRec → EvalM α) (k : EvalRec → α → EvalM β)
    (hm : Sequential m) (hk : ∀ v, Sequential (fun rec => k rec v)) :
    Sequential (fun rec => m rec >>= k rec) := by
  let next : Answer α → EvalRec → EvalM β := fun r rec => match r with
    | (.error e, t) => saved (.error e, t)
    | (.ok v, t) => atState (k rec v) t
  apply seq_after m hm next
  · rintro ⟨(_|v),t⟩
    · exact seq_const _
    · exact seq_atState _ (hk v) t
  · intro rec s
    rw [EvalM.bind_runState]
    cases (m rec).runState s with | mk o t => cases o <;> rfl
  · intros; rfl

def seq_attempt (m : EvalRec → EvalM α) (hm : Sequential m) :
    Sequential (fun rec => evalAttempt (m rec)) := by
  let next : Answer α → EvalRec → EvalM (Except Error α) := fun r _ =>
    saved (if r.1.isIncomplete then (.error .fuelExhausted, r.2) else (.ok r.1, r.2))
  apply seq_after m hm next (fun _ => seq_const _)
  · intros; rfl
  · intros; rfl

def seq_catch (m : EvalRec → EvalM α) (h : EvalRec → Error → EvalM α)
    (hm : Sequential m) (hh : ∀ e, Sequential (fun rec => h rec e)) :
    Sequential (fun rec => tryCatchThe Error (m rec) (h rec)) := by
  let next : Answer α → EvalRec → EvalM α := fun r rec => match r with
    | (.error e, t) => if (Except.error e : Except Error Unit).isIncomplete then saved r else atState (h rec e) t
    | (.ok _, _) => saved r
  apply seq_after m hm next
  · rintro ⟨(_|v),t⟩
    · dsimp only [next]; split <;> first | exact seq_const _ | exact seq_atState _ (hh _) _
    · exact seq_const _
  · intro rec s
    change (match (m rec).runState s with
      | (.error e, t) => if (Except.error e : Except Error Unit).isIncomplete then (Except.error e,t) else (h rec e).runState t
      | (.ok v, t) => (.ok v, t)) = _
    cases (m rec).runState s with
    | mk o t => cases o with
                | error => dsimp only [next]; split <;> rfl
                | ok => rfl
  · intros; rfl

def seq_map (f : α → β) (m : EvalRec → EvalM α) (hm : Sequential m) :
    Sequential (fun rec => f <$> m rec) :=
  seq_bind m (fun _ x => pure (f x)) hm (fun _ => seq_const _)

def seq_ite (p : Prop) [Decidable p] (x y : EvalRec → EvalM α)
    (hx : p → Sequential x) (hy : ¬ p → Sequential y) :
    Sequential (fun r => if p then x r else y r) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h

def seq_dite (p : Prop) [Decidable p] (x : ∀ _ : p, EvalRec → EvalM α) (y : ∀ _ : ¬ p, EvalRec → EvalM α)
    (hx : ∀ h, Sequential (x h)) (hy : ∀ h, Sequential (y h)) :
    Sequential (fun r => if h : p then x h r else y h r) := by
  by_cases h : p
  · simp only [h, ↓reduceDIte]; exact hx h
  · simp only [h, ↓reduceDIte]; exact hy h

/-! ## Interpretation is monotone in the recursive oracle

Oracles are ordered pointwise by `EvalM.Approx`: at every entry state the lower answer is THE
incomplete outcome `(.error .fuelExhausted, {})` or equals the upper answer, outcome and final
state. Every oracle is admitted, including one that returns an incomplete outcome with a retained
state: `Dialogue.run` passes such an answer on with that exit state. -/

section Monotone
open Lean.Order

/-- **Interpretation of a dialogue is monotone in its recursive oracle.** Over a lower oracle the
    run is THE incomplete outcome or exactly the run over the upper oracle, outcome and exit state.
    At an `ask`, a canonical incomplete lower answer stops the lower run incomplete with the empty
    state; equal incomplete answers, canonical or not, stop both runs with the same exit state; and
    equal completed answers continue both runs with the same reply. -/
theorem Dialogue.run_approx {α : Type} {rec₁ rec₂ : EvalRec} (h : rec₁ ⊑ rec₂) (d : Dialogue α) :
    d.run rec₁ = (.error .fuelExhausted, {}) ∨ d.run rec₁ = d.run rec₂ := by
  induction d with
  | done => exact .inr rfl
  | ask c s k ih =>
    simp only [Dialogue.run]
    rcases h c s with hi | he
    · -- The lower answer is the canonical incomplete outcome.
      have hi' : (rec₁ c).runState s = (.error .fuelExhausted, {}) := hi
      left
      rw [hi']
      rfl
    · -- Equal answers: an incomplete one stops both runs in its own state, and a completed one
      -- continues both runs with the same reply.
      rw [he]
      split
      · exact .inr rfl
      · exact ih _

/-- **A sequential computation is monotone in its recursive oracle**, for every pair of oracles:
    at each entry state it is the run of one dialogue (`Dialogue.run_approx`). -/
theorem Sequential.monotone {α : Type} {f : EvalRec → EvalM α} (hf : Sequential f) :
    Lean.Order.monotone f := by
  intro rec₁ rec₂ h s
  have hrun := Dialogue.run_approx h (hf s).1
  rw [(hf s).2 rec₁, (hf s).2 rec₂] at hrun
  exact hrun

/-- info: 'KatLang.EvaluatorDialogue.Dialogue.run_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dialogue.run_approx

/-- info: 'KatLang.EvaluatorDialogue.Sequential.monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.monotone

end Monotone

/-! ## Interpretation follows an eventually agreeing family of oracles

A family `q : Nat → EvalRec` EVENTUALLY AGREES with an oracle `p` on a request when, from some index
on, it gives exactly `p`'s outcome and exit state for it. If it does so on every request that `p`
completes, every dialogue that completes over `p` gives the same outcome and exit state over
`q m` for all sufficiently large `m`. The proof uses index zero at a leaf. At an `ask`, it takes
the maximum of the request's index and the index for the continuation selected by `p`'s answer.
An ordinary error is a completed answer, and both runs pass it with its
exit state to the same continuation. A run that stops at an incomplete answer of `p`, canonical or
not, is outside the premise, as is a terminal incomplete `done`. Nothing is assumed about an order
on the family or about a bound shared by requests or entry states. -/

/-- **Interpretation follows an eventually agreeing family of oracles.** If `q m` gives exactly
    `p`'s answer from some index on, for every request `p` completes, then every run that completes
    over `p` is exactly the run over `q m` from some index on, outcome and exit state. -/
theorem Dialogue.run_eventually {α : Type} (q : Nat → EvalRec) (p : EvalRec)
    (hq : ∀ (c : EvalCall) (s : EvalState), ((p c).runState s).1 ≠ .error .fuelExhausted →
      ∃ n, ∀ m ≥ n, (q m c).runState s = (p c).runState s)
    (d : Dialogue α) (hc : (d.run p).1 ≠ .error .fuelExhausted) :
    ∃ n, ∀ m ≥ n, d.run (q m) = d.run p := by
  induction d with
  | done => exact ⟨0, fun _ _ => rfl⟩
  | ask c s k ih =>
    simp only [Dialogue.run] at hc ⊢
    by_cases stop : ((p c).runState s).1.isIncomplete = true
    · -- An incomplete answer of `p` stops the run over `p` incomplete: excluded by `hc`.
      simp [stop] at hc
    · -- A completed answer, success or ordinary error: from the request's index on, the run over
      -- `q m` receives it, exit state included, and continues where the run over `p` does.
      simp [stop] at hc
      have complete : ((p c).runState s).1 ≠ .error .fuelExhausted := by
        intro h
        apply stop
        rw [h]
        rfl
      obtain ⟨n, hn⟩ := hq c s complete
      obtain ⟨j, hj⟩ := ih ((p c).runState s) hc
      refine ⟨max n j, fun m hm => ?_⟩
      rw [hn m (Nat.le_trans (Nat.le_max_left n j) hm)]
      simpa [stop] using hj m (Nat.le_trans (Nat.le_max_right n j) hm)

/-- **A sequential computation follows an eventually agreeing family of oracles**: at each entry
    state it is the run of one dialogue, the same for every oracle (`Dialogue.run_eventually`). -/
theorem Sequential.eventually {α : Type} {f : EvalRec → EvalM α} (hf : Sequential f)
    (q : Nat → EvalRec) (p : EvalRec)
    (hq : ∀ (c : EvalCall) (s : EvalState), ((p c).runState s).1 ≠ .error .fuelExhausted →
      ∃ n, ∀ m ≥ n, (q m c).runState s = (p c).runState s)
    (s : EvalState) (hc : ((f p).runState s).1 ≠ .error .fuelExhausted) :
    ∃ n, ∀ m ≥ n, (f (q m)).runState s = (f p).runState s := by
  obtain ⟨n, hn⟩ := Dialogue.run_eventually q p hq (hf s).1 (by rw [(hf s).2 p]; exact hc)
  exact ⟨n, fun m hm => ((hf s).2 (q m)).symm.trans ((hn m hm).trans ((hf s).2 p))⟩

/-- info: 'KatLang.EvaluatorDialogue.Dialogue.run_eventually' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Dialogue.run_eventually

/-- info: 'KatLang.EvaluatorDialogue.Sequential.eventually' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.eventually

/-! ## Reading the actual bodies as dialogues -/

open Lean Meta Elab Tactic in
/-- Reduce one layer of a body, keeping the oracle abstract. A match can split only on
    an oracle-independent value. The bind and handler rules introduce its earlier reply. -/
elab "dialogue_step" : tactic => liftMetaTactic fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.isForall then return [(← g.intro1P).2]
  let_expr Sequential _ f := ty | throwError "expected Sequential"
  let f ← if f.headBeta.isLambda then pure f.headBeta else etaExpand f
  let e := f.bindingBody!.headBeta.consumeMData
  if !e.hasLooseBVars then return ← g.applyConst ``seq_const
  if e.getAppFn.isBVar then return ← g.applyConst ``seq_ask
  if let .letE _ _ v b _ := e then
    return [← g.replaceTargetDefEq (mkApp ty.appFn! (f.updateLambdaE! f.bindingDomain! (b.instantiate1 v)))]
  let n := e.getAppFn.constName?.getD .anonymous
  let lemmaName := `KatLang.EvaluatorDialogue.Proofs ++ n
  if (← getEnv).contains lemmaName then return ← g.applyConst lemmaName
  if n == ``Bind.bind then return ← g.applyConst ``seq_bind
  if n == ``Functor.map then return ← g.applyConst ``seq_map
  if n == ``evalAttempt then return ← g.applyConst ``seq_attempt
  if n == ``tryCatchThe || n == ``MonadExceptOf.tryCatch then return ← g.applyConst ``seq_catch
  if n == ``ite then return ← g.applyConst ``seq_ite
  if n == ``dite then return ← g.applyConst ``seq_dite
  if (← isMatcherApp e) then return ← Split.splitMatch g e
  throwError "no dialogue rule for {n}"

open Lean Meta Elab Tactic in
elab "dialogue_unfold" : tactic => liftMetaTactic fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr Sequential _ f := ty | throwError "expected Sequential"
  let f := f.headBeta
  let e := f.bindingBody!.headBeta
  let some n := e.getAppFn.constName? | throwError "no head"
  if n == ``ite || n == ``dite || n == ``Bind.bind || n == ``Functor.map || (← isMatcherApp e) then throwError "combinator"
  if n == ``WellFounded.fix then throwError "recursive helper {n}"
  if let some (.recInfo _) := (← getEnv).find? n then throwError "recursor {n}"
  let some u ← withLocalDeclD `oracle f.bindingDomain! fun r => do
    let some val ← unfoldDefinition? (e.instantiate1 r) | return none
    if (val.find? (·.isConstOf n)).isSome then return none
    return some (← mkLambdaFVars #[r] val)
    | throwError "recursive helper {n}"
  return [← g.replaceTargetDefEq (mkApp ty.appFn! u)]

open Lean Meta Elab Tactic in
elab "dialogue_hyp" : tactic => liftMetaTactic fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let saved ← saveState
    let (args, _, expected) ← forallMetaTelescope (← instantiateMVars d.type)
    if ← withReducible (isDefEq ty expected) then
      if ← args.allM (fun x => return !(← instantiateMVars x).hasMVar) then
        g.assign (mkAppN d.toExpr args)
        return []
    restoreState saved
  throwError "no matching induction hypothesis"

set_option hygiene false in
macro "dialogue" : tactic =>
  `(tactic| without_info_trees
    repeat' (first
      | dialogue_step
      | dialogue_hyp
      | dsimp only [EvalRec.planRoute, EvalRec.bindingChannels, NeedChannels.capabilities, NeedChannels.shell]
      | dialogue_unfold))

def Proofs.KatLang.aliasStepNavigateWith (resolve : EvalRec → Algorithm → EvalCtx → EvalM (Option Algorithm))
    (hr : ∀ a c, Sequential (fun r => resolve r a c))
    (ctx : EvalCtx) (err : Error) (value : Algorithm) (last : Option ResolvedProperty)
    (name : String) (steps : List Ident) :
    Sequential (fun r => aliasStepNavigateWith (resolve r) ctx err value last name steps) := by
  induction steps generalizing value last name <;> unfold _root_.KatLang.aliasStepNavigateWith <;> dialogue

def Proofs.KatLang.NeedSupply.form (spread : EvalRec → NeedSupply.SpreadEval)
    (hs : ∀ e ctx v, Sequential (fun r => spread r e ctx v)) (ctx : EvalCtx) (v : ValEnv) (args : OutputBundle) :
    Sequential (fun r => NeedSupply.form (spread r) ctx v args) := by
  induction args <;> unfold _root_.KatLang.NeedSupply.form <;> dialogue

def Proofs.List.mapM.loop (f : EvalRec → α → EvalM β)
    (hf : ∀ a, Sequential (fun r => f r a)) (xs : List α) (acc : List β) :
    Sequential (fun r => List.mapM.loop (f r) xs acc) := by
  induction xs generalizing acc <;> unfold _root_.List.mapM.loop <;> dialogue

def Proofs.List.foldlM (f : EvalRec → β → α → EvalM β) (hf : ∀ b a, Sequential (fun r => f r b a)) (b : β) (xs : List α) :
    Sequential (fun r => List.foldlM (f r) b xs) := by
  induction xs generalizing b <;> unfold _root_.List.foldlM <;> dialogue

def Proofs.List.forM (xs : List α) (f : EvalRec → α → EvalM PUnit) (hf : ∀ a, Sequential (fun r => f r a)) :
    Sequential (fun r => List.forM xs (f r)) := by
  induction xs <;> unfold _root_.List.forM <;> dialogue

def Proofs.List.forIn'.loop
    (xs : List α) (f : EvalRec → (a : α) → a ∈ xs → β → EvalM (ForInStep β)) (hf : ∀ a h b, Sequential (fun r => f r a h b))
    (ys : List α) (b : β) (h : ∃ bs, bs ++ ys = xs) :
    Sequential (fun r => List.forIn'.loop xs (f r) ys b h) := by
  induction ys generalizing b with
  | nil => exact seq_const _
  | cons a rest ih =>
    unfold _root_.List.forIn'.loop
    apply seq_bind _ _ (hf a _ b)
    intro step
    cases step with
    | done => exact seq_const _
    | yield v => exact ih v _

def Proofs.KatLang.expectPreparedSequenceBuiltinSuffixArgAt (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (xs : List PreparedSequenceBuiltinSuffixArg) (i : Nat) (kind : SequenceBuiltinSuffixArgKind)
    (f : EvalRec → SequenceBuiltinSuffixArgDescriptor → PreparedSequenceBuiltinSuffixArg → EvalM α)
    (hf : ∀ d x, Sequential (fun r => f r d x)) :
    Sequential (fun r => expectPreparedSequenceBuiltinSuffixArgAt b ds xs i kind (f r)) := by
  unfold _root_.KatLang.expectPreparedSequenceBuiltinSuffixArgAt
  dialogue

def Proofs.KatLang.OutputRows.formLeftToRight (form : EvalRec → Expr → EvalM (List Result))
    (h : ∀ e, Sequential (fun r => form r e)) (rows : List Expr) :
    Sequential (fun r => OutputRows.formLeftToRight (form r) rows) := by
  induction rows <;> unfold _root_.KatLang.OutputRows.formLeftToRight <;> dialogue

def Proofs.KatLang.WhileRound.discover (form : EvalRec → Expr → EvalM (List Result))
    (h : ∀ e, Sequential (fun r => form r e)) (rows : List Expr) :
    Sequential (fun r => WhileRound.discover (form r) rows) := by
  induction rows <;> unfold _root_.KatLang.WhileRound.discover <;> dialogue

def Proofs.KatLang.LazyList.discover (demand : EvalRec → Nat → EvalM CountedResult)
    (hd : ∀ a, Sequential (fun r => demand r a))
    (visit : EvalRec → Nat → EvalM Result) (hv : ∀ a, Sequential (fun r => visit r a))
    (limit : Option Nat) (candidates : List (Nat × Nat)) :
    Sequential (fun r => LazyList.discover (demand r) (visit r) limit candidates) := by
  induction candidates generalizing limit <;> unfold _root_.KatLang.LazyList.discover <;> dialogue

def Proofs.KatLang.peelSpreadLayers (force : EvalRec → Result → EvalM Result)
    (hf : ∀ v, Sequential (fun r => force r v)) (layers : Nat) (value : Result) :
    Sequential (fun r => peelSpreadLayers (force r) layers value) := by
  induction layers generalizing value <;> unfold _root_.KatLang.peelSpreadLayers <;> dialogue

/-- Each selector demand and position read contributes its dialogue in the order of the loop. -/
def Proofs.KatLang.selectMany {α : Type}
    (demand : EvalRec → α → EvalM Result) (hd : ∀ a, Sequential (fun r => demand r a))
    (atIndex : EvalRec → Nat → EvalM Result) (ha : ∀ n, Sequential (fun r => atIndex r n)) (selectors : List α) :
    Sequential (fun r => selectMany (demand r) (atIndex r) selectors) := by
  induction selectors <;> unfold _root_.KatLang.selectMany <;> dialogue

def Proofs.KatLang.selectPositionsWith {α : Type}
    (demand : EvalRec → α → EvalM Result) (hd : ∀ a, Sequential (fun r => demand r a))
    (positionAt : EvalRec → Nat → EvalM (Option Result)) (hp : ∀ a, Sequential (fun r => positionAt r a))
    (read : EvalRec → Result → EvalM Result) (hr : ∀ v, Sequential (fun r => read r v)) (selectors : List α) :
    Sequential (fun r => selectPositionsWith (demand r) (positionAt r) (read r) selectors) := by
  unfold _root_.KatLang.selectPositionsWith
  dialogue

def Proofs.KatLang.selectViewWith {α : Type}
    (demand : EvalRec → α → EvalM Result) (hd : ∀ a, Sequential (fun r => demand r a))
    (cellsOf : EvalRec → EvalM (List NeedSupply.Sourced)) (hc : Sequential (fun r => cellsOf r))
    (demandCell : EvalRec → Nat → EvalM Result) (hdc : ∀ a, Sequential (fun r => demandCell r a)) (selectors : List α) :
    Sequential (fun r => selectViewWith (demand r) (cellsOf r) (demandCell r) selectors) := by
  unfold _root_.KatLang.selectViewWith
  dialogue

def Proofs.KatLang.EvalBody.evalOutputRowsPreparedCore.collect (rowCtx : EvalCtx) (env : ValEnv)
    (rows : List Expr) (acc : List Result) (emitted : Nat) :
    Sequential (fun r => EvalBody.evalOutputRowsPreparedCore.collect r rowCtx env rows acc emitted) := by
  induction rows generalizing acc emitted <;> unfold _root_.KatLang.EvalBody.evalOutputRowsPreparedCore.collect <;> dialogue

def Proofs.KatLang.EvalBody.evalExplicitSequenceValueRowSlots.collect (rowCtx : EvalCtx) (env : ValEnv)
    (rows : List Expr) (acc : List Result) :
    Sequential (fun r => EvalBody.evalExplicitSequenceValueRowSlots.collect r rowCtx env rows acc) := by
  induction rows generalizing acc <;> unfold _root_.KatLang.EvalBody.evalExplicitSequenceValueRowSlots.collect <;> dialogue

def Proofs.KatLang.EvalBody.evalListLiteralCounted.collect (ctx : EvalCtx) (env : ValEnv)
    (elements : List Expr) (acc : List Result) :
    Sequential (fun r => EvalBody.evalListLiteralCounted.collect r ctx env elements acc) := by
  induction elements generalizing acc <;> unfold _root_.KatLang.EvalBody.evalListLiteralCounted.collect <;> dialogue

def Proofs.KatLang.EvalBody.evalSequenceConstructCounted.loop (ctx : EvalCtx) (env : ValEnv)
    (leaves : List Expr) (items : List Result) :
    Sequential (fun r => EvalBody.evalSequenceConstructCounted.loop r ctx env leaves items) := by
  induction leaves generalizing items <;> unfold _root_.KatLang.EvalBody.evalSequenceConstructCounted.loop <;> dialogue

def Proofs.KatLang.EvalBody.bindSequenceBuiltinArguments.prepareControls (b : Builtin) (ctx : EvalCtx) (env : ValEnv)
    (descriptors : List SequenceBuiltinSuffixArgDescriptor) (items : List CallableCallItem) :
    Sequential (fun r => EvalBody.bindSequenceBuiltinArguments.prepareControls r b ctx env descriptors items) := by
  induction descriptors generalizing items <;> cases items <;> unfold _root_.KatLang.EvalBody.bindSequenceBuiltinArguments.prepareControls <;> dialogue

def Proofs.KatLang.EvalBody.evalFilterCounted.filterLoop (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (index : Nat) (items : List CountedResult) :
    Sequential (fun r => EvalBody.evalFilterCounted.filterLoop r predicateAlg ctx env index items) := by
  induction items generalizing index <;> unfold _root_.KatLang.EvalBody.evalFilterCounted.filterLoop <;> dialogue

def Proofs.KatLang.EvalBody.evalMapCounted.mapLoop (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (items : List CountedResult) :
    Sequential (fun r => EvalBody.evalMapCounted.mapLoop r transformAlg ctx env items) := by
  induction items <;> unfold _root_.KatLang.EvalBody.evalMapCounted.mapLoop <;> dialogue

def Proofs.KatLang.EvalBody.applyBuiltinCounted.repeatLoop (ctx : EvalCtx) (env : ValEnv)
    (step : ResolvedArgumentAlgorithm) (stepName : String) (remaining : Nat) (cells : List NeedSupply.Sourced) :
    Sequential (fun r => EvalBody.applyBuiltinCounted.repeatLoop r ctx env step stepName remaining cells) := by
  induction remaining generalizing cells <;> unfold _root_.KatLang.EvalBody.applyBuiltinCounted.repeatLoop <;> dialogue

def Proofs.KatLang.NeedBinder.checkAnchor (caps : EvalRec → NeedCapabilities EvalM)
    (hv : ∀ a, Sequential (fun r => (caps r).whole a)) (name : Ident)
    (anchor : CountedResult) (family : Bool) (cells : List Nat) :
    Sequential (fun r => NeedBinder.checkAnchor (caps r) name anchor family cells) := by
  induction cells <;> unfold _root_.KatLang.NeedBinder.checkAnchor <;> dialogue

def Proofs.KatLang.NeedBinder.bindSources (ps : List NeedPattern) (sources : List (NeedSource Nat))
    (repeated : List Ident) (current : NeedBindState) (family : Bool) :
    Sequential (fun r => _root_.KatLang.NeedBinder.bindSources r.bindingChannels.capabilities ps sources repeated current family) := by
  revert sources current
  refine NeedPattern.rec_1
    (motive_1 := fun p => ∀ address bound, Sequential (fun r => NeedBinder.bindOne r.bindingChannels.capabilities p address repeated bound family))
    (motive_2 := fun ps => ∀ sources current, Sequential (fun r => _root_.KatLang.NeedBinder.bindSources r.bindingChannels.capabilities ps sources repeated current family))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ps <;> intros <;> simp only [NeedBinder.bindOne, _root_.KatLang.NeedBinder.bindSources] <;>
    (try dsimp only [EvalRec.planRoute, EvalRec.bindingChannels, NeedChannels.capabilities, NeedChannels.shell] at *) <;> dialogue <;> solve_by_elim

def Proofs.KatLang.NeedBinder.chooseBranch (cells : List Nat) (name : String) (activate : CondBranch → NeedEnv → EvalM β)
    (branches : List CondBranch) :
    Sequential (fun r => NeedBinder.chooseBranch r.bindingChannels.capabilities cells name activate branches) := by
  induction branches <;> unfold _root_.KatLang.NeedBinder.chooseBranch <;> dialogue

/-! ## Sequentiality of the evaluator dispatcher -/
def Proofs.KatLang.EvalBody.retainedCellSlice? (fuel address : Nat) :
    Sequential (fun rec => EvalBody.retainedCellSlice? rec fuel address) := by
  induction fuel generalizing address <;> unfold _root_.KatLang.EvalBody.retainedCellSlice? <;> dialogue

set_option maxHeartbeats 4000000 in
/-- Every actual branch of the evaluator asks for recursive answers sequentially. -/
def evalStep_sequential (c : EvalCall) : Sequential (fun r => evalStep r c) := by
  cases c <;> dsimp only [evalStep] <;> dialogue

noncomputable def body (c : EvalCall) (s : EvalState) : Dialogue c.Ret :=
  (evalStep_sequential c s).1

theorem body_run (rec : EvalRec) (c : EvalCall) (s : EvalState) :
    (body c s).run rec = (evalStep rec c).runState s := (evalStep_sequential c s).2 rec

/-! ## The ordered trace
A positive-fuel entry carries its call, entry state and fuel. At fuel zero neither interpreter
enters a body or tests a predicate. A stopped history retains the first matching entry. -/

structure Entry where
  fuel : Nat
  call : EvalCall
  state : EvalState

abbrev Stop := EvalCall → EvalState → Bool

structure History (α : Type) where
  entries : List Entry
  answer : Answer α

def firstStop (stop : Stop) : List Entry → Option (List Entry)
  | [] => none
  | e :: es => if stop e.call e.state then some [e] else (firstStop stop es).map (e :: ·)

theorem firstStop_append (stop : Stop) (xs ys : List Entry) :
    firstStop stop (xs ++ ys) =
      (match firstStop stop xs with
       | some pre => some pre
       | none => (firstStop stop ys).map (xs ++ ·)) := by
  induction xs with
  | nil => simp [firstStop]
  | cons e xs ih =>
    simp only [List.cons_append, firstStop]
    cases stop e.call e.state <;> simp only [Bool.false_eq_true, ↓reduceIte, ih]
    cases firstStop stop xs <;> cases firstStop stop ys <;> rfl

def History.truncate (h : History α) (stop : Stop) : History α :=
  match firstStop stop h.entries with
  | none => h
  | some pre => ⟨pre, .error .fuelExhausted, {}⟩

/-- Concatenate a completed child's trace with the continuation chosen by its actual answer.
    Ordinary errors are available to the body's handler. An incomplete child exits immediately. -/
def History.continueWith (h : History α) (k : Answer α → History β) : History β :=
  if h.answer.1.isIncomplete then ⟨h.entries, .error .fuelExhausted, h.answer.2⟩
  else let next := k h.answer; ⟨h.entries ++ next.entries, next.answer⟩

theorem History.continueWith_truncate (h : History α) (k : Answer α → History β) (stop : Stop) :
    (h.truncate stop).continueWith (fun r => (k r).truncate stop) =
      (h.continueWith k).truncate stop := by
  cases h with | mk entries ans =>
    cases hc : firstStop stop entries with
    | some pre =>
      cases hi : ans.1.isIncomplete <;> simp [truncate, continueWith, firstStop_append, hc, hi] <;> simp [Except.isIncomplete]
    | none =>
      cases hi : ans.1.isIncomplete <;> simp [truncate, continueWith, firstStop_append, hc, hi]
      cases firstStop stop (k ans).entries <;> rfl

def Dialogue.walk (child : (c : EvalCall) → EvalState → History c.Ret) : Dialogue α → History α
  | .done r => ⟨[], r⟩
  | .ask c s k => (child c s).continueWith (fun r => (k r).walk child)

theorem Dialogue.walk_answer (d : Dialogue α) (rec : EvalRec)
    (child : (c : EvalCall) → EvalState → History c.Ret)
    (h : ∀ c s, (child c s).answer = (rec c).runState s) :
    (d.walk child).answer = d.run rec := by
  induction d with
  | done => rfl
  | ask c s k ih =>
    simp only [walk, History.continueWith, run, h]
    split <;> first | rfl | apply ih

theorem Dialogue.walk_truncate (d : Dialogue α) (child : (c : EvalCall) → EvalState → History c.Ret)
    (stop : Stop) :
    d.walk (fun c s => (child c s).truncate stop) = (d.walk child).truncate stop := by
  induction d with
  | done => rfl
  | ask c s k ih =>
    simp only [walk, ih]
    apply History.continueWith_truncate

def History.enter (e : Entry) (h : History α) : History α :=
  ⟨e :: h.entries, if h.answer.1.isIncomplete then (.error .fuelExhausted, {}) else h.answer⟩

theorem History.truncate_enter (e : Entry) (h : History α) (stop : Stop) :
    (h.enter e).truncate stop = if stop e.call e.state then ⟨[e], .error .fuelExhausted, {}⟩
      else (h.truncate stop).enter e := by
  unfold truncate enter
  cases hs : stop e.call e.state <;> simp only [firstStop, hs, Bool.false_eq_true, ↓reduceIte]
  cases firstStop stop h.entries <;> rfl

/-- Run the actual body dialogue over the lower-fuel interpreter. A breakpoint exits at entry,
    before any of the body's requests. With the constant-false predicate this logs the ordinary run. -/
noncomputable def history (stop : Stop) : (n : Nat) → (c : EvalCall) → EvalState → History c.Ret
  | 0, _, _ => ⟨[], .error .fuelExhausted, {}⟩
  | Nat.succ n, c, s =>
    let e : Entry := ⟨n + 1, c, s⟩
    if stop c s then ⟨[e], .error .fuelExhausted, {}⟩
    else ((body c s).walk (history stop n)).enter e

/-- Every entry before the first matching call, in order, and that call itself. -/
theorem history_prefix (stop : Stop) (n : Nat) (c : EvalCall) (s : EvalState) :
    history stop n c s = (history (fun _ _ => false) n c s).truncate stop := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    simp only [history, Bool.false_eq_true, ↓reduceIte, History.truncate_enter]
    cases hs : stop c s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    have eqChildren : history stop n = fun c s => (history (fun _ _ => false) n c s).truncate stop :=
      funext (fun c => funext (ih c))
    rw [eqChildren, Dialogue.walk_truncate]

end
end KatLang.EvaluatorDialogue
