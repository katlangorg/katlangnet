import KatLangArityLaws.CanonicalValuesBodies

open KatLang KatLang.EvaluatorCore

/-!
# Q-50 (VAL-03): the canonical-value guarantee over production and the public entry

**THE THEOREM** (`runResult_canonical`): for every expression `e` and every root-row input facts,

    runResult e rootRows = .ok v  →  v.normalize = v

with the corollaries `runResult_orphanFree` (no one-item sequence anywhere in the returned tree),
`runResult_sequence_length` (a returned sequence has zero or at least two items) and
`runResult_list_retained` (a returned list keeps its constructor and every element). No premise
remains: the entry state is `EvalState.empty`, which satisfies the state invariant (`cinv_empty`),
and the entry environment is empty.

**DURING EVALUATION** (`production_canonical`): EVERY production evaluator operation
`evalUnbounded c` — the operation every body calls for a recursive evaluation, a need-cell VALUE
demand included — keeps the state invariant `CInv` on every outcome and, from canonical value
inputs (`CallPreC c`), returns a canonical result (`CallPostC c`). The named instances below are
the observation points of the guarantee:

* a VALUE demand of a cell (`demandNeed_canonical`): what a parameter read, a captured argument, a
  collector, a lazy list position and a pending list's verdict obtain;
* a position read and a whole-value read (`forcePosition_canonical`, `materialize_canonical`);
* an expression's counted value and its plain value (`evalCounted_canonical`, `eval_canonical`);
* an explicit spread's supply (`evalSupplySpread_canonical`) and a formed argument supply
  (`formNeedSupply_canonical`: every Ready cell it allocates keeps `CInv`);
* the one binder at the production channels (`bindNeedPatterns_canonical`) and clause-family
  dispatch (`selectNeedFamilyBranch_canonical`);
* the run value (`evalRunValue_canonical`) and the public run from ANY `CInv` state
  (`public_canonical`), with the final state it leaves (`runResultWithState_canonical`).

DOMAIN AND PREMISES. Every theorem is about `lean/KatLang.lean`'s evaluator: `evalFuel` (premised
on completion at that fuel), `evalUnbounded` and the production operations (every outcome), and
`runResultM` / `runResultWithState` / `runResult` (the public entry). The only premises are `CInv`
of the ENTRY state and canonicity of the call's own value inputs; both are necessary
(`CanonicalValuesGuards`) and both hold at the public entry. `Result.sequenceValue [v]` is a term
of the model. Production code can pass that raw constructor to `Result.normalize`. The invariant
covers observable values and the value-bearing fields of the run state.

WHAT A HANDLE IS. `Result.deferred a` and `Result.pendingList cs` name need cells; `Result.normalize`
and `orphanFreeResult` leave them as they are. So `runResult_canonical` alone constrains the
materialized structure of the returned value; what a later read through a handle obtains is
covered by `runResultWithState_canonical` (the final state satisfies `CInv`: every completed cell
holds a canonical value) and `demandNeed_canonical` (every successful further demand from that state returns
one, as composed in `demand_after_run_orphanFree`). Not proved here: that the run value holds no handle at all (`Result.isLazy v = false`); see
the formal-correspondence ledger.

Not a claim about C#: the C# evaluator's shallow capture, lazy element reads and host-return
admission are tested, not proved (`docs/design/formal-correspondence-ledger.md`).
-/

namespace KatLang.CanonicalValues

/-! ## Every production operation -/

/-- **EVERY PRODUCTION EVALUATOR OPERATION KEEPS THE CANONICAL-VALUE CONTRACT**, on every
    outcome: from a `CInv` state and canonical value inputs it ends in a `CInv` state, and a
    success is canonical. -/
theorem production_canonical (c : EvalCall) (pc : CallPreC c) : CSound (evalUnbounded c) (CallPostC c) :=
  production_canon evalStep_canon c pc

/-- The production answer keeps the call contract (the `RecCanon` form). -/
theorem production_recCanon_all : RecCanon evalUnbounded := production_recCanon evalStep_canon

/-- Completed fuel runs of the core keep the call contract (premised on completion only). -/
theorem evalFuel_canonical (n : Nat) (c : EvalCall) (s : EvalState) (hc : Completes (evalFuel n c) s)
    (vs : CInv s) (pc : CallPreC c) :
    CInv ((evalFuel n c).runState s).2 ∧ ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPostC c x :=
  canon_transfer evalStep_canon n c s hc vs pc

attribute [cs_spec] production_canonical
attribute [cs_lemmas] production_recCanon_all

/-! ## Reachable states -/

/-- Closure of the empty state under production operations supplied with canonical value inputs.
    The operation and its inputs may be chosen independently at each step. -/
inductive Reachable : EvalState → Prop
  | empty : Reachable EvalState.empty
  | step {s : EvalState} (c : EvalCall) : Reachable s → CallPreC c →
      Reachable ((evalUnbounded c).runState s).2

/-- **EVERY REACHABLE STATE SATISFIES THE STATE INVARIANT**: the premise `CInv` of every theorem
    here is discharged for every state the production entry reaches. -/
theorem Reachable.cinv {s : EvalState} (h : Reachable s) : CInv s := by
  induction h with
  | empty => exact cinv_empty
  | step c _ pc ih => exact (production_canonical c pc _ ih).1

/-- **EVERY SUCCESSFUL OPERATION FROM A REACHABLE STATE RETURNS A CANONICAL RESULT.** -/
theorem Reachable.result {s : EvalState} (h : Reachable s) (c : EvalCall) (pc : CallPreC c)
    {x : c.Ret} (hx : ((evalUnbounded c).runState s).1 = .ok x) : CallPostC c x :=
  (production_canonical c pc s h.cinv).2 x hx

/-- **EVERY SUCCESSFUL DEMAND IN A REACHABLE STATE OBTAINS A CANONICAL VALUE**, whatever cell it
    reads — a deferred list position and a pending list's candidate included. -/
theorem Reachable.demand {s : EvalState} (h : Reachable s) (a : Nat) {r : CountedResult}
    (hr : ((demandNeedRecursive a).runState s).1 = .ok r) : r.1.normalize = r.1 :=
  (h.result (.demandNeedRecursive a) trivial hr).1

/-! ## The observation points -/

/-- The slots produced by a successful output evaluation supply the premise of the shallow
    combination law. The resulting capture agrees with normalizing that sequence of slots. -/
theorem combine_evaluated_slots {s : EvalState} (hs : CInv s) (a : Algorithm) (ctx : EvalCtx)
    {env : ValEnv} (he : canon env) {slots : List Result}
    (h : ((evalAlgOutputSlots a ctx env).runState s).1 = .ok slots) :
    combineOutputSlots slots = (Result.sequenceValue slots).normalize :=
  combineOutputSlots_eq_capture_of_canonical slots
    ((production_canonical (.evalAlgOutputSlots a ctx env) he s hs).2 slots h)

/-- A successful production spread-operand read supplies the canonical operand required by
    the shallow spread model, for any number of additional layers. -/
theorem shallow_spread_of_evaluated_operand {s : EvalState} (hs : CInv s) (e : Expr) (ctx : EvalCtx)
    {env : ValEnv} (he : canon env) {v : Result}
    (h : ((evalSequenceSpreadOperandValue e ctx env).runState s).1 = .ok v) (n : Nat) :
    shallowSpreadResultForLaw n v.spreadItems = spreadSupplyResult (reopenSpreadLayers n v.spreadItems) :=
  shallow_spread_agrees_on_canonical_operand
    ((production_canonical (.evalSequenceSpreadOperandValue e ctx env) he s hs).2 v h) n

/-- **A VALUE DEMAND RETURNS A CANONICAL VALUE** — the read of a parameter, a captured argument, a
    collector, a lazy list position or a verdict cell, from every `CInv` state. -/
theorem demandNeed_canonical (a : Nat) : CSound (demandNeedRecursive a) (fun r => canon r) :=
  production_canonical (.demandNeedRecursive a) trivial

/-- **A LIST POSITION READ** (`forcePosition`): a deferred item is its cell's VALUE; any other item
    is a value already. -/
theorem forcePosition_canonical {value : Result} (hv : canon value) :
    CSound (forcePosition demandNeedRecursive value) (fun r => canon r) :=
  forcePosition_canon demandNeed_canonical hv

/-- **A WHOLE-VALUE READ** (`materializeVia`): every position read and every pending list
    discovered, at every depth. -/
theorem materialize_canonical {value : Result} (hv : canon value) (visiting : List Nat) :
    CSound (materializeVia demandNeedRecursive value visiting) (fun r => canon r) := by
  have hd := demandNeed_canonical
  cs_tac

theorem evalCounted_canonical (e : Expr) (ctx : EvalCtx) {env : ValEnv} (he : canon env) :
    CSound (evalCounted e ctx env) (fun r => canon r) :=
  production_canonical (.evalCounted e ctx env) he

theorem eval_canonical (e : Expr) (ctx : EvalCtx) {env : ValEnv} (he : canon env) :
    CSound (eval e ctx env) (fun r => canon r) :=
  CSound.bind (evalCounted_canonical e ctx he) (fun _ hout => CSound.pure _ hout.1)

/-- **AN EXPLICIT SPREAD'S SUPPLY**: the items a computed spread slot contributes are canonical. -/
theorem evalSupplySpread_canonical (e : Expr) (ctx : EvalCtx) {env : ValEnv} (he : canon env) :
    CSound (evalSupplySpread e ctx env) (fun r => canon r) :=
  production_canonical (.evalSupplySpread e ctx env) he

/-- **A FORMED ARGUMENT SUPPLY**: every Ready cell supply formation allocates holds a canonical
    value (the state stays `CInv`). -/
theorem formNeedSupply_canonical (args : OutputBundle) (ctx : EvalCtx) {env : ValEnv} (he : canon env) :
    CSound (NeedSupply.form evalSupplySpread ctx env args) (fun r => canon r) :=
  form_canon (fun e ctx _ he => evalSupplySpread_canonical e ctx he) he

/-- **THE PRODUCTION BINDER** (`bindNeedPatterns` at `bindingChannels`): every Ready cell a
    structural pattern allocates for an opened item, and every collector it allocates, keeps
    `CInv` — on success, non-match and every error. -/
theorem bindNeedPatterns_canonical (patterns : List NeedPattern) (cells : List Nat) (family : Bool) :
    CSound (bindNeedPatterns bindingChannels patterns cells family) (fun r => canon r) :=
  bindPatterns_canon (capsC_rec production_recCanon_all)

/-- **CLAUSE-FAMILY DISPATCH**: the selected clause's activated body keeps a canonical value
    environment. -/
theorem selectNeedFamilyBranch_canonical (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx)
    {env : ValEnv} (he : canon env) (calleeName : String) :
    CSound (selectNeedFamilyBranch bindingChannels callee cells ctx env calleeName) (fun r => canon r) := by
  have hc : CapsC bindingChannels.capabilities := capsC_rec production_recCanon_all
  unfold selectNeedFamilyBranch NeedBinder.selectFamily needActivateBranch needBindingContext
    wireSelectedBranchBody
  cs_tac

/-- **THE RUN VALUE**: the public run's one root call — the root assembled, then its value
    materialized (issue #204). -/
theorem evalRunValue_canonical (e : Expr) (ctx : EvalCtx) {env : ValEnv} (he : canon env) :
    CSound (evalRunValue e ctx env) (fun r => canon r) :=
  production_canonical (.evalRunValue e ctx env) he

/-! ## The public entry -/

/-- The run-result boundary keeps the state and returns the value it accepts unchanged. -/
theorem exportRunValue_canon {value : Result} (hv : canon value) :
    CSound (exportRunValue value) (fun r => canon r) := by
  unfold exportRunValue requireCallRefFree; cs_tac

/-- A root with a missing input (Q-42) runs its earlier rows by one production call and returns
    no value: the state it leaves satisfies `CInv`. -/
theorem missingRootInputs_canon (wired : Algorithm) (rootRows : RootRowInputs) :
    CSound (missingRootInputsWith
      (fun root => EvalRec.evalAlgOutputCountedCore evalUnbounded root { callStack := [preludeAlg] } [])
      wired rootRows : EvalM Result) (fun r => canon r) := by
  unfold missingRootInputsWith; cs_tac

/-- **THE PUBLIC RUN KEEPS THE CANONICAL-VALUE INVARIANT**, from every `CInv` entry state: the
    final state satisfies `CInv` and a returned value is canonical — for every root-row input
    facts (Q-42). -/
theorem public_canonical (e : Expr) (rootRows : RootRowInputs) :
    CSound (runResultM e rootRows) (fun r => canon r) := by
  intro s hs
  rw [PublicRunBridge.runResultM_is_production, PublicRunBridge.runResultWith_split, EvalM.bind_runState]
  generalize (identifyPropertyExpr e).run' 0 = e'
  have hst := (ValidationFrame.validate_frame e' s).1
  rcases hv : (validateExplicitParamOutputInvariantExpr e').runState s with ⟨o, t⟩
  rw [hv] at hst; simp only at hst; subst hst
  have hroot : ∀ e'' : Expr,
      CSound (EvalRec.evalRunValue evalUnbounded e'' { callStack := [preludeAlg] } [] >>= exportRunValue)
        (fun r => canon r) := fun e'' =>
    CSound.bind (production_canonical (.evalRunValue e'' { callStack := [preludeAlg] } []) canon_nil)
      (fun v hv => exportRunValue_canon hv)
  cases o with
  | error err => exact ⟨hs, fun r h => by cases h⟩
  | ok u =>
    simp only
    unfold PublicRunBridge.rootRun
    cases e' with
    | algorithmExpr a =>
      dsimp only
      split
      · exact hroot _ _ hs
      · exact missingRootInputs_canon _ rootRows _ hs
    | _ => exact hroot _ _ hs

/-- **THE PUBLIC RUN, WITH ITS FINAL STATE.** A completed public run returns a canonical value AND
    leaves a state satisfying `CInv`: every completed cell — every position a handle in the value
    could name — holds a canonical value. -/
theorem runResultWithState_canonical {e : Expr} {rootRows : RootRowInputs} {v : Result} {t : EvalState}
    (h : runResultWithState e rootRows = .ok (v, t)) : v.normalize = v ∧ CInv t := by
  have hp := public_canonical e rootRows EvalState.empty cinv_empty
  unfold runResultWithState EvalM.run at h
  rcases hr : (runResultM e rootRows).runState EvalState.empty with ⟨o, t'⟩
  rw [hr] at hp h
  cases o with
  | error err => cases h
  | ok v' =>
    have hv : v' = v ∧ t' = t := by
      simp only [Except.map] at h
      injection h with h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨hp.2 v' rfl, hp.1⟩

/-- Any successful read of a cell from the actual final state of a public run returns an
    orphan-free value. This also applies when the address comes from a deferred position.
    The caller supplies neither a state invariant nor a canonical-value premise. -/
theorem demand_after_run_orphanFree {e : Expr} {rootRows : RootRowInputs} {v : Result} {t : EvalState}
    (h : runResultWithState e rootRows = .ok (v, t)) (a : Nat) {r : CountedResult}
    (hr : ((demandNeedRecursive a).runState t).1 = .ok r) : orphanFreeResult r.1 = true :=
  orphanFree_of_canon ((demandNeed_canonical a t (runResultWithState_canonical h).2).2 r hr).1

/-- **THE SEQUENCE GUARANTEE (Q-50, VAL-03).** Every value the public entry returns is canonical:
    normalization leaves it unchanged. -/
theorem runResult_canonical {e : Expr} {rootRows : RootRowInputs} {v : Result}
    (h : runResult e rootRows = .ok v) : v.normalize = v := by
  unfold runResult at h
  split at h
  · rename_i r t heq
    cases h
    exact (runResultWithState_canonical heq).1
  · cases h

/-- **NO ONE-ITEM SEQUENCE ANYWHERE IN THE RETURNED TREE** — at the top, inside a sequence, inside
    a list element, at every depth. -/
theorem runResult_orphanFree {e : Expr} {rootRows : RootRowInputs} {v : Result}
    (h : runResult e rootRows = .ok v) : orphanFreeResult v = true :=
  orphanFree_of_canon (runResult_canonical h)

/-- **A SEQUENCE WITH ONE ITEM IS THAT ITEM**: a returned sequence has zero or at least two
    items, each canonical. -/
theorem runResult_sequence_length {e : Expr} {rootRows : RootRowInputs} {xs : List Result}
    (h : runResult e rootRows = .ok (Result.sequenceValue xs)) :
    xs.length ≠ 1 ∧ ∀ x ∈ xs, x.normalize = x :=
  canon_seq_iff.1 (runResult_canonical h)

/-- **A LIST RETAINS ITS BOUNDARY AT EVERY LENGTH**: a returned list is canonical exactly through
    its elements — the list constructor and the element count are what the run returned, for
    zero, one or many elements — and normalizing it changes nothing. -/
theorem runResult_list_retained {e : Expr} {rootRows : RootRowInputs} {xs : List Result}
    (h : runResult e rootRows = .ok (Result.listValue xs)) :
    (Result.listValue xs).normalize = Result.listValue xs ∧
      ((Result.listValue xs).normalize = Result.listValue (xs.map Result.normalize)) ∧
      ∀ x ∈ xs, x.normalize = x :=
  ⟨runResult_canonical h, normalize_listValue xs, canon_list_items (runResult_canonical h)⟩

/-- The same guarantee for a host-built tree run without root-row facts (`runResult e`). -/
theorem runResult_canonical_default {e : Expr} {v : Result} (h : runResult e = .ok v) :
    v.normalize = v := runResult_canonical h

end KatLang.CanonicalValues
