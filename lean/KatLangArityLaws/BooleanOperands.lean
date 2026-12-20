import Lean
import KatLangArityLaws.CanonicalValuesProduction
import KatLangArityLaws.RepeatedNameLaws

open KatLang KatLang.EvaluatorCore KatLang.CanonicalValues

/-!
# Q-54 (BOOL-02): the operands the evaluator hands to the truth view

`Result.asBool?` looks through a redundant one-item sequence: `Result.sequenceValue [Result.bool b]`
has the truth value `b` (`asBool_singleton_sequence`). Q-54 asks whether evaluation can hand it such a
value. This module and `BooleanOperandsProduction` answer for the Lean evaluator: no operand that
reaches the truth view in a public run is a one-item sequence, whatever program is run.

**THE OPERAND, NOT THE RESULT.** A canonical result says nothing about what an intermediate check was
handed. So the check itself is made a PARAMETER of the live evaluator step:

* `At.evalStep view rec` is `evalStep rec` with every evaluation of `Result.asBool? v` replaced by the
  computation `view v`. It is not written here: `abstractTruthView` COMPUTES it from the definitions of
  `lean/KatLang.lean`, one `At.X` for every definition `X` that `evalStep` reaches and that reads the
  truth view directly or through another definition. It fails when a read is left, when a read is not an
  evaluator step, and when a reader is not a definition. No evaluator rule is restated.
* `evalStep_live`: with the production reading `live v = pure (Result.asBool? v)` it IS `evalStep`,
  checked by the kernel by unfolding.
* `evalStep_at`: every body keeps the canonical-value contract of `CanonicalValues` for EVERY `view` that
  keeps it on canonical operands ONLY (`ViewC`). Such a `view` may do anything on any other operand: stop
  the run, write the state, fail. `BooleanOperandsProduction` chooses one that stops, so a body that
  handed over a non-canonical operand would break the contract.

The contract is that of ledger row E-25, and the bodies without a check keep it by `evalStep_canon`. The
bodies with one are run again here through the same procedure (`cs_tac`), now with the requirement that
each operand is canonical AT the check.

Not a claim about C#: `Result.AsBool` and its callers are tested, not proved.
-/

namespace KatLang.BooleanOperands

/-! ## 1. The truth view on a canonical value -/

/-- **A CANONICAL VALUE WITH A TRUTH VALUE IS THAT BOOLEAN.** The redundant-singleton clause of
    `Result.asBool?` never answers for a value `Result.normalize` leaves unchanged. -/
theorem asBool_of_canonical {v : Result} (h : v.normalize = v) {b : Bool}
    (hb : Result.asBool? v = some b) : v = Result.bool b := by
  cases v with
  | bool c => simp only [Result.asBool?, Option.some.injEq] at hb; rw [hb]
  | sequenceValue rs => simp only [Result.asBool?, h] at hb; cases hb
  | _ => simp [Result.asBool?] at hb

/-! ## 2. The evaluator step with its truth view as a parameter -/

/-- A reading of the truth view as a step of the evaluator: what a check does with its operand. -/
abbrev View := Result → EvalM (Option Bool)

/-- The production reading. -/
def live : View := fun v => pure (Result.asBool? v)

section Abstraction
open Lean Meta

/-- The name of the abstracted copy of a definition of the model. -/
def atName (n : Name) : Name := `KatLang.BooleanOperands.At ++ n.replacePrefix `KatLang .anonymous

/-- The constants reachable from `root` that read the truth view, directly or through another constant,
    each after the ones it uses. The search does not enter `stop`. Theorems are not entered: a proof
    computes nothing. -/
partial def truthViewReaders (root : Name) (stop : Name := .anonymous) : MetaM (Array Name) := do
  let env ← getEnv
  let rec visit (n : Name) (st : NameMap Bool × Array Name) : MetaM (Bool × NameMap Bool × Array Name) := do
    if n == ``Result.asBool? then return (true, st)
    if n == stop then return (false, st)
    if let some b := st.1.find? n then return (b, st)
    let entered := (st.1.insert n false, st.2)
    let some info := env.find? n | return (false, entered)
    if info matches .thmInfo _ then return (false, entered)
    let some value := info.value? (allowOpaque := true) | return (false, entered)
    let mut st := entered
    let mut reads := false
    for c in value.getUsedConstants do
      let (b, st') ← visit c st
      st := st'
      reads := reads || b
    if reads then return (true, st.1.insert n true, st.2.push n) else return (false, st)
  return (← visit root ({}, #[])).2.2

/-- The constants of `readers` that mention the truth view themselves. -/
def directReaders (readers : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  return readers.filter fun n =>
    ((env.find? n).bind (·.value? (allowOpaque := true))).any (·.getUsedConstants.contains ``Result.asBool?)

/-- Adds `At.X` for every `X` of `readers`: `X` with a first parameter `view`, every other reader
    replaced by its copy at `view`, and every `match Result.asBool? v with …` of an evaluator computation
    replaced by `view v >>= fun checked => match checked with …`. -/
def abstractTruthView (readers : Array Name) : MetaM Unit := do
  for n in readers do
    let some (.defnInfo d) := (← getEnv).find? n | throwError "`{n}` reads the truth view and is no definition"
    unless d.levelParams.isEmpty do throwError "`{n}` is universe polymorphic"
    let (type, value) ← withLocalDeclD `view (mkConst ``View) fun view => do
      let value := d.value.replace fun
        | .const c _ => if readers.contains c then some (mkApp (mkConst (atName c)) view) else none
        | _ => none
      let value ← if !value.getUsedConstants.contains ``Result.asBool? then pure value else
        Meta.transform value (post := fun e => do
          let some app ← matchMatcherApp? e | return .done e
          unless app.discrs.any (·.isAppOfArity ``Result.asBool? 1) do return .done e
          unless app.discrs.size == 1 do throwError "`{n}`: a check among several discriminants"
          let result ← whnfR (← inferType e)
          unless result.isAppOfArity ``EvalM 1 do throwError "`{n}`: a check outside the evaluator monad"
          let next ← withLocalDeclD `checked (mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)) fun o =>
            mkLambdaFVars #[o] { app with discrs := #[o] }.toExpr
          return .done (← mkAppOptM ``Bind.bind
            #[mkConst ``EvalM, none, none, result.appArg!, some (mkApp view app.discrs[0]!.appArg!), some next]))
      return (← mkForallFVars #[view] d.type, ← mkLambdaFVars #[view] value)
    if value.getUsedConstants.any fun c => c == ``Result.asBool? || readers.contains c then
      throwError "`{n}` still reads the truth view"
    addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe (atName n) [] type value
      (.regular (getMaxHeight (← getEnv) value + 1)))

end Abstraction

run_meta abstractTruthView (← truthViewReaders ``evalStep)

open Lean Elab Tactic Meta in
/-- Closes an equation by reflexivity and leaves the whole check to the kernel. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl lhs)
  return []

/-- **THE ABSTRACTED STEP AT THE PRODUCTION READING IS THE EVALUATOR STEP**, for every recursive answer
    and every call. -/
theorem evalStep_live : At.evalStep live = evalStep := by kernel_rfl

/-! ## 3. Every body keeps its contract when the check is specified on canonical operands only -/

/-- The contract of a reading, required at CANONICAL operands only: it keeps the state invariant. -/
structure ViewC (view : View) : Prop where
  check : ∀ v, canon v → CSound (view v) (fun o => canon o)

theorem ViewC.app {view : View} (h : ViewC view) {v : Result} (hv : canon v) :
    CSound (view v) (fun o => canon o) := h.check v hv

attribute [cs_spec] ViewC.app

theorem live_viewC : ViewC live := ⟨fun _ _ => CSound.pure _ (canon_trivial _)⟩

section Contract
variable {view : View}

theorem flag_at (hview : ViewC view) {v : Result} (hv : canon v) :
    CSound (At.WhileRound.flag view v) (fun b => canon b) := by
  delta At.WhileRound.flag; cs_tac

theorem requireBooleanOperand_at (hview : ViewC view) {op : BinaryOp} {side : String} {v : Result}
    (hv : canon v) : CSound (At.requireBooleanOperand view op side v) (fun b => canon b) := by
  delta At.requireBooleanOperand; cs_tac

attribute [cs_spec] flag_at requireBooleanOperand_at

theorem filterLoop_cons (rec : EvalRec) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) (index : Nat)
    (item : CountedResult) (rest : List CountedResult) :
    ∃ message, At.EvalBody.evalFilterCounted.filterLoop view rec predicateAlg ctx env index (item :: rest) = (do
      match <- evalAttempt (withCtx message (rec.evalSequenceCallbackCall predicateAlg item ctx env "filter predicate")) with
      | .error err => .error err
      | .ok pr =>
        match ← view pr with
        | some true => do
            let kept <- At.EvalBody.evalFilterCounted.filterLoop view rec predicateAlg ctx env (index + 1) rest
            pure (item.fst :: kept)
        | some false => At.EvalBody.evalFilterCounted.filterLoop view rec predicateAlg ctx env (index + 1) rest
        | none => .error (Error.typeMismatch (booleanRequiredMessage "filter predicate result" pr))) :=
  ⟨_, rfl⟩

section Bodies
variable {rec : EvalRec} (hview : ViewC view) (hrec : RecCanon rec)
include hview hrec

theorem filterLoop_at {predicateAlg : Algorithm} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (items : List CountedResult) {index : Nat}, canon items →
      CSound (At.EvalBody.evalFilterCounted.filterLoop view rec predicateAlg ctx env index items)
        (fun xs => canon xs) := by
  intro items
  induction items with
  | nil => intro index _; exact CSound.pure _ canon_nil
  | cons i rest ih =>
    intro index hitems
    obtain ⟨message, h⟩ := filterLoop_cons (view := view) rec predicateAlg ctx env index i rest
    rw [h]; cs_tac

attribute [cs_spec] filterLoop_at

/-- A builtin `while` step: the flag is the last slot of the step's one result row. -/
theorem runNeedWhileRound_at (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced)
    (name : String) (hpre : CallPreC (.runNeedWhileRound step ctx env cells name)) :
    CSound (At.EvalBody.runNeedWhileRound view rec step ctx env cells name)
      (CallPostC (.runNeedWhileRound step ctx env cells name)) := by
  delta At.EvalBody.runNeedWhileRound; cs_tac
  rename_i x hm; exact canon_mem hm (canon_viewTargetValues _ _)

/-- A `while` step body: the flag is the last slot of the discovered row. -/
theorem whileVerdictSlots_at (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.whileVerdictSlots a ctx env)) :
    CSound (At.EvalBody.whileVerdictSlots view rec a ctx env) (CallPostC (.whileVerdictSlots a ctx env)) := by
  delta At.EvalBody.whileVerdictSlots; cs_tac

/-- `filter`'s predicate result. -/
theorem evalFilterCounted_at (start : Nat) (items : List CountedResult) (predicateAlg : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) (hpre : CallPreC (.evalFilterCounted start items predicateAlg ctx env)) :
    CSound (At.EvalBody.evalFilterCounted view rec start items predicateAlg ctx env)
      (CallPostC (.evalFilterCounted start items predicateAlg ctx env)) := by
  delta At.EvalBody.evalFilterCounted; cs_tac

set_option maxHeartbeats 4000000 in
/-- The condition of if. -/
theorem applyBuiltinCounted_at (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.applyBuiltinCounted b args ctx env)) :
    CSound (At.EvalBody.applyBuiltinCounted view rec b args ctx env)
      (CallPostC (.applyBuiltinCounted b args ctx env)) := by
  delta At.EvalBody.applyBuiltinCounted; cs_tac

/-- `not`'s operand. -/
theorem evalUnaryCounted_at (op : UnaryOp) (operand : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalUnaryCounted op operand ctx env)) :
    CSound (At.EvalBody.evalUnaryCounted view rec op operand ctx env)
      (CallPostC (.evalUnaryCounted op operand ctx env)) := by
  delta At.EvalBody.evalUnaryCounted; cs_tac

/-- The operands `and`, `or` and `xor` check. -/
theorem evalBinaryCounted_at (op : BinaryOp) (a b : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalBinaryCounted op a b ctx env)) :
    CSound (At.EvalBody.evalBinaryCounted view rec op a b ctx env)
      (CallPostC (.evalBinaryCounted op a b ctx env)) := by
  delta At.EvalBody.evalBinaryCounted; cs_tac

/-- **EVERY BODY KEEPS THE CANONICAL-VALUE CONTRACT AT EVERY SUCH READING.** The reading is constrained at
    canonical operands only, so the proof establishes, at each check of each body, that its operand is
    canonical. A body without a check is the production body. -/
theorem evalStep_at : RecCanon (At.evalStep view rec) := by
  intro c hpre
  cases c
  case runNeedWhileRound => exact runNeedWhileRound_at hview hrec _ _ _ _ _ hpre
  case whileVerdictSlots => exact whileVerdictSlots_at hview hrec _ _ _ hpre
  case evalFilterCounted => exact evalFilterCounted_at hview hrec _ _ _ _ _ hpre
  case applyBuiltinCounted => exact applyBuiltinCounted_at hview hrec _ _ _ _ hpre
  case evalUnaryCounted => exact evalUnaryCounted_at hview hrec _ _ _ _ hpre
  case evalBinaryCounted => exact evalBinaryCounted_at hview hrec _ _ _ _ _ hpre
  all_goals exact evalStep_canon rec hrec _ hpre

end Bodies
end Contract

end KatLang.BooleanOperands
