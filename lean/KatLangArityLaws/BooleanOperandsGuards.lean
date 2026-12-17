import KatLangArityLaws
import KatLangArityLaws.BooleanOperandsRoutes

open KatLang KatLang.EvaluatorCore KatLang.CanonicalValues KatLang.EvaluatorDialogue

/-!
# Q-54 (BOOL-02): inventory, controls and axioms

The inventory below is computed from the environment, so a new reader of the truth view changes it. The
controls show what the theorems exclude and that the breakpoint sees an operand no outcome shows.
-/

namespace KatLang.BooleanOperands.Guards

/-! ## 1. Where the truth view is read -/

/-- info: direct readers: [KatLang.EvalBody.applyBuiltinCounted,
 KatLang.EvalBody.evalFilterCounted.filterLoop._f,
 KatLang.EvalBody.evalUnaryCounted,
 KatLang.LazyList.verdict,
 KatLang.WhileRound.flag,
 KatLang.requireBooleanOperand] -/
#guard_msgs (whitespace := lax) in
run_meta do
  let direct ← directReaders (← truthViewReaders ``evalStep)
  Lean.logInfo m!"direct readers: {(direct.qsort (·.toString < ·.toString)).toList}"

/-- info: readers outside the step: [] -/
#guard_msgs (whitespace := lax) in
run_meta do
  let outside ← truthViewReaders ``runResultM (stop := ``evalStep)
  Lean.logInfo m!"readers outside the step: {outside.toList}"

/-! ## 2. Controls -/

/-- The value Q-54 asks about. -/
def wrapped (b : Bool) : Result := .sequenceValue [.bool b]

theorem wrapped_has_a_truth_value (b : Bool) : Result.asBool? (wrapped b) = some b :=
  asBool_singleton_sequence b

theorem wrapped_not_canonical (b : Bool) : ¬ canon (wrapped b) := fun h => canon_seq_length h rfl

/-- The wrapper is outside what the main theorem allows. -/
theorem wrapped_excluded (b : Bool) : ¬ BooleanOrRejected (wrapped b) := fun h => wrapped_not_canonical b h.1

def rootCtx : EvalCtx := { callStack := [preludeAlg] }

theorem eval_of_counted {rec : EvalRec} {e : Expr} {ctx : EvalCtx} {env : ValEnv} {s t : EvalState} {v : Result}
    {n : Nat} (h : (rec.evalCounted e ctx env).runState s = (.ok (v, n), t)) :
    (rec.eval e ctx env).runState s = (.ok v, t) := by
  unfold EvalRec.eval
  rw [EvalM.bind_runState, h]; rfl

theorem answered {α : Type} {m : EvalM α} {s : EvalState} {a : α} (h : (m.runState s).1 = .ok a) :
    m.runState s = (.ok a, (m.runState s).2) := Prod.ext h rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem injected_read (b : Bool) :
    ((evalUnbounded (.evalCounted (.param "x") rootCtx [("x", wrapped b)])).runState EvalState.empty).1 =
      .ok (wrapped b, 1) := by
  cases b <;> cbv

/-- **THE PREMISE ON VALUE INPUTS IS NEEDED, AND THE STATEMENT IS NOT VACUOUS.** From the empty state, `not x`
    over an environment that already holds the wrapper supplies it to the truth view. -/
theorem injected_environment_supplies_the_wrapper (b : Bool) :
    Supplied evalUnbounded (.evalUnaryCounted .not (.param "x") rootCtx [("x", wrapped b)]) EvalState.empty
      (wrapped b) :=
  not_operand.mpr ⟨_, eval_of_counted (answered (injected_read b))⟩

/-- That request is the one the contract excludes. -/
theorem injected_environment_excluded (b : Bool) :
    ¬ CallPreC (.evalUnaryCounted .not (.param "x") rootCtx [("x", wrapped b)]) := fun h =>
  wrapped_excluded b (booleanOrRejected
    (supplied_canonical production_recCanon_all cinv_empty h (injected_environment_supplies_the_wrapper b)))

/-- **A REJECTED OPERAND IS SUPPLIED**: `not ()`. -/
theorem rejected_operand_is_supplied {rec : EvalRec} {e : Expr} {ctx : EvalCtx} {env : ValEnv} {s t : EvalState}
    (h : (rec.eval e ctx env).runState s = (.ok (.sequenceValue []), t)) :
    Result.asBool? (.sequenceValue []) = none ∧
      Supplied rec (.evalUnaryCounted .not e ctx env) s (.sequenceValue []) :=
  ⟨by cbv, not_operand.mpr ⟨t, h⟩⟩

/-- **A CHECK BEFORE A LATER FAILURE IS COVERED**: the left operand of `and` is supplied whatever the right
    expression does. -/
theorem left_operand_is_supplied_before_any_failure {rec : EvalRec} {a b : Expr} {ctx : EvalCtx} {env : ValEnv}
    {s t : EvalState} {l : Result} (h : (rec.eval a ctx env).runState s = (.ok l, t)) :
    Supplied rec (.evalBinaryCounted .and a b ctx env) s l :=
  and_operand.mpr ⟨l, t, h, .inl rfl⟩

/-- **A SKIPPED OPERAND CREATES NO OBLIGATION**: after a left `false`, `and` supplies the left value only. -/
theorem skipped_operand_is_not_supplied {rec : EvalRec} {a b : Expr} {ctx : EvalCtx} {env : ValEnv}
    {s t : EvalState} {v : Result} (h : (rec.eval a ctx env).runState s = (.ok (.bool false), t)) :
    Supplied rec (.evalBinaryCounted .and a b ctx env) s v ↔ v = .bool false := by
  refine and_operand.trans ⟨?_, fun hv => ⟨_, t, h, .inl hv⟩⟩
  rintro ⟨l, t', hl, hv⟩
  obtain rfl : Result.bool false = l := by
    have := congrArg Prod.fst (h.symm.trans hl); cases this; rfl
  rcases hv with hv | ⟨x, hx, hd, _⟩
  · exact hv
  · cases hx; cases hd

/-- A body that wraps its operand before the check. -/
def wrappingNot (rec : EvalRec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (view : View) : EvalM CountedResult :=
  rec.eval e ctx env >>= fun r => view (.sequenceValue [r]) >>= fun checked =>
    match checked with
    | some b => pure (.bool !b, 1)
    | none => .error (Error.typeMismatch s!"operator `not` expects a Boolean operand, but the operand was {operandDescription r}")

/-- **AN UNCHANGED OUTCOME DOES NOT HIDE A WRAPPED OPERAND.** On a Boolean the wrapping body has `not`'s outcome, and
    the breakpoint finds the wrapper. -/
theorem wrapping_is_detected {rec : EvalRec} {e : Expr} {ctx : EvalCtx} {env : ValEnv} {s t : EvalState} {b : Bool}
    (h : (rec.eval e ctx env).runState s = (.ok (.bool b), t)) :
    (wrappingNot rec e ctx env live).runState s = (evalStep rec (.evalUnaryCounted .not e ctx env)).runState s ∧
      SuppliedBy (wrappingNot rec e ctx env) s (wrapped b) := by
  refine ⟨?_, suppliedBy_bind.mpr ⟨_, t, h, suppliedBy_check.mpr (.inl rfl)⟩⟩
  show (rec.eval e ctx env >>= _).runState s = (rec.eval e ctx env >>= _).runState s
  rw [EvalM.bind_runState, EvalM.bind_runState, h]
  have hl : live (wrapped b) = pure (some b) := congrArg pure (wrapped_has_a_truth_value b)
  show (live (wrapped b) >>= _).runState t = _
  rw [hl]
  rfl

/-! ## 3. Axioms -/

/-- info: 'KatLang.BooleanOperands.evalStep_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evalStep_live
/-- info: 'KatLang.BooleanOperands.evalStep_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evalStep_at
/-- info: 'KatLang.BooleanOperands.mem_checked_iff_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_checked_iff_supplied
/-- info: 'KatLang.BooleanOperands.run_of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_of_agrees
/-- info: 'KatLang.BooleanOperands.supplied_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms supplied_canonical
/-- info: 'KatLang.BooleanOperands.reachable_operands_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reachable_operands_canonical
/-- info: 'KatLang.BooleanOperands.public_operands_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_operands_canonical

/-- info: routes outside the three axioms: [] -/
#guard_msgs (whitespace := lax) in
run_meta do
  let routes := #[``not_operand, ``and_operand, ``or_operand, ``xor_operand, ``if_operand, ``filter_step_operand,
    ``filter_operand, ``discover_operand, ``kept_operand, ``taken_operand, ``while_operand, ``while_builtin_operand,
    ``injected_environment_supplies_the_wrapper, ``injected_environment_excluded, ``wrapping_is_detected]
  let outside ← routes.filterM fun n => do
    return !(← Lean.collectAxioms n).all [``propext, ``Classical.choice, ``Quot.sound].contains
  Lean.logInfo m!"routes outside the three axioms: {outside.toList}"

end KatLang.BooleanOperands.Guards
