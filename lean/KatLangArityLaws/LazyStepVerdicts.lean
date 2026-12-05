import KatLangArityLaws.FiniteLoopSurface

open KatLang KatLang.EvaluatorCore KatLang.FiniteLoopSurface

/-!
# The verdict of a lazy `filter` or `take` step (ledger E-24 (viii), December 2026)

`LazyList.filterItems` and `filterCandidates` allocate a `keptBuiltin` VERDICT cell for each candidate.
A positive `take` over a pending list allocates a `takenBuiltin` cell for each candidate
(`takeCandidates`). A `map` over a pending list preserves each source verdict address (`mapCandidates`).
Discovery (`LazyList.discover`) demands the verdict cell's VALUE. `LazyList.verdict` reads its Boolean
through `Result.asBool?`.

**THE VERDICT LAW.** Every successful step returns a Boolean at count one, `(Result.bool b, 1)`. It holds for
EVERY recursive answer (`kept_verdict`, `taken_verdict`: the body `evalStep rec` over an arbitrary `rec`, whatever
its replies), for every argument list (the wrong arity is the arity refusal, `kept_arity`, `taken_arity`) and from
every state; so it holds for the production evaluator (`kept_verdict_production`, `taken_verdict_production`) and
at every fuel (`kept_verdict_fuel`, `taken_verdict_fuel`). The arms are restated as `rfl` equations
(`kept_arm`, `taken_arm`): a change of either arm breaks them first.

**THE PRODUCER'S TWO FILTER MARKER FORMS.** The third cell of a `keptBuiltin` application, its MARKER, has one
of two forms, and the step tells them apart by the marker's VALUE:

* over KNOWN POSITIONS (`filterItems`), a Ready NUMBER, the candidate's index in its source; the stage's one
  shared source cell is a Ready empty pending list that is never read, and the offset is the marker cell again.
  The step reads the number as the index and never reads the source.
* over a PENDING LIST (`filterCandidates`), the source candidate's own VERDICT cell; the source is a Ready
  pending list of the source candidates and the offset a Ready number, the candidate's place among them. The
  step reads the marker as a verdict: a rejected candidate reads neither item nor predicate, and an admitted
  one's index is the number of earlier accepted source candidates.

On the four public runs in `LazyStepVerdictsGuards`, numeric markers occur only over known positions. For EVERY
state reachable from `EvalState.empty`, `LazyVerdictReachable` proves the heap statement: every verdict address a
pending list names is a well-formed verdict cell in one of the census forms (`VerdictProvenance.WFVerdict`), and
every successful VALUE demand of a verdict cell returns its producing step's Boolean at count one
(`LazyVerdictReachable.demand_verdict`, `demand_suspended_step`). On the guarded host-built pending list, which no
reachable state holds, discovery refuses the number in its verdict cell. A filter over that same list reads the
number as an index and runs its predicate. C# uses typed stage objects (`Evaluator.LazyLists.cs`).
-/

namespace KatLang.LazyStepVerdicts

/-- A completed step VERDICT: a Boolean at count one. -/
def Verdict (out : CountedResult) : Prop := ∃ b, out = (Result.bool b, 1)

theorem verdict_bool (b : Bool) : Verdict (.bool b, 1) := Exists.intro b rfl

/-! ## The arms -/

/-- **ONE `filter` VERDICT**: the marker's VALUE first. A number is the index; any other value is a source verdict,
    admitting the candidate at the count of earlier accepted source candidates, or rejecting it. An admitted
    candidate's item VALUE is read and the predicate projected and invoked on it. -/
theorem kept_arm (rec : EvalRec) (predicate item marker source offset : ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) :
    evalStep rec (.applyBuiltinCounted .keptBuiltin [predicate, item, marker, source, offset] ctx env) =
      withNestedMissingOutput (do
        let index? <-
          match <- rec.evalArgumentValue marker ctx env with
          | .atom index => pure (some index.toNat)
          | admitted => do
              if <- LazyList.verdict admitted then
                let before <- LazyList.earlierPositions rec.demandNeedRecursive none
                  (<- rec.evalArgumentValue source ctx env) (<- expectInt (<- rec.evalArgumentValue offset ctx env))
                pure (some before.length)
              else pure none
        match index? with
        | none => pure (Result.bool false, 1)
        | some index => do
            let value <- rec.evalArgumentValueCounted item ctx env
            let predicateAlg <- rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg .filterBuiltin
              [{ name := "predicate" }] [LazyList.callbackSlot predicate] 0
            match (<- rec.evalFilterCounted index [value] predicateAlg ctx env).fst with
            | .listValue [] => pure (Result.bool false, 1)
            | _ => pure (Result.bool true, 1)) :=
  rfl

/-- **ONE `take` VERDICT** over a pending list: rejected once `limit` earlier candidates were accepted, otherwise the
    candidate's own source verdict. -/
theorem taken_arm (rec : EvalRec) (limit own source offset : ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) :
    evalStep rec (.applyBuiltinCounted .takenBuiltin [limit, own, source, offset] ctx env) =
      withNestedMissingOutput (do
        let quota := (<- expectInt (<- rec.evalArgumentValue limit ctx env)).toNat
        let taken <- LazyList.earlierPositions rec.demandNeedRecursive (some quota)
          (<- rec.evalArgumentValue source ctx env) (<- expectInt (<- rec.evalArgumentValue offset ctx env))
        if taken.length >= quota then pure (Result.bool false, 1)
        else do
          let accepted <- LazyList.verdict (<- rec.evalArgumentValue own ctx env)
          pure (Result.bool accepted, 1)) :=
  rfl

/-- Any other number of cells is the arity refusal, before anything is read. -/
theorem kept_arity (rec : EvalRec) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : args.length ≠ 5) :
    evalStep rec (.applyBuiltinCounted .keptBuiltin args ctx env) =
      withNestedMissingOutput (EvalM.error (builtinArityError .keptBuiltin args.length)) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | exact absurd rfl h

theorem taken_arity (rec : EvalRec) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : args.length ≠ 4) :
    evalStep rec (.applyBuiltinCounted .takenBuiltin args ctx env) =
      withNestedMissingOutput (EvalM.error (builtinArityError .takenBuiltin args.length)) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  all_goals first | rfl | exact absurd rfl h

/-! ## The verdict law -/

/-- Close an `OkSat Verdict` goal over a step body: every bound value is ignored, every `match` and `if` is split,
    and every returned value must be a Boolean at count one. -/
local macro "verdict_tac" : tactic => `(tactic| (
  repeat' (first
    | exact okSat_pure (verdict_bool _)
    | exact okSat_error _
    | (refine okSat_bind fun _ => ?_; try dsimp only)
    | split)))

/-- **A completed `filter` verdict is a Boolean at count one**, for EVERY recursive answer and every argument list. -/
theorem kept_verdict (rec : EvalRec) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkSat Verdict (evalStep rec (.applyBuiltinCounted .keptBuiltin args ctx env)) := by
  by_cases h : args.length = 5
  · match args, h with
    | [predicate, item, marker, source, offset], _ =>
      rw [kept_arm]
      refine okSat_nested ?_
      verdict_tac
  · rw [kept_arity rec args ctx env h]
    exact okSat_nested (okSat_error _)

/-- **A completed `take` verdict is a Boolean at count one**, for EVERY recursive answer and every argument list. -/
theorem taken_verdict (rec : EvalRec) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkSat Verdict (evalStep rec (.applyBuiltinCounted .takenBuiltin args ctx env)) := by
  by_cases h : args.length = 4
  · match args, h with
    | [limit, own, source, offset], _ =>
      rw [taken_arm]
      refine okSat_nested ?_
      verdict_tac
  · rw [taken_arity rec args ctx env h]
    exact okSat_nested (okSat_error _)

/-! ## Production and every fuel -/

/-- A computation that approximates another (E-1's order) completes only as that one does. -/
theorem okSat_of_approx {α : Type} {P : α → Prop} {m m' : EvalM α} (hle : EvalM.Approx m m') (h : OkSat P m') :
    OkSat P m := by
  intro s a t hrun
  rcases hle s with hi | he
  · rw [show m.runState s = (.error .fuelExhausted, {}) from hi] at hrun
    cases hrun
  · exact h s a t (he ▸ hrun)

theorem kept_verdict_production (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkSat Verdict (evalUnbounded (.applyBuiltinCounted .keptBuiltin args ctx env)) :=
  okSat_call (.applyBuiltinCounted .keptBuiltin args ctx env) Verdict (kept_verdict evalUnbounded args ctx env)

theorem taken_verdict_production (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkSat Verdict (evalUnbounded (.applyBuiltinCounted .takenBuiltin args ctx env)) :=
  okSat_call (.applyBuiltinCounted .takenBuiltin args ctx env) Verdict (taken_verdict evalUnbounded args ctx env)

theorem kept_verdict_fuel (n : Nat) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkSat Verdict (evalFuel n (.applyBuiltinCounted .keptBuiltin args ctx env)) :=
  okSat_of_approx (evalFuel_approx_production n _) (kept_verdict_production args ctx env)

theorem taken_verdict_fuel (n : Nat) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkSat Verdict (evalFuel n (.applyBuiltinCounted .takenBuiltin args ctx env)) :=
  okSat_of_approx (evalFuel_approx_production n _) (taken_verdict_production args ctx env)

end KatLang.LazyStepVerdicts
