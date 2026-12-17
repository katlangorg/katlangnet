import KatLangArityLaws.PublicRunBridge

open KatLang KatLang.EvaluatorCore

/-!
# R7 executable guards: the fuel index in action

Bounded runs of the TOTAL evaluator core at explicit fuel (`evalFuel`), beside the production
operation (`evalUnbounded`, which every public run uses): the least completing fuel of a
terminating program, the incomplete outcome just below it, the identical outcome AND final state
above it and in production (law 1), a fuel bound that is not divergence (law 5), bounded probes of
a program that calls itself with no smaller argument, and the incomplete outcome's passage through
the memo shells, handlers, continuations and the fuel search. These are executable evidence; the laws themselves are the kernel
theorems of `KatLangArityLaws/EvaluatorCore.lean`.
-/

namespace KatLang.EvaluatorCoreGuards

/-- The root run of `runResultM`, with the evaluator core at fuel `n` in place of production:
    the SAME public composition (`PublicRunBridge.runResultWith`, pinned to `runResultM` by
    `rfl`), so this guard copy cannot drift. -/
def runAtFuel (n : Nat) (e : Expr) : EvalOutcome Result × EvalState :=
  (PublicRunBridge.runResultWith (evalFuel n) e).runState EvalState.empty

/-- The production root run with its final state. -/
def runProduction (e : Expr) : EvalOutcome Result × EvalState :=
  (runResultM e).runState EvalState.empty

def incomplete (r : EvalOutcome Result × EvalState) : Bool :=
  r.1.isIncomplete

def same (a b : EvalOutcome Result × EvalState) : Bool :=
  reprStr a == reprStr b

/-- The least fuel ≤ `bound` at which the run completes. -/
def leastFuel (e : Expr) (bound : Nat) : Option Nat :=
  (List.range (bound + 1)).find? (fun n => !incomplete (runAtFuel n e))

/-- `Fact(n)`: a recursive clause family. -/
def factProgram (n : Int) : Expr :=
  .algorithmExpr (algPrivate [] []
    [("Fact", .conditional none [] [⟨.litInt 0, alg [] [] [] [.num 1]⟩,
      ⟨.bind "n", alg [] [] [] [.binary .mul (.param "n") (.call (.resolve "Fact") [.binary .sub (.param "n") (.num 1)])]⟩])]
    [.call (.resolve "Fact") [.num n]])

/-- `Loop(n) = Loop(n)`: a genuinely divergent program (every round re-enters the same call). -/
def loopProgram : Expr :=
  .algorithmExpr (algPrivate [] []
    [("Loop", .conditional none [] [⟨.bind "n", alg [] [] [] [.call (.resolve "Loop") [.param "n"]]⟩])]
    [.call (.resolve "Loop") [.num 1]])

-- Fuel 0 is the everywhere-incomplete answer.
#guard incomplete (runAtFuel 0 (factProgram 3))

-- The incomplete outcome is THE incomplete outcome: neither a value nor an `Error`, with no
-- retained state (no probe wrapped it in a context, no memo kept it).
#guard (runAtFuel 5 (factProgram 6)).1 matches .incomplete
#guard reprStr (runAtFuel 5 (factProgram 6)).2 == reprStr EvalState.empty

-- Law 1 and the production bridge: completion at the least fuel, the same outcome AND final
-- state at every larger fuel tried and in production.
def factCompletion : Bool :=
  match leastFuel (factProgram 6) 2000 with
  | none => false
  | some m =>
      m > 0 && incomplete (runAtFuel (m - 1) (factProgram 6)) &&
      ((runAtFuel m (factProgram 6)).1 matches .ok (.atom 720)) &&
      same (runAtFuel m (factProgram 6)) (runAtFuel (m + 1) (factProgram 6)) &&
      same (runAtFuel m (factProgram 6)) (runAtFuel (m + 1000) (factProgram 6)) &&
      same (runAtFuel m (factProgram 6)) (runProduction (factProgram 6))

#guard factCompletion

-- A completed ordinary FAILURE — `F(x) = x / 0`, `F(1)` — keeps its context and its state under
-- more fuel, and is incomplete, never a failure, below its least fuel.
def failureProgram : Expr :=
  .algorithmExpr (algPrivate [] [] [("F", alg ["x"] [] [] [.binary .div (.param "x") (.num 0)])]
    [.call (.resolve "F") [.num 1]])

def failureCompletion : Bool :=
  match leastFuel failureProgram 2000 with
  | none => false
  | some m =>
      m > 0 && ((runAtFuel (m - 1) failureProgram).1 matches .incomplete) &&
      ((runAtFuel m failureProgram).1 matches
        .error (.withContext "while evaluating call to F" .divByZero)) &&
      same (runAtFuel m failureProgram) (runAtFuel (m + 1) failureProgram) &&
      same (runAtFuel m failureProgram) (runAtFuel (m + 500) failureProgram) &&
      same (runAtFuel m failureProgram) (runProduction failureProgram)

#guard failureCompletion

-- Law 5: exhausting a bound is not divergence — `Fact(12)` is incomplete at a fuel that would
-- complete `Fact(6)` and completes with more.
def boundIsNotDivergence : Bool :=
  match leastFuel (factProgram 6) 2000, leastFuel (factProgram 12) 4000 with
  | some m6, some m12 => m6 < m12 && incomplete (runAtFuel m6 (factProgram 12)) &&
      ((runAtFuel m12 (factProgram 12)).1 matches .ok (.atom 479001600))
  | _, _ => false

#guard boundIsNotDivergence

-- Bounded probes of a divergent program: incomplete at every fuel tried (production would search
-- forever; it is never run here).
#guard incomplete (runAtFuel 100 loopProgram)
#guard incomplete (runAtFuel 1000 loopProgram)
#guard incomplete (runAtFuel 4000 loopProgram)

-- The memo shell never completes a cell on an incomplete computation: the cell stays
-- `evaluating` (here the computation keeps its state, so the cell is visible).
def incompleteNotMemoized : Bool :=
  let s : EvalState := { needs := #[{ suspension := .expression (.num 1) EvalCtx.empty [] }] }
  let keepState : EvalM CountedResult := ⟨fun st => (.incomplete, st)⟩
  let r := (NeedDemand.step (fun _ _ _ => keepState) productionPlanRoute (fun _ => keepState) 0).runState s
  (match r.1 with | .incomplete => true | _ => false) &&
  (match r.2.needs[0]? with | some c => (match c.state with | .evaluating => true | _ => false) | none => false)

#guard incompleteNotMemoized

/-- The fueled root keeps the public result boundary: a captured call cannot leave the run. -/
def referenceExportProgram : Expr :=
  .algorithmExpr (algPrivate [] []
    [("Id", alg ["x"] [] [] [.param "x"]),
     ("Capture", algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"])]
    [.call (.resolve "Capture") [.call (.resolve "Id") [.num 7]]])

#guard match (runAtFuel 1000 referenceExportProgram).1 with
  | .error (.typeMismatch message) => message == callReferenceLeavesRunMessage
  | _ => false
#guard same (runAtFuel 1000 referenceExportProgram) (runProduction referenceExportProgram)

/-- CALLABLE incompletion keeps the active marker without publishing a completed failure.
    This is a shell prefix, not a resumable `evalFuel` outcome. -/
def incompleteCallableNotMemoized : Bool :=
  let s : EvalState := { needs := #[{ suspension := .expression (.resolve "F") EvalCtx.empty [] }] }
  let project : NeedSuspension -> EvalM (Option Algorithm) := fun _ =>
    ⟨fun st => (.incomplete, st)⟩
  let r := (NeedProjection.step project 0).runState s
  r.1.isIncomplete && (match r.2.needs[0]? with
    | some c => (match c.callable with | .projecting => true | _ => false) &&
        (match c.state with | .suspended => true | _ => false)
    | none => false)

#guard incompleteCallableNotMemoized

/-- Incomplete computed-spread formation publishes no sticky plan supply, even after allocation. -/
def incompletePlanNotMemoized : Bool :=
  let source := Expr.call (.resolve "F") [.sequenceSpread (.num 1)]
  let s : EvalState := { needs := #[{ suspension := .expression source EvalCtx.empty [] }] }
  match NeedPlan.callShape? source EvalCtx.empty [] with
  | none => false
  | some shape =>
      let spread : NeedSupply.SpreadEval := fun _ _ _ => do
        let _ <- readyNeed (.atom 9, 1)
        ⟨fun st => (.incomplete, st)⟩
      let r := (NeedPlan.prepare spread 0 shape).runState s
      r.1.isIncomplete && r.2.needs.size == 2 &&
        (match r.2.needs[0]? with
        | some c => (match c.plan with | .preparing => true | _ => false)
        | none => false)

#guard incompletePlanNotMemoized

/-- Ordinary failure retains mutations made before failure and memoizes that exact failure.
    Incomplete outcomes pass through both ordinary error-handling interfaces instead. -/
def failureAndIncompleteHandlers : Bool :=
  let failing : EvalM CountedResult := do
    let _ <- readyNeed (.atom 9, 1)
    throw Error.divByZero
  let s : EvalState := { needs := #[{ suspension := .expression (.num 1) EvalCtx.empty [] }] }
  let r := (NeedDemand.step (fun _ _ _ => failing) productionPlanRoute (fun _ => failing) 0).runState s
  (r.1 matches .error .divByZero) && r.2.needs.size == 2 &&
    (match r.2.needs[0]? with
    | some c => (match c.state with | .completed (.error .divByZero) => true | _ => false)
    | none => false) &&
    ((evalAttempt (EvalM.incomplete : EvalM Unit)).runState s).1.isIncomplete &&
    ((tryCatch (EvalM.incomplete : EvalM Unit) (fun _ => pure ())).runState s).1.isIncomplete

#guard failureAndIncompleteHandlers

/-- An incomplete step that KEEPS its state, so a continuation or a handler that ran anyway would
    show. A fueled step ends in the empty state (`normalizeIncomplete`). -/
def stopHere {α : Type} : EvalM α := ⟨fun st => (.incomplete, st)⟩

/-- A visible effect. -/
def mark : EvalM Unit := modify fun st => { st with tickCounter := 99 }

/-- The outcome of a step from the empty state and whether `mark` ran. -/
def markedRun (m : EvalM Unit) : EvalOutcome Unit × Bool :=
  let r := m.runState EvalState.empty
  (r.1, r.2.tickCounter == 99)

-- Incompletion skips the continuation, the error handler, the rest of a context frame and what
-- follows a captured outcome.
#guard markedRun (stopHere >>= fun _ : Unit => mark) matches (.incomplete, false)
#guard markedRun (tryCatch stopHere fun _ => mark) matches (.incomplete, false)
#guard markedRun (withCtx "frame" (do stopHere; mark)) matches (.incomplete, false)
#guard markedRun (do let _ ← evalAttempt (stopHere : EvalM Unit); mark) matches (.incomplete, false)
-- Control: after an ordinary error the handler runs, and so does what follows a captured error.
#guard markedRun (tryCatch (throw Error.divByZero) fun _ => mark) matches (.ok (), true)
#guard markedRun (do let _ ← evalAttempt (throw Error.divByZero : EvalM Unit); mark) matches (.ok (), true)

-- A probe CAPTURES an ordinary error as a completed outcome, and the same probe of the same
-- program below its least fuel is incomplete: it captured nothing.
#guard ((evalAttempt (PublicRunBridge.runResultWith (evalFuel 1000) failureProgram)).runState EvalState.empty).1
  matches .ok (.error (.withContext "while evaluating call to F" .divByZero))
#guard ((evalAttempt (PublicRunBridge.runResultWith (evalFuel 5) failureProgram)).runState EvalState.empty).1
  matches .incomplete

/-- The publication shell of the zero-argument property `P = 1`, whose body first runs `first`: the
    outcome, the number of cache entries and of owners still marked active. -/
def publicationWith (first : EvalM Unit) : EvalOutcome CountedResult × Nat × Nat :=
  let property : PropDef := { name := "P", alg := alg [] [] [] [.num 1], isPublic := false }
  let rec' : EvalRec
    | .evalOutputRowsPreparedCore rows ctx env => do first; evalFuel 100 (.evalOutputRowsPreparedCore rows ctx env)
    | c => evalFuel 100 c
  let r := (EvalBody.zeroArgPropertyPublication rec' .lexical (alg [] [] [property] []) property property.alg
    EvalCtx.empty [] .read).runState EvalState.empty
  (r.1, r.2.zeroArgPropertyCache.length, r.2.activeZeroArgProperties.length)

-- Only a value is published. An ordinary error restores the owner set and publishes nothing. An
-- incomplete calculation stops inside the owner: it publishes nothing and restores nothing.
#guard publicationWith (pure ()) matches (.ok (.atom 1, 1), 1, 0)
#guard publicationWith (throw Error.divByZero) matches (.error .divByZero, 0, 0)
#guard publicationWith stopHere matches (.incomplete, 0, 1)

/-- `A = 1`, then `A = 2` when `twice`: the duplicate name rule refuses the second program. -/
def admissionProgram (twice : Bool) : Expr :=
  .algorithmExpr (algPrivate [] []
    (("A", alg [] [] [] [.num 1]) :: if twice then [("A", alg [] [] [] [.num 2])] else []) [.resolve "A"])

-- Admission judges a program BEFORE its evaluation: a refused program is an ordinary error at fuel
-- 0, where an admitted one is incomplete, and it is the same error with fuel and in production.
#guard (runAtFuel 0 (admissionProgram true)).1 matches .error _
#guard same (runAtFuel 0 (admissionProgram true)) (runAtFuel 1000 (admissionProgram true))
#guard same (runAtFuel 0 (admissionProgram true)) (runProduction (admissionProgram true))
#guard incomplete (runAtFuel 0 (admissionProgram false))
#guard (runAtFuel 1000 (admissionProgram false)).1 matches .ok (.atom 1)

/-- `F(x) = x + tick()`, `F(1)`: its value and its final counter show the state it started from. -/
def tickProgram : Expr :=
  .algorithmExpr (algPrivate [] []
    [("F", alg ["x"] [] [] [.binary .add (.param "x") (.call (.resolve "tick") [])])]
    [.call (.resolve "F") [.num 1]])

/-- The production search, started at fuel `fuel` instead of `initialFuel`, so it has to retry. -/
def searchFrom (fuel : Nat) : EvalRec := fun c => ⟨fun s =>
  match searchFuel c s fuel with
  | some (outcome, next) => (.ofExcept outcome, next)
  | none => (.incomplete, s)⟩

/-- A WRONG search: it retries from the state the incomplete attempt ended in. -/
def searchFromExit : Nat → Nat → EvalRec
  | 0, _ => fun _ => EvalM.incomplete
  | .succ attempts, fuel => fun c => ⟨fun s =>
      match (evalFuel fuel c).runState s with
      | (.incomplete, exit) => (searchFromExit attempts (2 * fuel + 1) c).runState exit
      | completed => completed⟩

/-- A NONEMPTY entry state: a counter at 41 and one cell. -/
def entryState : EvalState :=
  { EvalState.empty with
    tickCounter := 41, needs := #[{ suspension := .expression (.num 9) EvalCtx.empty [] }] }

/-- The outcome, the final counter and whether the entry cell is still the first cell. -/
def fromEntry (rec' : EvalRec) : EvalOutcome Result × Nat × Bool :=
  let r := (PublicRunBridge.runResultWith rec' tickProgram).runState entryState
  (r.1, r.2.tickCounter, r.2.needs[0]?.any fun c => c.suspension matches .expression (.num 9) _ _)

-- Each retry starts from the ENTRY state: the run counts from 41 and keeps the entry cell, exactly
-- as one attempt with enough fuel and as production. The wrong search loses both.
#guard fromEntry (evalFuel 5) matches (.incomplete, 0, false)
#guard fromEntry (evalFuel 1000) matches (.ok (.atom 43), 42, true)
#guard fromEntry (searchFrom 0) matches (.ok (.atom 43), 42, true)
#guard fromEntry evalUnbounded matches (.ok (.atom 43), 42, true)
#guard fromEntry (searchFromExit 12 0) matches (.ok (.atom 2), 1, false)

end KatLang.EvaluatorCoreGuards
