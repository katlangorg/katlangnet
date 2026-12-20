import KatLangArityLaws.FiniteLoopSurface
import KatLangArityLaws.EvaluatorInstallation

open KatLang KatLang.EvaluatorCore KatLang.WhileRoundProduction KatLang.FiniteLoop KatLang.FiniteLoopSurface

/-! One round retains even opaque handles. No premise about list positions remains. -/
namespace KatLang.FiniteLoopPlainRowsGuards

/-- The step's supplied cell: the builtin `if` as a written block, already projected. -/
def stepCell : NeedCell :=
  { suspension := .expression (.algorithmExpr (.builtin .ifBuiltin)) EvalCtx.empty [],
    callable := .projected (.ok (some (.builtin .ifBuiltin))) }

/-- One complete opaque handle and an unrelated numeric cell. -/
def hostState : EvalState :=
  { needs := #[completedCell (.atom 5), completedCell (.bool true), completedCell (.callRef 0), stepCell] }

/-- `if(cell 1, cell 2, cell 0)` as a loop state. -/
def hostCells : List NeedSupply.Sourced := [(1, none), (2, none), (0, none)]

/-- The retained step: the builtin `if` in its supplied cell. -/
def hostStep : ResolvedArgumentAlgorithm := { need := 3 }

theorem host_demand (a : Nat) (v : Result) (h : hostState.needs[a]? = some (completedCell v)) :
    (demandNeedRecursive a).runState hostState = (.ok (v, Result.valueCount v), hostState) :=
  demand_completed a hostState _ _ h rfl

theorem host_argument (a : Nat) (v : Result) (h : hostState.needs[a]? = some (completedCell v)) :
    (evalUnbounded (.evalArgumentValueCounted (stepCellArgument (a, none)))).runState hostState =
      (.ok (v, Result.valueCount v), hostState) := by
  have hstep : ∀ rec : EvalRec,
      evalStep rec (.evalArgumentValueCounted (stepCellArgument (a, none))) =
        (fun rec : EvalRec => rec (.demandNeedRecursive a)) rec :=
    fun rec => by
      show EvalBody.evalArgumentValueCounted rec (stepCellArgument (a, none)) = rec (.demandNeedRecursive a)
      exact EvaluatorInstallation.argument_value_of_a_cell rec _ a rfl
  have hc : ProductionCompletes ((fun rec : EvalRec => rec (.demandNeedRecursive a)) evalUnbounded) hostState := by
    show ((demandNeedRecursive a).runState hostState).1 ≠ _
    rw [host_demand a v h]; nofun
  rw [production_eq_of_step _ _ hstep hostState hc]
  exact host_demand a v h

theorem host_condition :
    (evalArgumentValue (stepCellArgument (1, none))).runState hostState =
      (.ok (.bool true), hostState) := by
  show (evalArgumentValueCounted (stepCellArgument (1, none)) >>= fun out =>
    pure out.fst).runState hostState = _
  rw [EvalM.bind_runState]
  rw [show evalArgumentValueCounted (stepCellArgument (1, none)) =
    evalUnbounded (.evalArgumentValueCounted (stepCellArgument (1, none))) from rfl,
    host_argument 1 (.bool true) rfl]
  rfl

/-- The `if` application selects cell 2 and returns its completed VALUE: the bare item. -/
theorem host_application :
    (applyBuiltinCountedResolved .ifBuiltin (stepArguments hostCells) EvalCtx.empty []).runState hostState =
      (.ok (.callRef 0, 1), hostState) :=
  if_application_value (stepCellArgument (1, none)) (stepCellArgument (2, none)) (stepCellArgument (0, none))
    EvalCtx.empty [] hostState hostState hostState true (.callRef 0, 1) host_condition
    (host_argument 2 (.callRef 0) rfl)

/-- The selected handle stays opaque. -/
theorem host_round :
    (runNeedStepSlots (.builtin .ifBuiltin) EvalCtx.empty [] hostCells "S").runState hostState =
      (.ok [.callRef 0], hostState) := by
  rw [builtin_step_value .ifBuiltin EvalCtx.empty [] hostCells "S" hostState (.ok (.callRef 0, 1)) hostState nofun
    host_application]
  rfl

/-- The step's cell is already projected, so reading its callable asks nothing. -/
theorem host_project :
    (projectNeedCallable 3).runState hostState = (.ok (some (.builtin .ifBuiltin)), hostState) :=
  production_of_answer_free (.projectNeedCallable 3) hostState _ (fun _ => rfl) nofun

theorem host_invoke : (invokeNeed hostStep).runState hostState = (.ok (some (.builtin .ifBuiltin)), hostState) := by
  have hstep : ∀ rec : EvalRec, evalStep rec (.invokeNeed hostStep) =
      (fun rec : EvalRec => rec (.projectNeedCallable 3)) rec := fun _ => rfl
  have hc : ProductionCompletes ((fun rec : EvalRec => rec (.projectNeedCallable 3)) evalUnbounded) hostState := by
    show ((projectNeedCallable 3).runState hostState).1 ≠ _
    rw [host_project]; nofun
  show (evalUnbounded (.invokeNeed hostStep)).runState hostState = _
  rw [production_eq_of_step _ _ hstep hostState hc]
  exact host_project

theorem host_repeat :
    (repeatAfterSetup evalUnbounded hostStep EvalCtx.empty [] "S" 1 hostCells).runState hostState =
      (.ok (.callRef 0, 1), pushCompleted hostState [.callRef 0]) := by
  rw [repeat_one_round _ _ _ _ _ _ _ _ host_invoke, host_round]
  simp [oneRoundOutcome, loopResultCounted, loopStateResult, Result.normalize, reCountValueBoundary, Result.valueCount]

#guard match (runNeedWhileRound (alg ["v"] [] [] [.param "v", .boolLiteral true])
    EvalCtx.empty [] [(2, none)] "S").runState hostState with
  | (.ok (some [.callRef 0]), _) => true
  | _ => false

/-! ## Production routes over completed data -/

def cap (n : Ident) : ParameterPattern := .capture { name := n }
def callN (f : Ident) (args : List Expr) : Expr := .call (.resolve f) args
/-- A computed element. -/
def computedNum (n : Int) : Expr := .binary .add (.num n) (.num 0)

/-- `P([x, y]) = x, y`. -/
def pStep : Algorithm := algWithParameterPatterns [.listValue [cap "x", cap "y"]] [] [] [.param "x", .param "y"]
/-- `Id(v) = v`. -/
def idAlg : Algorithm := alg ["v"] [] [] [.param "v"]
/-- `Q([x]) = Id(x)`, with `Id` its own property: the position travels into `Id`'s parameter cell. -/
def qStep : Algorithm :=
  .mk none [.listValue [cap "x"]] [] (propsPrivate [("Id", idAlg)]) [callN "Id" [.param "x"]]
/-- `N([x]) = x`. -/
def nStep : Algorithm := algWithParameterPatterns [.listValue [cap "x"]] [] [] [.param "x"]
/-- `Sw([x, y]) = [y, x]`: its next state is a list whose positions are the bound names' cells. -/
def swStep : Algorithm :=
  algWithParameterPatterns [.listValue [cap "x", cap "y"]] [] [] [.listLiteral [.param "y", .param "x"]]
/-- `Wh([x, y], n) = [y, x], n - 1, n > 0`. -/
def whStep : Algorithm :=
  algWithParameterPatterns [.listValue [cap "x", cap "y"], cap "n"] [] []
    [.listLiteral [.param "y", .param "x"], .binary .sub (.param "n") (.num 1),
     .comparison (.param "n") [⟨.gt, .num 0⟩]]

def stepCtx : EvalCtx := { callStack := [preludeAlg] }

/-- The first round's state: one supplied cell per written argument, allocated by the production
    supply formation (`supplyNeed`), each with its written slot. -/
def firstState (args : List Expr) : List NeedSupply.Sourced × EvalState :=
  match (args.mapM (fun e => do let c ← supplyNeed e stepCtx []; pure (c, some e))).runState EvalState.empty with
  | (.ok cells, s) => (cells, s)
  | (.error _, s) | (.incomplete, s) => ([], s)

/-- The first round's state with the step supplied after it, as a written block in the loop's context. -/
def withStep (a : Algorithm) (args : List Expr) : ResolvedArgumentAlgorithm × List NeedSupply.Sourced × EvalState :=
  let (cells, s) := firstState args
  match (supplyNeed (.algorithmExpr a) stepCtx []).runState s with
  | (.ok step, s) => ({ need := step }, cells, s)
  | (.error _, s) | (.incomplete, s) => ({ need := s.needs.size }, cells, s)

def viaStep (a : Algorithm) (args : List Expr) : EvalOutcome (List Result) × EvalState :=
  let (cells, s) := firstState args
  (runNeedStepSlots a stepCtx [] cells "S").runState s

def viaRepeat (a : Algorithm) (args : List Expr) (n : Nat) : EvalOutcome CountedResult × EvalState :=
  let (step, cells, s) := withStep a args
  (repeatAfterSetup evalUnbounded step stepCtx [] "S" n cells).runState s

def viaWhile (a : Algorithm) (args : List Expr) : EvalOutcome CountedResult × EvalState :=
  let (step, cells, s) := withStep a args
  (whileAfterSetup evalUnbounded step stepCtx [] "S" cells).runState s

#guard match (viaRepeat swStep [.listLiteral [computedNum 1, computedNum 2]] 2).1 with
  | .ok (.listValue [.atom 1, .atom 2], 1) => true
  | _ => false
-- One round of `P`: the loop value is the row supply, read through the state cells.
#guard reprStr (viaRepeat pStep [.listLiteral [computedNum 1, computedNum 2]] 1).1 ==
  reprStr (EvalOutcome.ok (Result.sequenceValue [.atom 1, .atom 2], 1) : EvalOutcome CountedResult)
-- `while` reads its flag first: two accepted swaps, then a false round.
#guard match (viaWhile whStep [.listLiteral [computedNum 1, computedNum 2], .num 2]).1 with
  | .ok (.sequenceValue [.listValue [.atom 1, .atom 2], .atom 0], 1) => true
  | _ => false

/-! ## 4. Whole programs: the loop against the ordinary call, read whole by the run -/

def decls : List (Ident × Algorithm) :=
  [("P", pStep), ("Q", qStep), ("N", nStep), ("Sw", swStep), ("Wh", whStep)]

def run (rows : List Expr) : EvalOutcome Result := runResult (.algorithmExpr (algPrivate [] [] decls rows))

def obs (r : EvalOutcome Result) : String :=
  match r with
  | .ok v => reprStr v
  | .error _ => "error"
  | .incomplete => "incomplete"

def sameAsCall (step : Expr) : Bool :=
  match run [callN "repeat" [step, .num 1]], run [step] with
  | .ok a, .ok b => reprStr a == reprStr b
  | _, _ => false

#guard sameAsCall (callN "P" [.listLiteral [computedNum 1, computedNum 2]])
#guard sameAsCall (callN "P" [.listLiteral [.num 1, .num 2]])
#guard sameAsCall (callN "Q" [.listLiteral [computedNum 1]])
#guard sameAsCall (callN "N" [.listLiteral [.listLiteral [computedNum 1]]])
#guard sameAsCall (callN "Sw" [.listLiteral [computedNum 1, computedNum 2]])
#guard obs (run [callN "repeat" [callN "Sw" [.listLiteral [computedNum 1, computedNum 2]], .num 3]]) ==
  reprStr (Result.listValue [.atom 2, .atom 1])
#guard obs (run [callN "while" [callN "Wh" [.listLiteral [computedNum 1, computedNum 2], .num 3]]]) ==
  reprStr (Result.sequenceValue [.listValue [.atom 2, .atom 1], .atom 0])
-- The initial list must finish before the first swap.
#guard obs (run [.dotCall (callN "repeat" [callN "Sw" [.listLiteral [.binary .div (.num 1) (.num 0), computedNum 2]], .num 2])
    "count" none]) == "error"

end KatLang.FiniteLoopPlainRowsGuards
