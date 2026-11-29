import KatLang
import CoreTests.Common

--------------------------------------------------------------------------------
-- A MISSING ROOT INPUT STOPS THE RUN AT THE FIRST OUTPUT ROW THAT REQUIRES IT
-- (Q-42, owner decision 2026-11-28)
--------------------------------------------------------------------------------
-- The program root is never called, so an input inference gave it has no value. A
-- root whose parameter list still requires a supplied argument returns no value;
-- WHEN it fails follows its output rows. `runResultM` receives, beside the program,
-- the root-row input facts of its elaborated root (`RootRowInputs`: for each written
-- output row, the inferred root inputs that row requires). They are an INPUT of the
-- model, settled by the C# front end with the exposure classification and never
-- derived here, like `PropDef.exposure`.
--
-- * With facts that name a requiring row (`rootRowGate?`), the rows BEFORE the first
--   such row are evaluated in written order, in the root's one body entry with its
--   parameters unbound: the first failure among them is the run's. When they all
--   complete, the run fails with `unresolvedImplicitParams` over THAT row's inputs.
-- * With no requiring row — no facts (every hand-built tree, whatever its signature),
--   facts that do not describe the root's rows, or facts in which no row requires an
--   input — the whole-root report stands: every parameter, before any row.
-- * A root that accepts an empty supply (no parameter, or collecting-only) ignores
--   the facts: it is the ordinary zero-argument demand.
--
-- These guards build the ELABORATED shapes by hand: a root input the row reads is
-- `.param`, a lifted input is the argument of the call formula lifting synthesized
-- (`A(x) + 0`), and a declaration that captures a root input reads it as `.param`
-- from the root's activation. The same programs, derived from source through the
-- real elaboration, are the `root-input-*` cases of
-- `conformance/features/root-input-row-order.json` (guards of
-- `lean/LanguageSpecCases.lean`); the C# side is `RootInputRowOrderTests`.

namespace KatLangTests.RootInputRows
open KatLang

private def kind : Error -> String
  | .withContext _ inner => kind inner
  | .divByZero => "div0"
  | .unresolvedImplicitParams names => "missing " ++ toString names
  | .arityMismatch expected actual => s!"arity {expected}/{actual}"
  | .unknownName name => "unknownName " ++ name
  | _ => "other"

private def outcome (e : Expr) (rootRows : RootRowInputs := []) : String :=
  match runResult e rootRows with
  | .ok value => "ok " ++ reprStr (Result.hostAtoms value)
  | .error err => kind err

/-- The counted runner fails a root through the same definition (`missingRootInputs`). -/
private def countedOutcome (e : Expr) (rootRows : RootRowInputs := []) : String :=
  match runCountedProgram e rootRows with
  | .ok counted => "ok " ++ reprStr (Result.hostAtoms counted.fst)
  | .error err => kind err

private def x : Expr := .param "x"
private def y : Expr := .param "y"
private def one : Expr := .num 1
private def divisionByZero : Expr := .binary .div (.num 1) (.num 0)
private def plus (a b : Expr) : Expr := .binary .add a b
private def call (name : Ident) (args : List Expr) : Expr := .call (.resolve name) args

/-- `A = x + 1`, with `x` as `A`'s own inferred parameter. -/
private def ownsX : Algorithm := alg ["x"] [] [] [plus x one]

/-- A program whose root has the inferred inputs `inputs`. -/
private def program (inputs : List Ident) (props : List PropDef) (rows : List Expr) : Expr :=
  .algorithmExpr (alg inputs [] props rows)

/-- The lifted root formula `A + 0`: formula lifting synthesized the call `A(x)`. -/
private def liftedA : Expr := plus (call "A" [x]) (.num 0)

-- 1. The first requiring row ------------------------------------------------------

#guard RootRowInputs.firstRequiring? [] == none
#guard RootRowInputs.firstRequiring? [[], []] == none
#guard RootRowInputs.firstRequiring? [["x"]] == some (0, ["x"])
#guard RootRowInputs.firstRequiring? [[], ["x"], ["y"]] == some (1, ["x"])
#guard RootRowInputs.firstRequiring? [[], [], ["a", "b"], ["c"]] == some (2, ["a", "b"])

private def gate (root : Algorithm) (rootRows : RootRowInputs) : Option (Nat × List Ident) :=
  (rootRowGate? root rootRows).map fun (earlier, names) => (earlier.length, names)

-- The gate hands back the rows BEFORE the requiring row and that row's inputs.
#guard gate (alg ["x"] [] [] [one, x]) [[], ["x"]] == some (1, ["x"])
#guard gate (alg ["x"] [] [] [x, one]) [["x"], []] == some (0, ["x"])
-- No facts, facts with no requiring row, and facts that are not one entry per row: no gate.
#guard gate (alg ["x"] [] [] [one, x]) [] == none
#guard gate (alg ["x"] [] [] [one, x]) [[], []] == none
#guard gate (alg ["x"] [] [] [one, x]) [["x"]] == none
#guard gate (alg ["x"] [] [] [one, x]) [[], ["x"], []] == none

-- 2. The owner's acceptance cases, as elaborated trees --------------------------------

-- `A = x + 1` / `1 / 0` / `A + 0`: the earlier row's failure is the run's.
#guard outcome (program ["x"] [privateProp "A" ownsX] [divisionByZero, liftedA]) [[], ["x"]] == "div0"
-- `A = x + 1` / `A + 0` / `1 / 0`: the requiring row is first; the division is never reached.
#guard outcome (program ["x"] [privateProp "A" ownsX] [liftedA, divisionByZero]) [["x"], []] == "missing [x]"
-- An earlier row that completes: the run still fails, and no value is returned.
#guard outcome (program ["x"] [privateProp "A" ownsX] [one, liftedA]) [[], ["x"]] == "missing [x]"
-- A row is refused on entry: `(1 / 0) + x` reports the input, not the division written first.
#guard outcome (program ["x"] [] [plus divisionByZero x]) [["x"]] == "missing [x]"
-- A bare root row naming a parameterized callable is that callable's own arity error
-- (PAR-07's root clause): the root has no input, so there is nothing to gate.
#guard outcome (program [] [privateProp "A" ownsX] [one, .resolve "A"]) == "arity 1/0"
-- Ordinary formula lifting still supplies the input: `B = A + 0` / `B(4)`.
#guard outcome (program [] [privateProp "A" ownsX, privateProp "B" (alg ["x"] [] [] [liftedA])]
    [call "B" [.num 4]]) == "ok [5]"

-- 3. Each row reports its own inputs ------------------------------------------------

-- `x + 1` / `y + 2`: the first requiring row names `x` only.
#guard outcome (program ["x", "y"] [] [plus x one, plus y one]) [["x"], ["y"]] == "missing [x]"
#guard outcome (program ["x", "y"] [] [one, plus y one, plus x one]) [[], ["y"], ["x"]] == "missing [y]"
-- A row that requires several inputs names them all, in the facts' (signature) order.
#guard outcome (program ["x", "y"] [] [one, plus x y]) [[], ["x", "y"]] == "missing [x, y]"
-- An earlier failing row precedes every later requirement.
#guard outcome (program ["x", "y"] [] [divisionByZero, plus x one, plus y one]) [[], ["x"], ["y"]] == "div0"

-- 4. The earlier rows are the root's own rows, in its one body entry --------------------

-- The public error keeps the state reached by the earlier rows. A tick inside the
-- refused row and a tick after it never run.
private def ticksAtFailure (rows : List Expr) (facts : RootRowInputs) : Option Nat :=
  match (runResultM (program ["x"] [] rows) facts).runState EvalState.empty with
  | (.error (.unresolvedImplicitParams ["x"]), s) => some s.tickCounter
  | _ => none

#guard ticksAtFailure [call "tick" [], plus (call "tick" []) x, call "tick" []]
    [[], ["x"], []] == some 1
#guard ticksAtFailure [plus (call "tick" []) x, call "tick" []] [["x"], []] == some 0

-- They read the root's declarations, and a failure inside one of those is the run's.
#guard outcome (program ["x"] [privateProp "K" (alg [] [] [] [.num 5])] [.resolve "K", plus x (.resolve "K")])
    [[], ["x"]] == "missing [x]"
#guard outcome (program ["x"] [privateProp "Bad" (alg [] [] [] [divisionByZero])] [.resolve "Bad", x])
    [[], ["x"]] == "div0"
-- A declaration that captures the root's input is required by the row that names it: the
-- facts say so, and the row is refused before the declaration is read.
private def capturesX : PropDef :=
  { privateLocalProp "A" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [plus x one]) with
    requiredOwnerDepths := some [("x", some 0)] }
#guard outcome (program ["x"] [capturesX] [.resolve "A", x]) [["x"], ["x"]] == "missing [x]"
#guard outcome (program ["x"] [capturesX] [divisionByZero, .resolve "A", x]) [[], ["x"], ["x"]] == "div0"

-- 5. With no requiring row the whole-root report stands, before any row ------------------

-- A hand-built tree states no facts: every parameter, and the earlier division is not reached.
#guard outcome (program ["x", "y"] [] [divisionByZero, plus x one, plus y one]) == "missing [x, y]"
#guard outcome (program ["x"] [] [divisionByZero]) == "missing [x]"
-- Facts in which no row requires an input, and facts that do not describe the rows.
#guard outcome (program ["x", "y"] [] [divisionByZero, plus x one]) [[], []] == "missing [x, y]"
#guard outcome (program ["x", "y"] [] [divisionByZero, plus x one]) [[], ["x"], ["y"]] == "missing [x, y]"

-- 6. A root that accepts an empty supply ignores the facts --------------------------------

#guard outcome (program [] [] [one, .num 2]) [["x"], []] == "ok [1, 2]"
#guard outcome (.algorithmExpr (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))
    [["xs"]] == "ok [7]"
-- So does a run of an expression that is not an algorithm.
#guard outcome (.num 5) [["x"]] == "ok [5]"

-- 7. The counted runner fails a root through the same definition --------------------------

#guard countedOutcome (program ["x"] [privateProp "A" ownsX] [divisionByZero, liftedA]) [[], ["x"]] == "div0"
#guard countedOutcome (program ["x"] [privateProp "A" ownsX] [liftedA, divisionByZero]) [["x"], []] == "missing [x]"
#guard countedOutcome (program ["x", "y"] [] [divisionByZero, plus x one]) == "missing [x, y]"
#guard countedOutcome (program [] [] [one, .num 2]) [["x"], []] == "ok [1, 2]"

end KatLangTests.RootInputRows
