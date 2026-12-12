import KatLangArityLaws.DuplicateNameAdmission

open KatLang KatLang.EvaluatorCore

/-!
# Guards: a member its receiver declares twice (ledger E-39)

Host-built programs whose `Mid` declares a member twice. `Mid = { members / 0 }` is a property of the root beside the
program's other declarations; the dot route reads `Mid` through its structure and never enters its body. Each program
runs on the compiled production evaluator (`runResult`) and on the production fuel evaluator behind the same
admission (`fueled`).

* THE RULE. Admission refuses every program whose `Mid` declares a name twice with `duplicateProperty` naming it,
  before any row runs: each use the three dot bodies make of the member selection, in either order — a value read, a
  member call, a callee, a receiver navigated on, an alias receiver, a parameter receiver, a member spelled `string`
  or `Algorithm`, two declarations that would each fail, and a lexical extension `D(r)` beside `Mid` — an alias
  target `A = Mid.D`, and the controls that hold a duplicate.
* THE REFUSAL IS NEITHER SELECTION. Each declaration alone gives its own outcome, and the two outcomes differ.
* THE CONTROLS. One declaration of `D` is selected; the rule refuses a program for a duplicate even when the program
  selects only the unique name beside it, or never demands the selection.
* `runVia` runs a whole program over an evaluator answer exactly as `runResultM` runs it over the production answer:
  over the production fuel evaluator (`evalFuel`) it gives the production outcome on every program here.
-/

namespace KatLang.DotMemberDuplicateRefusalGuards

/-! ## The runs -/

/-- A whole program run over an evaluator answer `rec` behind the admission prefix `admitted`, as `runResultM` runs
    it over the production answer behind `withAdmittedProgram` (for a root that takes no supplied argument, as every
    root here). -/
def runBehind (admitted : Expr → (Expr → EvalM Result) → EvalM Result) (rec : EvalRec) (e : Expr) :
    Except Error Result :=
  let run : EvalM Result := admitted e fun e => do
    let ctx : EvalCtx := { callStack := [preludeAlg] }
    let value : Result <- rec (.evalRunValue e ctx [])
    exportRunValue value
  match run.run EvalState.empty with
  | .ok (r, _) => .ok r
  | .error err => .error err

/-- The run behind the production admission. -/
def runVia (rec : EvalRec) (e : Expr) : Except Error Result :=
  runBehind (fun e run => withAdmittedProgram e run) rec e

/-- Ample fuel for every program here. -/
def fuel : Nat := 4096

/-- The production fuel evaluator's run. -/
def fueled (e : Expr) : Except Error Result := runVia (evalFuel fuel) e

partial def innermost : Error → Error
  | .withContext _ inner => innermost inner
  | e => e

/-- An outcome, by its value or its innermost error. -/
def describe : Except Error Result → String
  | .ok (.atom n) => s!"ok {n}"
  | .ok _ => "ok (not an atom)"
  | .error e =>
    match innermost e with
    | .duplicateProperty n => s!"duplicate {n}"
    | .divByZero => "div0"
    | .unknownName n => s!"unknownName {n}"
    | .localOnlyProperty _ n _ _ => s!"localOnly {n}"
    | .fuelExhausted => "incomplete"
    | _ => "other error"

/-! ## The programs -/

def const (name : Ident) (n : Int) : PropDef := privateProp name (alg [] [] [] [.num n])

/-- `name(x) = x + delta`. -/
def inc (name : Ident) (delta : Int) : PropDef :=
  privateProp name (alg ["x"] [] [] [.binary .add (.param "x") (.num delta)])

/-- `name = { X = n / 0 }`: a receiver navigated on. -/
def holder (name : Ident) (n : Int) : PropDef := privateProp name (alg [] [] [const "X" n] [.num 0])

/-- The root `Mid = { mid / 0 }` beside `more`, giving `row`. -/
def program (mid : List PropDef) (more : List PropDef) (row : Expr) : Expr :=
  .algorithmExpr (alg [] [] (privateProp "Mid" (alg [] [] mid [.num 0]) :: more) [row])

def midD : Expr := .dotCall (.resolve "Mid") "D" none

/-- An alias `name = target`. -/
def aliasOf (name : Ident) (target : Expr) : PropDef := privateProp name (.alias none [] [] target none true)

/-- A refused use: the duplicated name, and the program over a list of `Mid`'s declarations. -/
structure Refused where
  name : Ident
  build : List PropDef → Expr
  first : PropDef
  second : PropDef

instance : Inhabited Refused := ⟨{ name := "", build := fun _ => .num 0, first := const "D" 0, second := const "D" 0 }⟩

def Refused.both (r : Refused) : Expr := r.build [r.first, r.second]
def Refused.reversed (r : Refused) : Expr := r.build [r.second, r.first]
def Refused.firstOnly (r : Refused) : Expr := r.build [r.first]
def Refused.secondOnly (r : Refused) : Expr := r.build [r.second]

/-- The uses the three dot bodies select. -/
def refused : List Refused := [
  -- a value read and its operand use
  { name := "D", build := fun mid => program (mid ++ [const "E" 5]) [] midD, first := const "D" 1, second := const "D" 2 },
  { name := "D", build := fun mid => program mid [] (.binary .add midD (.num 100)), first := const "D" 1, second := const "D" 2 },
  -- a member call and a callee
  { name := "D", build := fun mid => program mid [] (.dotCall (.resolve "Mid") "D" (some [.num 3])),
    first := inc "D" 10, second := inc "D" 20 },
  { name := "D", build := fun mid => program mid [] (.call midD [.num 3]), first := inc "D" 10, second := inc "D" 20 },
  -- a receiver navigated on, an alias receiver and a parameter receiver
  { name := "D", build := fun mid => program mid [] (.dotCall midD "X" none), first := holder "D" 1, second := holder "D" 2 },
  { name := "D", build := fun mid => program mid [aliasOf "A" (.resolve "Mid")] (.dotCall (.resolve "A") "D" none),
    first := const "D" 1, second := const "D" 2 },
  { name := "D", build := fun mid => program mid [privateProp "G" (alg ["m"] [] [] [.dotCall (.param "m") "D" none])]
      (.call (.resolve "G") [.resolve "Mid"]),
    first := const "D" 1, second := const "D" 2 },
  -- members spelled like the intrinsics
  { name := "string", build := fun mid => program mid [] (.dotCall (.resolve "Mid") "string" none),
    first := const "string" 1, second := const "string" 2 },
  { name := "Algorithm", build := fun mid => program mid [] (.dotCall (.resolve "Mid") "Algorithm" none),
    first := const "Algorithm" 1, second := const "Algorithm" 2 },
  -- two declarations that would each fail, each with its own error
  { name := "D", build := fun mid => program mid [] midD,
    first := privateProp "D" (alg [] [] [] [.binary .div (.num 1) (.num 0)]),
    second := privateProp "D" (alg [] [] [] [.resolve "Nope"]) },
  -- a lexical extension `D(r)` beside `Mid`
  { name := "D", build := fun mid => program mid [privateProp "D" (alg ["r"] [] [] [.num 999])] midD,
    first := const "D" 1, second := const "D" 2 }
]

/-! ## The refusal -/

-- Both orders are refused at admission, naming the member, and the production fuel run agrees.
#guard refused.all fun r =>
  describe (runResult r.both) == s!"duplicate {r.name}" &&
  describe (runResult r.reversed) == s!"duplicate {r.name}" &&
  describe (fueled r.both) == s!"duplicate {r.name}" &&
  describe (fueled r.reversed) == s!"duplicate {r.name}"

-- Each declaration alone gives its own outcome, and the two differ: the refusal is neither selection.
#guard refused.all fun r => describe (runResult r.firstOnly) != describe (runResult r.secondOnly)

-- The exact outcome of the first use.
#guard describe (runResult (refused.head!).both) == "duplicate D"

-- A zero-supply member invocation can publish its result. A duplicate is refused before that call.
#guard Id.run do
  let callD := fun members => describe (runResult (program members [] (.dotCall (.resolve "Mid") "D" (some []))))
  let first := const "D" 1
  let second := const "D" 2
  return callD [first, second] == "duplicate D" && callD [second, first] == "duplicate D" &&
    callD [first] == "ok 1" && callD [second] == "ok 2"

-- Two declarations that would each fail, each with its own error: the refusal comes before either runs.
#guard describe (runResult (refused[9]!).both) == "duplicate D"
#guard describe (runResult (refused[9]!).firstOnly) == "div0" &&
  describe (runResult (refused[9]!).secondOnly) == "unknownName Nope"

/-! ## An alias target -/

def aliasTarget (mid : List PropDef) : Expr := program mid [aliasOf "A" midD] (.resolve "A")

#guard describe (runResult (aliasTarget [const "D" 1, const "D" 2])) == "duplicate D"
#guard describe (runResult (aliasTarget [const "D" 1])) == "ok 1"

/-! ## The controls -/

/-- A control and its outcome. -/
def controls : List (Expr × String) := [
  (program [const "D" 1] [] midD, "ok 1"),
  (program [const "D" 1, const "D" 2, const "E" 5] [] (.dotCall (.resolve "Mid") "E" none), "duplicate D"),
  (program [const "E" 1, const "E" 2, const "D" 5] [] midD, "duplicate E"),
  (program [const "E" 1, const "E" 2] [privateProp "D" (alg ["r"] [] [] [.num 999])] midD, "duplicate E"),
  (program [const "D" 1, const "D" 2] [privateProp "F" (alg ["a", "b"] [] [] [.param "b"])]
    (.call (.resolve "F") [midD, .num 5]), "duplicate D")
]

#guard controls.all fun (e, expected) =>
  describe (runResult e) == expected && describe (fueled e) == expected

end KatLang.DotMemberDuplicateRefusalGuards
