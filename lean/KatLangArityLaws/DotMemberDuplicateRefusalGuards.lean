import KatLangArityLaws.DotMemberDuplicateRefusal
import KatLangArityLaws.DuplicateNameAdmission

open KatLang KatLang.EvaluatorCore

/-!
# Guards: a member its receiver declares twice (ledger E-39)

Host-built programs whose `Mid` declares a member twice. `Mid = { members / 0 }` is a property of the root beside the
program's other declarations; the dot route reads `Mid` through its structure and never enters its body. Each program
runs on the compiled production evaluator (`runResult`) and, behind the admission as it stood before the duplicate
name rule (`DuplicateNameAdmission.duplicateAdmittingWithAdmittedProgram`), on the production fuel evaluator and on
the evaluator whose three dot bodies are frozen as they stood before the member selection's own refusal
(`DotMemberDuplicateRefusal.historicalEvalFuel`).

* THE RULE (owner decision 2026-12-10, option A-1). Admission refuses every program whose `Mid` declares a name twice
  with `duplicateProperty` naming it, before any row runs: every use of the selection below, in either order, and the
  controls that hold a duplicate.
* THE SELECTION'S OWN VERDICT (`memberDuplicate?`), which no admitted program is expected to reach. Behind the former
  admission the production bodies refuse every use of the selection the three dot bodies make — a value read in either order, a
  member call, a callee, a receiver navigated on, an alias receiver, a parameter receiver, a member spelled `string`
  or `Algorithm`, two declarations that would each fail, and a lexical extension `D(r)` beside `Mid` — with
  `duplicateProperty` naming the member.
* THE FROZEN BODIES selected the FIRST declaration: behind the former admission the frozen evaluator gives, on each of
  these programs, what the program with only the first declaration gives on the production evaluator, never the
  refusal, and the program with only the second declaration gives something else.
* AN ALIAS TARGET `A = Mid.D` is walked by the static alias path walk (`aliasStepNavigateWith`), which the frozen step
  does not hold: behind the former admission both evaluators refuse it. The frozen walk is compared in
  `DotMemberDuplicateRefusal.lean` § 4.
* THE CONTROLS give the same outcome on both evaluators behind the former admission: one declaration of `D`, a unique
  `E` beside two `D`s, a unique `D` beside two `E`s, a miss beside two `E`s (the extension call) and a selection that
  is never demanded. The rule refuses the four that hold a duplicate.
* `runVia` runs a whole program over an evaluator answer exactly as `runResultM` runs it over the production answer:
  over the production fuel evaluator (`evalFuel`) it gives the production outcome on every program here.
  `runViaFormer` is the same run behind the former admission.
-/

namespace KatLang.DotMemberDuplicateRefusalGuards

open KatLang.DotMemberDuplicateRefusal (historicalEvalFuel)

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

/-- The run behind the admission as it stood before the duplicate name rule. -/
def runViaFormer (rec : EvalRec) (e : Expr) : Except Error Result :=
  runBehind (fun e run => DuplicateNameAdmission.duplicateAdmittingWithAdmittedProgram e run) rec e

/-- Ample fuel for every program here. -/
def fuel : Nat := 4096

/-- The frozen evaluator's run, behind the former admission. -/
def historical (e : Expr) : Except Error Result := runViaFormer (historicalEvalFuel fuel) e

/-- The production fuel evaluator's run. -/
def fueled (e : Expr) : Except Error Result := runVia (evalFuel fuel) e

/-- The production fuel evaluator's run behind the former admission: the dot bodies' own verdict. -/
def formerFueled (e : Expr) : Except Error Result := runViaFormer (evalFuel fuel) e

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

/-! ## The refusal, and the first declaration the frozen bodies selected -/

-- Both orders are refused at admission, naming the member, and the production fuel run agrees.
#guard refused.all fun r =>
  describe (runResult r.both) == s!"duplicate {r.name}" &&
  describe (runResult r.reversed) == s!"duplicate {r.name}" &&
  describe (fueled r.both) == s!"duplicate {r.name}" &&
  describe (fueled r.reversed) == s!"duplicate {r.name}"

-- Behind the former admission the production dot bodies refuse both orders themselves, naming the member.
#guard refused.all fun r =>
  describe (formerFueled r.both) == s!"duplicate {r.name}" &&
  describe (formerFueled r.reversed) == s!"duplicate {r.name}"

-- The frozen bodies gave what the first declaration alone gives, in either order: the refusal is neither selection.
#guard refused.all fun r =>
  describe (historical r.both) == describe (runResult r.firstOnly) &&
  describe (historical r.reversed) == describe (runResult r.secondOnly) &&
  describe (runResult r.firstOnly) != describe (runResult r.secondOnly) &&
  !(describe (historical r.both)).startsWith "duplicate"

-- The exact outcomes of the first use, on each evaluator.
#guard describe (runResult (refused.head!).both) == "duplicate D"
#guard describe (historical (refused.head!).both) == "ok 1"
#guard describe (historical (refused.head!).reversed) == "ok 2"

-- A zero-supply member invocation can publish its result. A duplicate is refused before that call: at admission, and
-- behind the former admission by the selection.
#guard Id.run do
  let callD := fun members => describe (runResult (program members [] (.dotCall (.resolve "Mid") "D" (some []))))
  let formerCallD := fun members => describe (formerFueled (program members [] (.dotCall (.resolve "Mid") "D" (some []))))
  let first := const "D" 1
  let second := const "D" 2
  return callD [first, second] == "duplicate D" && callD [second, first] == "duplicate D" &&
    formerCallD [first, second] == "duplicate D" && formerCallD [second, first] == "duplicate D" &&
    callD [first] == "ok 1" && callD [second] == "ok 2"

-- Two declarations that would each fail: the refusal comes before either runs; the frozen bodies ran the first.
#guard describe (runResult (refused[9]!).both) == "duplicate D"
#guard describe (formerFueled (refused[9]!).both) == "duplicate D"
#guard describe (historical (refused[9]!).both) == "div0"
#guard describe (historical (refused[9]!).reversed) == "unknownName Nope"

/-! ## An alias target: behind the former admission the static walk refuses on both evaluators -/

def aliasTarget (mid : List PropDef) : Expr := program mid [aliasOf "A" midD] (.resolve "A")

#guard describe (runResult (aliasTarget [const "D" 1, const "D" 2])) == "duplicate D"
#guard describe (formerFueled (aliasTarget [const "D" 1, const "D" 2])) == "duplicate D"
#guard describe (historical (aliasTarget [const "D" 1, const "D" 2])) == "duplicate D"
#guard describe (runResult (aliasTarget [const "D" 1])) == "ok 1"

/-! ## The controls: the same outcome on both evaluators behind the former admission -/

/-- A control, its outcome behind the former admission and its outcome under the duplicate name rule. -/
def controls : List (Expr × String × String) := [
  (program [const "D" 1] [] midD, "ok 1", "ok 1"),
  (program [const "D" 1, const "D" 2, const "E" 5] [] (.dotCall (.resolve "Mid") "E" none), "ok 5", "duplicate D"),
  (program [const "E" 1, const "E" 2, const "D" 5] [] midD, "ok 5", "duplicate E"),
  (program [const "E" 1, const "E" 2] [privateProp "D" (alg ["r"] [] [] [.num 999])] midD, "ok 999", "duplicate E"),
  (program [const "D" 1, const "D" 2] [privateProp "F" (alg ["a", "b"] [] [] [.param "b"])]
    (.call (.resolve "F") [midD, .num 5]), "ok 5", "duplicate D")
]

#guard controls.all fun (e, former, now) =>
  describe (formerFueled e) == former && describe (historical e) == former &&
  describe (runResult e) == now && describe (fueled e) == now

/-! ## The theorems' axioms -/

/-- info: 'KatLang.DotMemberDuplicateRefusal.selectDotEdge_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.DotMemberDuplicateRefusal.selectDotEdge_refuses

/-- info: 'KatLang.DotMemberDuplicateRefusal.selectDotEdge_eq_historical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.DotMemberDuplicateRefusal.selectDotEdge_eq_historical

/-- info: 'KatLang.DotMemberDuplicateRefusal.evalDotCallCounted_eq_historical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.DotMemberDuplicateRefusal.evalDotCallCounted_eq_historical

/-- info: 'KatLang.DotMemberDuplicateRefusal.Witness.decisions_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.DotMemberDuplicateRefusal.Witness.decisions_differ

/-- info: 'KatLang.DotMemberDuplicateRefusal.Witness.walks_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.DotMemberDuplicateRefusal.Witness.walks_differ

end KatLang.DotMemberDuplicateRefusalGuards
