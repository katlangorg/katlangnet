import KatLangArityLaws.DotMemberDuplicateRefusalGuards

open KatLang KatLang.EvaluatorCore

/-!
# Guards: an `open` target's step through a member its receiver declares twice (ledger E-39)

Host-built programs whose `Mid` declares a member twice under an `open` target. `Mid = { members / 0 }` is a property
of the root beside the program's other declarations; an `open` target reads `Mid` through its structure and never
enters its body. The program's row `P` is a name only the opened member provides, so the lookup consults the root's
`open` list. Each program runs on the compiled production evaluator (`runResult`) and on the production fuel
evaluator behind the same admission (`fueled`).

* THE RULE. Admission refuses every program whose `Mid` declares a name twice with `duplicateProperty` naming it,
  before any row runs and in either declaration order: a written dotted step (`open Mid.D`, an inner step
  `open Mid.D.Q`, a step below a unique one `open Mid.U.D`, a member spelled `Algorithm`), a member step of a crossed
  reference's static path (`A = Mid.D` with `open A`, an inner step, a reference reached by a name run, a reference
  crossed by a written step's receiver, a member spelled `Algorithm`), a target beside a sibling target or under a
  farther level that provides the name, and two declarations that would each fail. The controls, which select only a
  unique name beside the duplicate or never consult the `open` list, are refused too.
* THE REFUSAL IS NEITHER SELECTION. Each declaration alone gives its own outcome, and the two outcomes differ. The
  outcomes also show the order of a step's checks: the builtin refusal, the visibility check, the access check.
* THE STEPS, run directly. The written resolution (`resolveAlgForOpen`) and a reference path's walk
  (`openNavigateWith`) select the member their step names; a builtin head is refused as a builtin; an `.Algorithm`
  miss is the runtime link, which provides no `P`.
-/

namespace KatLang.OpenStepDuplicateRefusalGuards

open KatLang.DotMemberDuplicateRefusalGuards (runVia fuel innermost)

/-! ## The runs -/

/-- The production fuel evaluator's run. -/
def fueled (e : Expr) : Except Error Result := runVia (evalFuel fuel) e

/-- An outcome, by its value or its innermost error. -/
def describe : Except Error Result → String
  | .ok (.atom n) => s!"ok {n}"
  | .ok _ => "ok (not an atom)"
  | .error e =>
    match innermost e with
    | .duplicateProperty n => s!"duplicate {n}"
    | .divByZero => "div0"
    | .unknownName n => s!"unknownName {n}"
    | .unknownProperty _ n => s!"unknownProperty {n}"
    | .notPublicProperty _ n => s!"notPublic {n}"
    | .illegalInOpen _ => "illegalInOpen"
    | .illegalInEval _ => "illegalInEval"
    | .localOnlyProperty _ n _ _ => s!"localOnly {n}"
    | .ambiguousOpen n _ => s!"ambiguousOpen {n}"
    | .fuelExhausted => "incomplete"
    | _ => "other error"

/-- A resolved target by the value its `P` declares, or its innermost error. -/
def describeTarget : Except Error (Algorithm × List OpenAdmission) → String
  | .ok (a, _) =>
    match Algorithm.lookupPropDefAny? a "P" with
    | some p =>
      match p.alg.output with
      | [.num v] => s!"selects {v}"
      | _ => "selects (no value)"
    | none => "selects (no P)"
  | .error e => describe (.error e)

/-- A walk's end, by the value its `P` declares, the runtime link, or its innermost error. -/
def describeWalk : Except Error (Option Algorithm × List OpenAdmission) → String
  | .ok (some a, walked) => describeTarget (.ok (a, walked))
  | .ok (none, _) => "runtime link"
  | .error e => describeTarget (.error e)

/-! ## The programs -/

def const (name : Ident) (n : Int) : PropDef := privateProp name (alg [] [] [] [.num n])

/-- `public name = { public P = v / 0 }`: a provider of `P`. -/
def provider (name : Ident) (v : Int) : PropDef := publicProp name (alg [] [] [publicProp "P" (alg [] [] [] [.num v])] [.num 0])

/-- `public name = { public Q = { public P = v / 0 } / 0 }`: a receiver stepped through to `Q`. -/
def holder (name : Ident) (v : Int) : PropDef := publicProp name (alg [] [] [provider "Q" v] [.num 0])

/-- The written path `Mid.steps…`. -/
def path (steps : List Ident) : Expr := steps.foldl (fun receiver step => .dotCall receiver step none) (.resolve "Mid")

/-- An alias `name = target`. -/
def aliasOf (name : Ident) (target : Expr) : PropDef := privateProp name (.alias none [] [] target none true)

/-- The root algorithm `{ open opens / Mid = { mid / 0 } / more / row }`. -/
def root (opens : List Expr) (mid more : List PropDef) (row : Expr) : Algorithm :=
  alg [] opens (privateProp "Mid" (alg [] [] mid [.num 0]) :: more) [row]

/-- The program over `root`. -/
def program (opens : List Expr) (mid more : List PropDef) (row : Expr) : Expr := .algorithmExpr (root opens mid more row)

/-- A refused target: the duplicated name, the program over a list of `Mid`'s declarations, and the outcomes of its
    first and its second declaration alone. -/
structure Refused where
  name : Ident
  build : List PropDef → Expr
  first : PropDef
  second : PropDef
  firstOutcome : String
  secondOutcome : String

instance : Inhabited Refused :=
  ⟨{ name := "", build := fun _ => .num 0, first := const "D" 0, second := const "D" 0, firstOutcome := "",
     secondOutcome := "" }⟩

def Refused.both (r : Refused) : Expr := r.build [r.first, r.second]
def Refused.reversed (r : Refused) : Expr := r.build [r.second, r.first]
def Refused.firstOnly (r : Refused) : Expr := r.build [r.first]
def Refused.secondOnly (r : Refused) : Expr := r.build [r.second]

def refused : List Refused := [
  -- a written dotted step: the last step, an inner step, a step below a unique one, a member spelled `Algorithm`
  { name := "D", build := fun mid => program [path ["D"]] mid [] (.resolve "P"),
    first := provider "D" 1, second := provider "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  { name := "D", build := fun mid => program [path ["D", "Q"]] mid [] (.resolve "P"),
    first := holder "D" 1, second := holder "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  { name := "D", build := fun mid => program [path ["U", "D"]] [publicProp "U" (alg [] [] mid [.num 0])] [] (.resolve "P"),
    first := provider "D" 1, second := provider "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  { name := "Algorithm", build := fun mid => program [path ["Algorithm"]] mid [] (.resolve "P"),
    first := provider "Algorithm" 1, second := provider "Algorithm" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  -- before the builtin and the visibility check of a written step
  { name := "D", build := fun mid => program [path ["D"]] mid [] (.resolve "P"),
    first := publicProp "D" (.builtin .countBuiltin), second := provider "D" 2,
    firstOutcome := "illegalInOpen", secondOutcome := "ok 2" },
  { name := "D", build := fun mid => program [path ["D"]] mid [] (.resolve "P"),
    first := privateProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), second := provider "D" 2,
    firstOutcome := "notPublic D", secondOutcome := "ok 2" },
  -- a crossed reference's member step: the reference opened, an inner step, after a name run, crossed by a written step
  { name := "D", build := fun mid => program [.resolve "A"] mid [aliasOf "A" (path ["D"])] (.resolve "P"),
    first := provider "D" 1, second := provider "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  { name := "D", build := fun mid => program [.resolve "A"] mid [aliasOf "A" (path ["D", "Q"])] (.resolve "P"),
    first := holder "D" 1, second := holder "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  { name := "D", build := fun mid => program [.resolve "B"] mid [aliasOf "A" (path ["D"]), aliasOf "B" (.resolve "A")]
      (.resolve "P"),
    first := provider "D" 1, second := provider "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  { name := "D", build := fun mid => program [.dotCall (.resolve "A") "Q" none] mid [aliasOf "A" (path ["D"])] (.resolve "P"),
    first := holder "D" 1, second := holder "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  -- a member spelled `Algorithm` on a crossed step: refused, not the runtime link a miss is
  { name := "Algorithm", build := fun mid => program [.resolve "A"] mid [aliasOf "A" (path ["Algorithm"])] (.resolve "P"),
    first := provider "Algorithm" 1, second := provider "Algorithm" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  -- before the access check of a crossed step
  { name := "D", build := fun mid => program [.resolve "A"] mid [aliasOf "A" (path ["D"])] (.resolve "P"),
    first := { name := "D", alg := alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0], isPublic := true,
               exposure := .localConditional },
    second := provider "D" 2, firstOutcome := "localOnly D", secondOutcome := "ok 2" },
  -- no fallback to a sibling target's provider of the name (`open Other, Mid.D`: the second `D` alone provides no `P`,
  -- so `Other` alone would provide it) or to a farther level's provider of the name
  { name := "D", build := fun mid => program [.resolve "Other", path ["D"]] mid
      [privateProp "Other" (alg [] [] [publicProp "P" (alg [] [] [] [.num 999])] [.num 0])] (.resolve "P"),
    first := provider "D" 1, second := publicProp "D" (alg [] [] [publicProp "Z" (alg [] [] [] [.num 2])] [.num 0]),
    firstOutcome := "ambiguousOpen P", secondOutcome := "ok 999" },
  { name := "D", build := fun mid => program [.resolve "Other"] mid
      [privateProp "Other" (alg [] [] [publicProp "P" (alg [] [] [] [.num 999])] [.num 0]),
       privateProp "Inner" (alg [] [.resolve "A"] [] [.resolve "P"]), aliasOf "A" (path ["D"])] (.resolve "Inner"),
    first := provider "D" 1, second := provider "D" 2, firstOutcome := "ok 1", secondOutcome := "ok 2" },
  -- two declarations whose `P` would each fail: refused before either runs
  { name := "D", build := fun mid => program [path ["D"]] mid [] (.resolve "P"),
    first := publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.binary .div (.num 1) (.num 0)])] [.num 0]),
    second := publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.resolve "Nope"])] [.num 0]),
    firstOutcome := "div0", secondOutcome := "unknownName Nope" }
]

/-! ## The refusal -/

-- Both orders are refused at admission, naming the member, on both evaluators.
#guard refused.all fun r =>
  describe (runResult r.both) == s!"duplicate {r.name}" &&
  describe (runResult r.reversed) == s!"duplicate {r.name}" &&
  describe (fueled r.both) == s!"duplicate {r.name}" &&
  describe (fueled r.reversed) == s!"duplicate {r.name}"

-- Each declaration alone gives its own outcome, and the two differ: the refusal is neither selection.
#guard refused.all fun r =>
  describe (runResult r.firstOnly) == r.firstOutcome &&
  describe (runResult r.secondOnly) == r.secondOutcome &&
  describe (fueled r.firstOnly) == r.firstOutcome &&
  describe (fueled r.secondOnly) == r.secondOutcome &&
  r.firstOutcome != r.secondOutcome

/-! ## The steps, run directly -/

/-- The context a root's `open` list is resolved in, for a direct resolution. -/
def under (a : Algorithm) : EvalCtx := EvalCtx.empty.push a

def resolveWritten (target : Expr) (mid more : List PropDef) : String :=
  describeTarget (runEvalM (resolveAlgForOpen target (under (root [target] mid more (.resolve "P")))))

-- A written step selects the member it names, whatever else the receiver declares.
#guard resolveWritten (path ["E"]) [provider "D" 1, provider "D" 2, provider "E" 5] [] == "selects 5"
-- A builtin head is refused as a builtin.
#guard resolveWritten (.resolve "C") [] [privateProp "C" (.builtin .countBuiltin)] == "illegalInOpen"

/-- A reference path's walk from `Mid` over its own structure. -/
def walk (members : List PropDef) (steps : List Ident) : String :=
  let mid := alg [] [] members [.num 0]
  let structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission) := fun value => pure (value, [])
  describeWalk (runEvalM (openNavigateWith structureOf EvalCtx.empty (.unknownName "Mid") mid "Mid" steps))

-- An `.Algorithm` miss is the runtime link.
#guard walk [provider "E" 1, provider "E" 2] ["Algorithm"] == "runtime link"

/-! ## The controls: the duplicate is refused wherever it is declared -/

/-- A control: the program over a placement of two declarations of one name, and the outcome of the program without
    the second one. -/
def controls : List ((List PropDef → Expr) × PropDef × PropDef × String) := [
  (fun mid => program [path ["E"]] (mid ++ [provider "E" 5]) [] (.resolve "P"), provider "D" 1, provider "D" 2, "ok 5"),
  (fun mid => program [.resolve "A"] (mid ++ [provider "E" 5]) [aliasOf "A" (path ["E"])] (.resolve "P"),
    provider "D" 1, provider "D" 2, "ok 5"),
  (fun mid => program [path ["D"]] (mid ++ [provider "D" 5]) [] (.resolve "P"), provider "E" 1, provider "E" 2, "ok 5"),
  (fun mid => program [.resolve "A"] (mid ++ [provider "D" 5]) [aliasOf "A" (path ["D"])] (.resolve "P"),
    provider "E" 1, provider "E" 2, "ok 5"),
  (fun mid => program [path ["D"]] mid [] (.resolve "P"), provider "E" 1, provider "E" 2, "unknownProperty D"),
  (fun mid => program [.resolve "A"] mid [aliasOf "A" (path ["D"])] (.resolve "P"), provider "E" 1, provider "E" 2,
    "illegalInEval"),
  (fun mid => program [.resolve "A"] mid [aliasOf "A" (path ["Algorithm"])] (.resolve "P"), provider "E" 1, provider "E" 2,
    "unknownName P"),
  (fun mid => program [path ["D"]] mid [] (.num 5), provider "D" 1, provider "D" 2, "ok 5"),
  (fun mid => program [path ["D"]] mid [const "P" 7] (.resolve "P"), provider "D" 1, provider "D" 2, "ok 7")
]

-- With one declaration each control gives its own outcome, whichever declaration it keeps.
#guard controls.all fun (build, first, second, expected) =>
  describe (runResult (build [first])) == expected && describe (runResult (build [second])) == expected

-- The rule refuses each control, in both orders, for the name its `Mid` declares twice.
#guard controls.all fun (build, first, second, _) =>
  first.name == second.name &&
  describe (runResult (build [first, second])) == s!"duplicate {first.name}" &&
  describe (runResult (build [second, first])) == s!"duplicate {first.name}" &&
  describe (fueled (build [first, second])) == s!"duplicate {first.name}" &&
  describe (fueled (build [second, first])) == s!"duplicate {first.name}"

end KatLang.OpenStepDuplicateRefusalGuards
