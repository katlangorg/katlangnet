import KatLangArityLaws.OpenStepDuplicateRefusal
import KatLangArityLaws.DotMemberDuplicateRefusalGuards
import KatLangArityLaws.OpenTargetHeadPrecheck

open KatLang KatLang.EvaluatorCore

/-!
# Guards: an `open` target's step through a member its receiver declares twice (ledger E-39)

Host-built programs whose `Mid` declares a member twice under an `open` target. `Mid = { members / 0 }` is a property
of the root beside the program's other declarations; an `open` target reads `Mid` through its structure and never
enters its body. The program's row `P` is a name only the opened member provides, so the lookup consults the root's
`open` list. Each program runs on the compiled production evaluator (`runResult`), on the production fuel evaluator
(`DotMemberDuplicateRefusalGuards.runVia` over `evalFuel`) and, behind the admission as it stood before the duplicate
name rule, on the production fuel evaluator again (`DotMemberDuplicateRefusalGuards.runViaFormer`).

* THE RULE (owner decision 2026-12-10, option A-1). Admission refuses every program whose `Mid` declares a name twice
  with `duplicateProperty` naming it, before any row runs: every target below, in either order, and the controls,
  which all hold a duplicate.
* THE STEP'S OWN VERDICT (`memberDuplicate?` in `resolveAlgForOpen` and `openNavigateWith`), which no admitted program
  is expected to reach. Behind the former admission, where `Mid` declares the stepped member twice, the target is refused with
  `duplicateProperty` naming the member, in either declaration order: a written dotted step (`open Mid.D`, an inner
  step `open Mid.D.Q`, a step below a unique one `open Mid.U.D`, a member spelled `Algorithm`, before the builtin and
  the visibility check) and a member step of a crossed reference's static path (`A = Mid.D` with `open A`, an inner
  step, a reference reached by a name run, a reference crossed by a written step's receiver, a member spelled
  `Algorithm`, before the access check). The refused target ends the lookup: neither a sibling target of the same
  `open` list nor a farther level's `open` provides the name instead, and two declarations that would each fail are
  refused before either runs. Each refused program's first declaration alone and second declaration alone give
  different outcomes.
* THE FROZEN STEPS selected the FIRST declaration: the frozen resolution (`historicalResolveAlgForOpen`) and walk
  (`historicalOpenNavigateWith`) select it in either order where the current ones refuse. The frozen resolution walks a
  crossed reference through the current structure `openStructure`, so it refuses a step below `A = Mid.D` too.
* THE HEAD comes first: a target whose head the nearest declaring level declares twice is refused for the head even
  when the stepped member is declared twice too (`openTargetHeadDuplicate?`), and the arm-checked placement of
  `OpenTargetHeadPrecheck.lean` refuses the duplicated step as `resolveOpen` does.
* THE CONTROLS give one outcome in both orders behind the former admission: a unique `E` beside two `D`s, a unique `D`
  beside two `E`s, a miss beside two `E`s on a written step and on a crossed one, an `.Algorithm` miss (the runtime
  link, which provides no `P`), an `open` list that is never consulted and an own declaration of the name. The rule
  refuses each for the name `Mid` declares twice.
-/

namespace KatLang.OpenStepDuplicateRefusalGuards

open KatLang.DotMemberDuplicateRefusalGuards (runVia runViaFormer fuel innermost)
open KatLang.OpenStepDuplicateRefusal (historicalOpenNavigateWith historicalResolveAlgForOpen)

/-! ## The runs -/

/-- The production fuel evaluator's run. -/
def fueled (e : Expr) : Except Error Result := runVia (evalFuel fuel) e

/-- The production fuel evaluator's run behind the former admission: the `open` steps' own verdict. -/
def formerFueled (e : Expr) : Except Error Result := runViaFormer (evalFuel fuel) e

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
  | .error e =>
    match innermost e with
    | .duplicateProperty n => s!"duplicate {n}"
    | _ => "other error"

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

-- Behind the former admission the `open` step refuses both orders itself, naming the member.
#guard refused.all fun r =>
  describe (formerFueled r.both) == s!"duplicate {r.name}" &&
  describe (formerFueled r.reversed) == s!"duplicate {r.name}"

-- Each declaration alone gives its own outcome, and the two differ: the refusal is neither selection.
#guard refused.all fun r =>
  describe (runResult r.firstOnly) == r.firstOutcome &&
  describe (runResult r.secondOnly) == r.secondOutcome &&
  describe (fueled r.firstOnly) == r.firstOutcome &&
  describe (fueled r.secondOnly) == r.secondOutcome &&
  r.firstOutcome != r.secondOutcome

/-! ## The frozen steps selected the first declaration -/

/-- The context a root's `open` list is resolved in, for a direct resolution. -/
def under (a : Algorithm) : EvalCtx := EvalCtx.empty.push a

def resolveWritten (target : Expr) (mid more : List PropDef) : String :=
  describeTarget (runEvalM (resolveAlgForOpen target (under (root [target] mid more (.resolve "P")))))

def resolveWrittenHistorically (target : Expr) (mid more : List PropDef) : String :=
  describeTarget (runEvalM (historicalResolveAlgForOpen target (under (root [target] mid more (.resolve "P")))))

-- A written step: refused by the current resolution; the frozen one selected the first declaration in either order.
#guard resolveWritten (path ["D"]) [provider "D" 1, provider "D" 2] [] == "duplicate D"
#guard resolveWritten (path ["D"]) [provider "D" 2, provider "D" 1] [] == "duplicate D"
#guard resolveWrittenHistorically (path ["D"]) [provider "D" 1, provider "D" 2] [] == "selects 1"
#guard resolveWrittenHistorically (path ["D"]) [provider "D" 2, provider "D" 1] [] == "selects 2"
#guard resolveWritten (path ["D", "Q"]) [holder "D" 1, holder "D" 2] [] == "duplicate D"
#guard resolveWrittenHistorically (path ["D", "Q"]) [holder "D" 1, holder "D" 2] [] == "selects 1"
#guard resolveWrittenHistorically (path ["D", "Q"]) [holder "D" 2, holder "D" 1] [] == "selects 2"

-- A unique member: the current and the frozen resolution agree.
#guard resolveWritten (path ["E"]) [provider "D" 1, provider "D" 2, provider "E" 5] [] == "selects 5"
#guard resolveWrittenHistorically (path ["E"]) [provider "D" 1, provider "D" 2, provider "E" 5] [] == "selects 5"

-- A step whose receiver crosses `A = Mid.D` walks it through the current structure: the frozen resolution refuses too.
#guard resolveWritten (.dotCall (.resolve "A") "Q" none) [holder "D" 1, holder "D" 2] [aliasOf "A" (path ["D"])] ==
  "duplicate D"
#guard resolveWrittenHistorically (.dotCall (.resolve "A") "Q" none) [holder "D" 1, holder "D" 2] [aliasOf "A" (path ["D"])] ==
  "duplicate D"

/-- A reference path's walk from `Mid` over its own structure. -/
def walk (current : Bool) (members : List PropDef) (steps : List Ident) : String :=
  let mid := alg [] [] members [.num 0]
  let structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission) := fun value => pure (value, [])
  describeWalk (runEvalM (if current then openNavigateWith structureOf EvalCtx.empty (.unknownName "Mid") mid "Mid" steps
    else historicalOpenNavigateWith structureOf EvalCtx.empty (.unknownName "Mid") mid "Mid" steps))

-- A crossed reference's step: refused by the current walk; the frozen one selected the first declaration.
#guard walk true [provider "D" 1, provider "D" 2] ["D"] == "duplicate D"
#guard walk true [provider "D" 2, provider "D" 1] ["D"] == "duplicate D"
#guard walk false [provider "D" 1, provider "D" 2] ["D"] == "selects 1"
#guard walk false [provider "D" 2, provider "D" 1] ["D"] == "selects 2"
#guard walk true [holder "D" 1, holder "D" 2] ["D", "Q"] == "duplicate D"
#guard walk false [holder "D" 1, holder "D" 2] ["D", "Q"] == "selects 1"
-- An `.Algorithm` miss is the runtime link on both; a duplicated `Algorithm` member is refused by the current walk.
#guard walk true [provider "E" 1, provider "E" 2] ["Algorithm"] == "runtime link"
#guard walk false [provider "E" 1, provider "E" 2] ["Algorithm"] == "runtime link"
#guard walk true [provider "Algorithm" 1, provider "Algorithm" 2] ["Algorithm"] == "duplicate Algorithm"
#guard walk false [provider "Algorithm" 1, provider "Algorithm" 2] ["Algorithm"] == "selects 1"

/-! ## The head comes first -/

/-- A host level that declares `Mid` twice, each declaring `D` twice, or once (`single`); the context of a head
    algorithm under it. -/
def hostLevel (twice : Bool) : ScopeCtx :=
  let mid := privateProp "Mid" (alg [] [] [provider "D" 1, provider "D" 2] [.num 0])
  .mk none [] [] (if twice then [mid, mid] else [mid]) [] [] none (some (.host 1))

def underHost (twice : Bool) : EvalCtx := EvalCtx.empty.push (Algorithm.mk (some (hostLevel twice)) [] [] [] [.num 0])

#guard describeTarget (runEvalM (resolveOpen (path ["D"]) (underHost true))) == "duplicate Mid"
#guard describeTarget (runEvalM (resolveOpen (path ["D"]) (underHost false))) == "duplicate D"
-- The arm-checked placement (C#'s until the duplicate name rule) refuses the head and the step as `resolveOpen` does.
#guard describeTarget (runEvalM (OpenTargetHeadPrecheck.resolveOpenArmChecked (path ["D"]) (underHost true))) ==
  "duplicate Mid"
#guard describeTarget (runEvalM (OpenTargetHeadPrecheck.resolveOpenArmChecked (path ["D"]) (underHost false))) ==
  "duplicate D"

/-! ## The controls: one outcome in both orders behind the former admission -/

/-- A control: the program over a placement of two declarations of one name, and its outcome behind the former
    admission. -/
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

#guard controls.all fun (build, first, second, expected) =>
  describe (formerFueled (build [first, second])) == expected && describe (formerFueled (build [second, first])) == expected

-- The rule refuses each control, in both orders, for the name its `Mid` declares twice.
#guard controls.all fun (build, first, second, _) =>
  first.name == second.name &&
  describe (runResult (build [first, second])) == s!"duplicate {first.name}" &&
  describe (runResult (build [second, first])) == s!"duplicate {first.name}" &&
  describe (fueled (build [first, second])) == s!"duplicate {first.name}" &&
  describe (fueled (build [second, first])) == s!"duplicate {first.name}"

/-! ## The theorems' axioms -/

/-- info: 'KatLang.OpenStepDuplicateRefusal.openNavigateWith_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.OpenStepDuplicateRefusal.openNavigateWith_refuses

/-- info: 'KatLang.OpenStepDuplicateRefusal.resolveAlgForOpen_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.OpenStepDuplicateRefusal.resolveAlgForOpen_refuses

/-- info: 'KatLang.OpenStepDuplicateRefusal.openNavigateWith_eq_historical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.OpenStepDuplicateRefusal.openNavigateWith_eq_historical

/-- info: 'KatLang.OpenStepDuplicateRefusal.openNavigateWith_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.OpenStepDuplicateRefusal.openNavigateWith_run

/-- info: 'KatLang.OpenStepDuplicateRefusal.resolveAlgForOpen_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.OpenStepDuplicateRefusal.resolveAlgForOpen_run

/-- info: 'KatLang.OpenStepDuplicateRefusal.Witness.walks_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.OpenStepDuplicateRefusal.Witness.walks_differ

/-- info: 'KatLang.OpenStepDuplicateRefusal.Witness.resolutions_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.OpenStepDuplicateRefusal.Witness.resolutions_differ

end KatLang.OpenStepDuplicateRefusalGuards
