import KatLang

-- On-demand controls of the Lean-model mutation campaign (scripts/run-lean-model-mutants.ps1). The
-- runner elaborates this module against the unmodified model, where every guard must pass, and
-- against every mutant, and the catalog names the cases that must then fail (`Witnesses`). A case is
-- named by the `-- <id>: <text>` comment line directly above its guard; a line of prose above that
-- one must not have the same form (the runner's Get-GuardCases states the rule). The four
-- differential corpora are measured separately.
-- This module imports the model alone, so it elaborates against every mutant that builds: a guard
-- module that imports theorems about the edited definition does not.
--
-- The first five guards are the witnesses of gaps G1 and G2, written while no corpus program killed
-- those mutants (LanguageSpec cases kill both since 2026-11-22).
namespace LeanMutationWitnesses
open KatLang

def tick : Expr := .call (.resolve "tick") []
def divZero : Expr := .binary .div (.num 1) (.num 0)

def prefixProgram (count : Expr) (args : List Expr) : Expr :=
  let body := algWithParameters [{ name := "xs", kind := .collecting }] [] []
    [.dotCall (.param "xs") "take" (some [count])]
  .algorithmExpr (alg [] [] [privateProp "Prefix" body] [.call (.resolve "Prefix") args])

def gives (program : Expr) (expected : Result) : Bool :=
  match runResult program with
  | .ok value => value == expected
  | .error _ => false

def typeFailure : Error → Bool
  | .withContext _ inner => typeFailure inner
  | .typeMismatch _ => true
  | _ => false

-- take_zero_skips_failing_first: Prefix(*xs) = xs.take(0) / Prefix(1 / 0)
#guard gives (prefixProgram (.num 0) [divZero]) (.listValue [])

-- take_count_ticks_before_first_element: Prefix(*xs) = xs.take(tick()) / Prefix(tick(), tick())
#guard gives (prefixProgram tick [tick, tick]) (.listValue [.atom 2])

-- take_count_failure_outranks_first_element: Prefix(*xs) = xs.take('a' + 1) / Prefix(1 / 0)
#guard match runResult (prefixProgram (.binary .add (.stringLiteral "a") (.num 1)) [divZero]) with
  | .error err => typeFailure err
  | .ok _ => false

-- The three properties are the parser's lowering of a two-target deconstruction.
def deconstruction (a b : String) (rhs rows : List Expr) : Expr :=
  let source := "$deconstruct$0"
  let projection := fun name =>
    let helper := algWithParameterPatterns [.unpacking [.capture { name := a }, .capture { name := b }]]
      [] [] [.param name]
    privateProp name (alg [] [] [] [.call (.algorithmExpr helper) [.resolve source]])
  .algorithmExpr (alg [] [] [privateProp source (alg [] [] [] rhs), projection a, projection b] rows)

-- decon_target_call_twice: a, b = tick(), 20 / a(), a(), b
#guard match runResultWithState (deconstruction "a" "b" [tick, .num 20]
    [.call (.resolve "a") [], .call (.resolve "a") [], .resolve "b"]) with
  | .ok (value, state) => value == .sequenceValue [.atom 1, .atom 1, .atom 20] && state.tickCounter == 1
  | .error _ => false

-- decon_target_call_after_read: p, q = tick(), tick() / p, p(), q
#guard gives (deconstruction "p" "q" [tick, tick] [.resolve "p", .call (.resolve "p") [], .resolve "q"])
  (.sequenceValue [.atom 1, .atom 1, .atom 2])

-- ---------------------------------------------------------------------------------------------
-- Ordered evaluation (added 2026-12-03): comparison chains, `map`, NEED-04 and postfix selection.
-- Each guard runs a whole program through the public run and reads the outcome TOGETHER WITH the
-- `tick()` counter of the exit state, also when the run fails, so it pins which demands ran.
-- ---------------------------------------------------------------------------------------------

def sub (a b : Expr) : Expr := .binary .sub a b
def chain (first : Expr) (links : List (ComparisonOp × Expr)) : Expr :=
  .comparison first (links.map fun (op, operand) => { op := op, operand := operand })
def programOf (props : List PropDef) (rows : List Expr) : Expr := .algorithmExpr (alg [] [] props rows)

def runTicks (program : Expr) : Except Error Result × Nat :=
  match (runResultM program).runState EvalState.empty with
  | (outcome, state) => (outcome, state.tickCounter)

def givesTicks (program : Expr) (expected : Result) (ticks : Nat) : Bool :=
  match runTicks program with
  | (.ok value, n) => value == expected && n == ticks
  | (.error _, _) => false

def badIndexFailure : Error → Bool
  | .withContext _ inner => badIndexFailure inner
  | .badIndex => true
  | _ => false

def atoms (xs : List Int) : Result := .sequenceValue (xs.map Result.atom)

-- compare_chain_operands_once: 0 < tick() < tick()
#guard givesTicks (programOf [] [chain (.num 0) [(.lt, tick), (.lt, tick)]]) (.bool true) 2

-- compare_chain_evaluates_past_false_link: 2 < 1 < tick()
#guard givesTicks (programOf [] [chain (.num 2) [(.lt, .num 1), (.lt, tick)]]) (.bool false) 1

-- map_callbacks_in_collection_order: F(x) = x * 10 + tick() / [1, 2].map(F)
#guard givesTicks (programOf
    [privateProp "F" (alg ["x"] [] [] [.binary .add (.binary .mul (.param "x") (.num 10)) tick])]
    [.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [.resolve "F"])]) (.listValue [.atom 11, .atom 22]) 2

def same (body : Expr) : PropDef := privateProp "Same" (alg ["x", "x"] [] [] [body])

-- need04_anchor_value_before_pending: Same(x, x) = x / P = tick() * 0 + 5 / Same(P, tick() + 4)
#guard givesTicks (programOf
    [privateProp "P" (alg [] [] [] [.binary .add (.binary .mul tick (.num 0)) (.num 5)]), same (.param "x")]
    [.call (.resolve "Same") [.resolve "P", .binary .add tick (.num 4)]]) (.atom 5) 2

-- need04_reference_group_demands_no_value: Same(x, x) = 0 / P = tick() / Same(P, P)
#guard givesTicks (programOf [privateProp "P" (alg [] [] [] [tick]), same (.num 0)]
    [.call (.resolve "Same") [.resolve "P", .resolve "P"]]) (.atom 0) 0

-- The selection cases are the EFFECTFUL and OUT OF RANGE cases of
-- `lean/KatLangArityLaws/SelectionLoopGuards.lean`, one per receiver kind of the `.index` arm, with
-- their fixtures restated over the model alone: that module imports the selection theorems, which
-- do not build against a model whose loop is changed.

-- select_list_selectors_in_order: the list [tick(), tick()] indexed by [tick(), tick() - 3]
#guard givesTicks (programOf [] [.index (.listLiteral [tick, tick]) [tick, sub tick (.num 3)]]) (atoms [2, 4]) 4

-- select_stops_before_later_selector: the list [tick(), tick()] indexed by [5, tick()]
#guard match runTicks (programOf [] [.index (.listLiteral [tick, tick]) [.num 5, tick]]) with
  | (.error err, ticks) => badIndexFailure err && ticks == 0
  | (.ok _, _) => false

-- select_filter_selectors_in_order: Big(n) = tick() > 0 and n > 2 / F = [1, 2, 3, 4].filter(Big) / F[tick() - 1, tick() - 4]
#guard givesTicks (programOf
    [privateProp "Big" (alg ["n"] [] [] [.binary .and (chain tick [(.gt, .num 0)]) (chain (.param "n") [(.gt, .num 2)])]),
     privateProp "F" (alg [] [] [] [.dotCall (.listLiteral [.num 1, .num 2, .num 3, .num 4]) "filter" (some [.resolve "Big"])])]
    [.index (.resolve "F") [sub tick (.num 1), sub tick (.num 4)]]) (atoms [3, 4]) 6

-- select_view_selectors_in_order: Capture(meta op) = op / Add(a, b) = a + b / R = Capture(Add(tick(), tick())) / R.Arguments[tick(), tick() - 2]
#guard givesTicks (programOf
    [privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]),
     privateProp "Add" (alg ["a", "b"] [] [] [.binary .add (.param "a") (.param "b")]),
     privateProp "R" (alg [] [] [] [.call (.resolve "Capture") [.call (.resolve "Add") [tick, tick]]])]
    [.index (.dotCall (.resolve "R") "Arguments" none) [tick, sub tick (.num 2)]]) (atoms [2, 2]) 3

-- select_collector_selectors_in_order: Pick(*xs) = xs[tick(), tick() - 2] / Pick(tick(), tick())
#guard givesTicks (programOf
    [privateProp "Pick" (algWithParameters [{ name := "xs", kind := .collecting }] [] []
      [.index (.param "xs") [tick, sub tick (.num 2)]])]
    [.call (.resolve "Pick") [tick, tick]]) (atoms [2, 2]) 3

-- ---------------------------------------------------------------------------------------------
-- The structural parent declaration search (added 2026-12-03). The chain and the direct guards are
-- those of `lean/KatLangArityLaws/ParentPropertyLookupGuards.lean`, restated over the model alone:
-- that module imports the old/new equations, which do not build against a model whose walk is
-- changed. Identity slots tell the levels and the duplicate declarations apart.
-- ---------------------------------------------------------------------------------------------

def lvl (props : List PropDef) (parent : Option ScopeCtx := none) (id : Option PropertyIdentity := none)
    (params : List Ident := []) (act : Option Nat := none) (branches : List CondBranch := []) : ScopeCtx :=
  .mk parent params [] props [] branches act id

def decl (name : Ident) (n : Nat) (body : Algorithm := alg [] [] [] [.num n]) : PropDef :=
  { name := name, alg := body, isPublic := false, identity := some (.syntax n) }

def chainRoot : ScopeCtx :=
  lvl [decl "Q" 1, decl "P" 2] (id := some (.syntax 100))

/-- An activated level with a parameter and a branch: declares `D` twice, shadows `P`, holds a module. -/
def chainMid : ScopeCtx :=
  lvl [decl "D" 11, decl "P" 13, decl "D" 12, decl "N" 14 (body := .mk none [] [] [] [.num 0] (some (.module 8)))]
    (parent := some chainRoot) (id := some (.syntax 200)) (params := ["x"]) (act := some 7)
    (branches := [{ pattern := .bind "b", body := alg [] [] [] [.num 0] }])

def chainInner : ScopeCtx := lvl [decl "P" 21] (parent := some chainMid) (id := some (.syntax 300))

/-- The selected level's and declaration's identities. -/
def found? (sc : ScopeCtx) (name : Ident) : Option (Option PropertyIdentity × Option PropertyIdentity) :=
  (parentProperty? sc name).map fun (level, prop) => (level.declarationId, prop.identity)

-- parent_lookup_nearest_level: the nearest declaring level shadows the outer ones
#guard found? chainInner "P" == some (some (.syntax 300), some (.syntax 21)) &&
  found? chainMid "P" == some (some (.syntax 200), some (.syntax 13))

-- parent_lookup_first_duplicate: the walk's selection in a level that declares the name twice is its FIRST declaration
#guard (parentProperty? chainInner "D").map (fun (_, prop) => prop.identity) == some (some (.syntax 11))

/-- The refusal names `name`. (`Error` has no `BEq`.) -/
def refuses (name : Ident) : Option Error → Bool
  | some (.duplicateProperty n) => n == name
  | _ => false

-- parent_lookup_duplicate_refused: every consumer refuses that selection; a nearer unique declaration and another name are not refused
#guard refuses "D" (parentPropertyDuplicate? chainInner "D") && refuses "D" (parentPropertyDuplicate? chainMid "D") &&
  (parentPropertyDuplicate? chainInner "P").isNone && (parentPropertyDuplicate? chainMid "P").isNone &&
  (parentPropertyDuplicate? chainInner "Q").isNone

-- parent_lookup_declaring_level: the level is returned as found, one and two levels out
#guard (parentProperty? chainInner "D").map (fun (level, _) => level.declarationId) == some (some (.syntax 200)) &&
  found? chainInner "Q" == some (some (.syntax 100), some (.syntax 1))

-- parent_lookup_member_under_declaring_level: wired under the declaring level, activation kept; a module under the chain's root
#guard ((lookupInParentsDirect chainInner "D").any fun member =>
    member.parent.bind ScopeCtx.declarationId == some (.syntax 200) && member.parent.any (·.activation == some 7)) &&
  ((lookupInParentsStructuralProperty chainInner "D").any fun r =>
    r.alg.parent.bind ScopeCtx.declarationId == some (.syntax 200)) &&
  ((lookupInParentsDirect chainInner "N").any fun member => member.parent.bind ScopeCtx.declarationId == some (.syntax 100))

-- parent_lookup_owner_is_declaring_level: the owner rebuilt from the declaring level, with its parameter and its own parent
#guard (lookupInParentsStructuralProperty chainInner "D").any fun r =>
  r.owner.declarationId == some (.syntax 200) && Algorithm.params r.owner == ["x"] &&
  r.owner.parent.bind ScopeCtx.declarationId == some (.syntax 100) &&
  reprStr r.owner.asScopeCtx ==
    reprStr (ScopeCtx.mk (some chainRoot) ["x"] [] chainMid.props [] [] none (some (.syntax 200)))

-- The same decisions through the public run: a name read from a nested algorithm.
def one (n : Int) : Algorithm := alg [] [] [] [.num n]
def reads (name : Ident) : Algorithm := alg [] [] [] [.resolve name]

def failsWith (p : Error → Bool) (program : Expr) : Bool :=
  match runResult program with
  | .error err => p err
  | .ok _ => false

def duplicateFailure (name : Ident) : Error → Bool
  | .withContext _ inner => duplicateFailure name inner
  | .duplicateProperty n => n == name
  | _ => false

/-- The evaluator's run of the identified program WITHOUT the public admission check. The duplicate name
    rule (owner decision of 2026-12-10, option A-1) refuses at admission every tree in which a level
    declares a name twice, so only this run reaches what a lookup decides over such a level. -/
def unadmitted (program : Expr) : Except Error Result :=
  let identified := (identifyPropertyExpr program).run' 0
  let run : EvalM Result := do exportRunValue (<- evalRunValue identified { callStack := [preludeAlg] } [])
  match run.run EvalState.empty with
  | .ok (value, _) => .ok value
  | .error err => .error err

def unadmittedGives (program : Expr) (expected : Result) : Bool :=
  match unadmitted program with
  | .ok value => value == expected
  | .error _ => false

def unadmittedFailsWith (p : Error → Bool) (program : Expr) : Bool :=
  match unadmitted program with
  | .error err => p err
  | .ok _ => false

-- parent_program_nearest_declaration: P = 1 / Mid = { P = 2 / Leaf = P / Leaf } / Mid
#guard gives (programOf
    [privateProp "P" (one 1),
     privateProp "Mid" (alg [] [] [privateProp "P" (one 2), privateProp "Leaf" (reads "P")] [.resolve "Leaf"])]
    [.resolve "Mid"]) (.atom 2)

-- Host-built trees whose level `Mid` declares a name twice. The public run refuses each at admission
-- with the first repeated name of that level (the duplicate name rule), whatever a row reads, so the
-- first half of each guard passes under every mutant of a lookup. The second half runs the evaluator
-- without the admission (`unadmitted`): `Mid`'s body is never entered (the dot route reads it through
-- its structure), so no body admission meets its duplicate, and the structural parent search refuses
-- it (`parentPropertyDuplicate?`, owner decision 2026-12-05). There a silent FIRST selection gives 1
-- and a silent LAST one 2.
def duplicateRead : Expr := programOf
    [privateProp "Mid" (alg [] [] [privateProp "D" (one 1), privateProp "D" (one 2), privateProp "Leaf" (reads "D")]
      [.num 0])]
    [.dotCall (.resolve "Mid") "Leaf" none]

-- parent_program_duplicate_refused: Mid = { D = 1 / D = 2 / Leaf = D / 0 } / Mid.Leaf
#guard failsWith (duplicateFailure "D") duplicateRead && unadmittedFailsWith (duplicateFailure "D") duplicateRead

def libOf (n : Int) : Algorithm := alg [] [] [publicProp "P" (one n)] []
def opensReading (target : Expr) (name : Ident) : Algorithm := alg [] [target] [] [.resolve name]

def duplicateOpenHead : Expr := programOf
    [privateProp "Mid" (alg [] [] [privateProp "Lib" (libOf 1), privateProp "Lib" (libOf 2),
      privateProp "Leaf" (opensReading (.resolve "Lib") "P")] [.num 0])]
    [.dotCall (.resolve "Mid") "Leaf" none]

-- parent_program_open_head_duplicate_refused: Mid = { Lib = { public P = 1 } / Lib = { public P = 2 } / Leaf = { open Lib / P } / 0 } / Mid.Leaf
#guard failsWith (duplicateFailure "Lib") duplicateOpenHead &&
  unadmittedFailsWith (duplicateFailure "Lib") duplicateOpenHead

def duplicateReferenceHead : Expr := programOf
    [privateProp "Mid" (alg [] [] [privateProp "Lib" (libOf 1), privateProp "Lib" (libOf 2),
      privateProp "A" (.alias none [] [] (.resolve "Lib") none true),
      privateProp "Leaf" (opensReading (.resolve "A") "P")] [.num 0])]
    [.dotCall (.resolve "Mid") "Leaf" none]

-- parent_program_reference_head_duplicate_refused: Mid = { Lib = { public P = 1 } / Lib = { public P = 2 } / A = Lib / Leaf = { open A / P } / 0 } / Mid.Leaf
#guard failsWith (duplicateFailure "Lib") duplicateReferenceHead &&
  unadmittedFailsWith (duplicateFailure "Lib") duplicateReferenceHead

-- The reach of the parent search's verdict, which the admission no longer shows: the public run refuses
-- both trees for the level's duplicate, and without the admission a nearer unique declaration shadows
-- the duplicate and a duplicate of another name refuses nothing.
def shadowedDuplicate : Expr := programOf
    [privateProp "Mid" (alg [] [] [privateProp "D" (one 1), privateProp "D" (one 2),
      privateProp "Inner" (alg [] [] [privateProp "D" (one 3), privateProp "Leaf" (reads "D")] [.num 0])] [.num 0])]
    [.dotCall (.dotCall (.resolve "Mid") "Inner" none) "Leaf" none]

-- parent_program_unique_nearer_shadows_duplicate: Mid = { D = 1 / D = 2 / Inner = { D = 3 / Leaf = D / 0 } / 0 } / Mid.Inner.Leaf
#guard failsWith (duplicateFailure "D") shadowedDuplicate && unadmittedGives shadowedDuplicate (.atom 3)

def unrelatedDuplicate : Expr := programOf
    [privateProp "Mid" (alg [] [] [privateProp "E" (one 1), privateProp "E" (one 2), privateProp "D" (one 5),
      privateProp "Leaf" (reads "D")] [.num 0])]
    [.dotCall (.resolve "Mid") "Leaf" none]

-- parent_program_unrelated_duplicate_selects: Mid = { E = 1 / E = 2 / D = 5 / Leaf = D / 0 } / Mid.Leaf
#guard failsWith (duplicateFailure "E") unrelatedDuplicate && unadmittedGives unrelatedDuplicate (.atom 5)

-- parent_program_member_in_declaring_level: X = 1 / Q = X / Mid = { X = 2 / Leaf = Q / Leaf } / Mid
#guard gives (programOf
    [privateProp "X" (one 1), privateProp "Q" (reads "X"),
     privateProp "Mid" (alg [] [] [privateProp "X" (one 2), privateProp "Leaf" (reads "Q")] [.resolve "Leaf"])]
    [.resolve "Mid"]) (.atom 1)

-- lexical_program_parent_before_open: P = 1 / Lib = { public P = 9 } / Mid = { open Lib / Leaf = P / Leaf } / Mid
#guard gives (programOf
    [privateProp "P" (one 1), privateProp "Lib" (alg [] [] [publicProp "P" (one 9)] []),
     privateProp "Mid" (alg [] [.resolve "Lib"] [privateProp "Leaf" (reads "P")] [.resolve "Leaf"])]
    [.resolve "Mid"]) (.atom 1)

-- lexical_program_parent_before_ambiguous_opens: P = 1 / A = { public P = 2 } / B = { public P = 3 } / Mid = { open A, B / Leaf = P / Leaf } / Mid
#guard gives (programOf
    [privateProp "P" (one 1), privateProp "A" (alg [] [] [publicProp "P" (one 2)] []),
     privateProp "B" (alg [] [] [publicProp "P" (one 3)] []),
     privateProp "Mid" (alg [] [.resolve "A", .resolve "B"] [privateProp "Leaf" (reads "P")] [.resolve "Leaf"])]
    [.resolve "Mid"]) (.atom 1)

-- ---------------------------------------------------------------------------------------------
-- Body admission order (added 2026-12-04). The parser refuses a duplicate declaration, so only a
-- host-built body declares a name twice, and since the duplicate name rule (2026-12-10) the public
-- run refuses such a tree at admission, before any body is entered: the first half of each guard.
-- Without the admission (`unadmitted`, above), a body that also has no written output is refused by
-- its one body admission (`ActivatedBody.admissionError?`), which names the duplicate before the
-- missing output for every reader that enters the body through it: the second half. A call `Mid()`
-- is no witness of that order: the user-call driver checks the callee's own output first.
-- ---------------------------------------------------------------------------------------------

def dupNoOutput : Algorithm := alg [] [] [privateProp "D" (one 1), privateProp "D" (one 2)] []
def readsDupNoOutput : Expr := programOf [privateProp "Mid" dupNoOutput] [.resolve "Mid"]
def blockRowDupNoOutput : Expr := programOf [] [.algorithmExpr dupNoOutput]

-- admission_decision_duplicate_before_missing_output: the body admission's own decision for { D = 1 / D = 2 } with no output
#guard refuses "D" (ActivatedBody.admissionError? dupNoOutput)

-- admission_read_duplicate_before_missing_output: Mid = { D = 1 / D = 2 } (host-built, no output) / Mid
#guard failsWith (duplicateFailure "D") readsDupNoOutput && unadmittedFailsWith (duplicateFailure "D") readsDupNoOutput

-- admission_block_row_duplicate_before_missing_output: { D = 1 / D = 2 } (host-built, no output) as the program's row
#guard failsWith (duplicateFailure "D") blockRowDupNoOutput &&
  unadmittedFailsWith (duplicateFailure "D") blockRowDupNoOutput

-- ---------------------------------------------------------------------------------------------
-- The duplicate name rule (added 2026-12-10; owner decision of 2026-12-10, option A-1). The public
-- admission check refuses a tree in which any level declares a name twice, read or not, before any
-- row runs (`duplicateNameViolation?` in `checkProgramAdmission`). Only a host-built tree holds such
-- a level. Without the rule the first program gives 5, the second fails in its first row, and the
-- third and fourth give the values their lookups select.
-- ---------------------------------------------------------------------------------------------

def unreadDuplicate (rows : List Expr) : Expr :=
  programOf [privateProp "Mid" (alg [] [] [privateProp "D" (one 1), privateProp "D" (one 2)] [.num 0])] rows

def divisionFailure : Error → Bool
  | .withContext _ inner => divisionFailure inner
  | .divByZero => true
  | _ => false

-- admission_unread_duplicate_refused: Mid = { D = 1 / D = 2 / 0 } (host-built) / 5
#guard failsWith (duplicateFailure "D") (unreadDuplicate [.num 5]) && unadmittedGives (unreadDuplicate [.num 5]) (.atom 5)

-- admission_duplicate_before_earlier_row_error: Mid = { D = 1 / D = 2 / 0 } (host-built) / 1 / 0, Mid.D
#guard failsWith (duplicateFailure "D") (unreadDuplicate [divZero, .dotCall (.resolve "Mid") "D" none]) &&
  unadmittedFailsWith divisionFailure (unreadDuplicate [divZero, .dotCall (.resolve "Mid") "D" none])

-- ---------------------------------------------------------------------------------------------
-- The incoming check (added 2026-12-09). The public run checks a program AS RECEIVED, before
-- identification gives every scope level no activation, and refuses a host level that carries an
-- activation with the misplaced-token error (`checkIncomingProgram`). Only a host-built tree holds
-- such a level, and the C# encoder emits none, so no corpus case can (gap G5).
-- ---------------------------------------------------------------------------------------------

def activatedHostLevel : ScopeCtx := .mk none [] [] [] [] [] (some 3) (some (.host 4))
def blockUnder (level : ScopeCtx) : Expr := .algorithmExpr (.mk (some level) [] [] [] [.num 1])

def misplacedFailure : Error → Bool
  | .illegalInEval message => message == hostIdentityMisplacedMessage
  | _ => false

-- incoming_activated_host_level_refused: { 1 } under the host level of token 4 that carries the activation 3 (host-built)
#guard failsWith misplacedFailure (blockUnder activatedHostLevel)

-- incoming_check_before_identified_tree: open { 1 } under that level and { 1 } under two different host levels of token 0 / 7 (host-built)
#guard failsWith misplacedFailure (.algorithmExpr (alg []
    [blockUnder activatedHostLevel,
     blockUnder (.mk none [] [] [privateProp "P" (one 1)] [] [] none (some (.host 0))),
     blockUnder (.mk none [] [] [] [] [] none (some (.host 0)))] [] [.num 7]))

end LeanMutationWitnesses
