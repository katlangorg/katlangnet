import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (alg algWithParameters algWithParameterPatterns algPrivate runFlat runResult Algorithm Error Result EvalOutcome)
open KatLang (resolve param num)
open KatLang (runEvalM runResultM EvalState)

--------------------------------------------------------------------------------
-- Zero-argument value demand at builtin VALUE slots (F9)
--------------------------------------------------------------------------------
-- A builtin VALUE slot (the `if` condition and branches, `while`/`repeat`
-- initial state, the `repeat` count, `atoms`, `range`, `reduce`'s initial
-- accumulator) and the ordinary-dot `string` receiver demand their algorithm
-- with zero explicit arguments through the ONE zero-argument demand law
-- (`zeroArgumentDemandError?`), the same law value-position access applies.
-- Consequences pinned here:
--   * a SELECTED parameterized algorithm is rejected from its effective
--     signature at the demand boundary — the ordinary arity rejection — and its
--     body is never entered (the former `unknownName x` from inside `Inc` is
--     gone, and a body that would happen to succeed without its parameter no
--     longer runs);
--   * an UNSELECTED slot is never demanded, so a parameterized algorithm there
--     is harmless (laziness is untouched);
--   * a zero-parameter algorithm is an ordinary value;
--   * a builtin CALLBACK slot that supplies arguments (loop steps, `map`/`reduce`
--     steps) never consults the law.

/-- `K(x) = 5` never reads its parameter: only the demand law can reject it. -/
def ignoringParamAlg : Algorithm := alg ["x"] [] [] [.num 5]

/-- `Collect(*xs) = xs`. -/
def collectingAlg : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]

/-- `Step(s) = s + 1` (a loop step: a callback slot). -/
def loopStepAlg : Algorithm := alg ["s"] [] [] [.binary .add (.param "s") (.num 1)]

/-- `Down(s) = s - 1, s != 0` (a `while` step: next state, then the Boolean continue flag). -/
def whileStepAlg : Algorithm :=
  alg ["s"] [] [] [.binary .sub (.param "s") (.num 1), .compare .ne (.param "s") (.num 0)]

/-- `Add(e, a) = e + a` (a reducer: a callback slot). -/
def reducerAlg : Algorithm := alg ["e", "a"] [] [] [.binary .add (.param "e") (.param "a")]

/-- `A = 7`. -/
def sevenAlg : Algorithm := alg [] [] [] [.num 7]

/-- `ApplyInIf(g) = if(true, g, 0)`: the slot names an algorithm-channel parameter. -/
def applyInIfAlg : Algorithm :=
  alg ["g"] [] [] [.call (resolve "if") [.boolLiteral true, param "g", .num 0]]

/-- `Lib = { Sub(x) = x }`: a navigated structural member. -/
def libWithParameterizedMember : Algorithm :=
  algPrivate [] [] [("Sub", alg ["x"] [] [] [.param "x"])] []

def valueDemandRoot (out : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] []
    [ ("Inc", incAlg), ("K", ignoringParamAlg), ("Collect", collectingAlg)
    , ("Step", loopStepAlg), ("Down", whileStepAlg), ("Add", reducerAlg)
    , ("A", sevenAlg), ("ApplyInIf", applyInIfAlg), ("Lib", libWithParameterizedMember) ]
    out)

def innermostIsUnresolvedImplicitParams (names : List KatLang.Ident) : Error -> Bool
  | .withContext _ inner => innermostIsUnresolvedImplicitParams names inner
  | .unresolvedImplicitParams actual => actual = names
  | _ => false

/-- The selected slot's rejection is the property-style arity error — the same
    report the property written as an output row produces — never `unknownName x`. -/
def rejectsAsPropertyArityOf (name : String) (out : List KatLang.Expr) : Bool :=
  match runResult (valueDemandRoot out) with
  | EvalOutcome.error err =>
      innermostIsArityMismatch 1 0 err && hasContext s!"while evaluating property {name}" err
        && !(innermostIsUnknownName "x" err)
  | _ => false

def rejectsAsPropertyArity (out : List KatLang.Expr) : Bool :=
  rejectsAsPropertyArityOf "Inc" out

def flatOk (out : List KatLang.Expr) (expected : List Int) : Bool :=
  expectFlat (runFlat (valueDemandRoot out)) expected

-- `if(true, Inc, 0)`: the selected true branch.
#guard rejectsAsPropertyArity [.call (resolve "if") [.boolLiteral true, resolve "Inc", .num 0]]

-- `if(false, 0, Inc)`: the selected false branch.
#guard rejectsAsPropertyArity [.call (resolve "if") [.boolLiteral false, .num 0, resolve "Inc"]]

-- `if(Inc, 1, 0)`: the condition slot.
#guard rejectsAsPropertyArity [.call (resolve "if") [resolve "Inc", .num 1, .num 0]]

-- `if(false, Inc, 7)` / `if(true, 7, Inc)`: the unselected slot is never demanded.
#guard flatOk [.call (resolve "if") [.boolLiteral false, resolve "Inc", .num 7]] [7]
#guard flatOk [.call (resolve "if") [.boolLiteral true, .num 7, resolve "Inc"]] [7]

-- `if(true, A, 0)`: a zero-parameter algorithm is an ordinary value.
#guard flatOk [.call (resolve "if") [.boolLiteral true, resolve "A", .num 0]] [7]

-- `if(true, K, 0)`: the decision is the signature's, not the body's — `K(x) = 5`
-- would succeed if entered, and is rejected all the same.
#guard rejectsAsPropertyArityOf "K" [.call (resolve "if") [.boolLiteral true, resolve "K", .num 0]]

-- `if(true, Inc(4), 0)`: an explicit call is a value.
#guard flatOk [.call (resolve "if") [.boolLiteral true, .call (resolve "Inc") [.num 4], .num 0]] [5]

-- `if(true, Collect, 0)` and `if(true, Collect(), 0)` AGREE (September 2026): a
-- collecting parameter requires no supplied slot, so `Collect()` accepts zero
-- supplied arguments and bare `Collect` is therefore a zero-argument value too,
-- with the collecting parameter bound to the exact empty list.
def emptyListRow (row : KatLang.Expr) : Bool :=
  match runResult (valueDemandRoot [row]) with
  | EvalOutcome.ok (Result.listValue []) => true
  | _ => false

#guard emptyListRow (.call (resolve "if") [.boolLiteral true, resolve "Collect", .num 0])
#guard emptyListRow (.call (resolve "if") [.boolLiteral true, .call (resolve "Collect") [], .num 0])

-- `ApplyInIf(Inc)`: the slot already recorded Inc's property-shaped arity
-- failure. A builtin value boundary preserves that outcome, including its
-- context, exactly as reading `g` directly does (Q-01).
def parameterSlotKeepsOriginalFailure : Bool :=
  match runResult (valueDemandRoot [.call (resolve "ApplyInIf") [resolve "Inc"]]) with
  | EvalOutcome.error err =>
      innermostIsArityMismatch 1 0 err && hasContext "while evaluating property Inc" err
        && !(innermostIsUnknownName "x" err)
  | _ => false
#guard parameterSlotKeepsOriginalFailure

-- `if(true, {x + 1}, 0)` with the block's `x` an (unresolved) parameter: a written
-- brace block reports `unresolvedImplicitParams`, as it does in value position.
def blockSlotReportsUnresolvedImplicitParams : Bool :=
  match runResult (valueDemandRoot [.call (resolve "if")
      [.boolLiteral true, .algorithmExpr (alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]), .num 0]]) with
  | EvalOutcome.error err => innermostIsUnresolvedImplicitParams ["x"] err
  | _ => false
#guard blockSlotReportsUnresolvedImplicitParams

-- Loop VALUE slots: `repeat(Step(Inc), 1)` (the captured call's state argument, demanded
-- by the step's body), `repeat(Step(0), Inc)` (count), `while(Down(Inc))` (state argument);
-- the zero-parameter controls run.
#guard rejectsAsPropertyArity [.call (resolve "repeat") [.call (resolve "Step") [resolve "Inc"], .num 1]]
#guard rejectsAsPropertyArity [.call (resolve "repeat") [.call (resolve "Step") [.num 0], resolve "Inc"]]
#guard rejectsAsPropertyArity [.call (resolve "while") [.call (resolve "Down") [resolve "Inc"]]]
#guard flatOk [.call (resolve "repeat") [.call (resolve "Step") [resolve "A"], .num 1]] [8]
#guard flatOk [.call (resolve "while") [.call (resolve "Down") [resolve "A"]]] [0]

-- `atoms(Inc)` / `range(1, Inc)` are value slots too; `atoms(A)` is the list `[7]`.
#guard rejectsAsPropertyArity [.call (resolve "atoms") [resolve "Inc"]]
#guard rejectsAsPropertyArity [.call (resolve "range") [.num 1, resolve "Inc"]]
#guard flatOk [.call (resolve "atoms") [resolve "A"]] [7]

-- Callback slots supply arguments and never consult the law: `repeat(Inc(0), 2)`,
-- `map([1, 2], Inc)`, `reduce([1, 2], Add, 0)`.
#guard flatOk [.call (resolve "repeat") [.call (resolve "Inc") [.num 0], .num 2]] [2]
#guard flatOk [.call (resolve "map") [.listLiteral [.num 1, .num 2], resolve "Inc"]] [2, 3]
#guard flatOk [.call (resolve "reduce") [.listLiteral [.num 1, .num 2], resolve "Add", .num 0]] [3]

-- `reduce`'s initial accumulator keeps its dedicated hint, now decided from the
-- signature: `K(x) = 5` is rejected without ever running (it used to yield 8).
-- The initial is a supplied cell; its failed VALUE demand records the cell's
-- CALLABLE projection, which `reduceInitialRejection` judges (C# `FinishNeedCallItemDemand`).
-- Model C (2026-10-02) had left Lean's call items without that projection, so this guard
-- pinned the property frame instead until 2026-10-13 (`ReduceInitialReportAlignmentTests`).
def reduceInitialSlotRejectsFromSignature (initial : String) : Bool :=
  match runResult (valueDemandRoot [.call (resolve "reduce")
      [.listLiteral [.num 1, .num 2], resolve "Add", resolve initial]]) with
  | EvalOutcome.error err =>
      hasContext "while preparing reduce initial accumulator" err && innermostIsBadArity err
        && !(hasContext ("while evaluating property " ++ initial) err)
  | _ => false
#guard reduceInitialSlotRejectsFromSignature "Inc"
#guard reduceInitialSlotRejectsFromSignature "K"

-- The ordinary-dot `string` receiver is a zero-argument value demand:
-- `Inc.string` is the property arity error, `A.string` the string "7", and a
-- navigated parameterized member `Lib.Sub.string` the bare arity rejection.
#guard rejectsAsPropertyArity [.dotCall (resolve "Inc") "string" none]

def zeroParameterStringReceiver : Bool :=
  match runResult (valueDemandRoot [.dotCall (resolve "A") "string" none]) with
  | EvalOutcome.ok (Result.str "7") => true
  | _ => false
#guard zeroParameterStringReceiver

def navigatedMemberStringReceiverRejectsBare : Bool :=
  match runResult (valueDemandRoot [.dotCall (.dotCall (resolve "Lib") "Sub" none) "string" none]) with
  | EvalOutcome.error err =>
      innermostIsArityMismatch 1 0 err && !(innermostIsUnknownName "x" err)
  | _ => false
#guard navigatedMemberStringReceiverRejectsBare

-- Collection binding must keep the shared demand's structured error and name;
-- the neutral category "arity" alone cannot distinguish this from `badArity`.
#guard rejectsAsPropertyArityOf "K" [.call (resolve "count") [resolve "K"]]
#guard rejectsAsPropertyArityOf "K" [.call (resolve "contains") [.listLiteral [.num 1], resolve "K"]]
#guard rejectsAsPropertyArityOf "K" [.call (resolve "take") [.listLiteral [.num 1], resolve "K"]]
#guard rejectsAsPropertyArityOf "K" [.call (resolve "skip") [.listLiteral [.num 1], resolve "K"]]

def valueDemandFamily : Algorithm := .conditional none []
  [ { pattern := .litInt 0, body := alg [] [] [] [.num 10] }
  , { pattern := .bind "x", body := alg [] [] [] [.binary .add (.param "x") (.num 1)] } ]

def familyDemandKeepsName (row : KatLang.Expr) : Bool :=
  match runResult (.algorithmExpr (algPrivate [] []
      [("F", valueDemandFamily), ("Add", reducerAlg)] [row])) with
  | .error err => innermostIsNoMatchingBranch "F" err
  | _ => false
#guard familyDemandKeepsName (.call (resolve "count") [resolve "F"])
#guard familyDemandKeepsName (.call (resolve "contains") [.listLiteral [.num 1], resolve "F"])
#guard familyDemandKeepsName (.call (resolve "reduce") [.listLiteral [], resolve "Add", resolve "F"])

-- Callback controls: collecting and conditional algorithms receive actual inputs.
-- (Structured: each element is one supplied input, which the collector collects as `[x]`.)
#guard match runResult (valueDemandRoot [.call (resolve "map") [.listLiteral [.num 1, .num 2], resolve "Collect"]]) with
  | .ok value => value == .listValue [.listValue [.atom 1], .listValue [.atom 2]]
  | _ => false
#guard expectFlat (runFlat (.algorithmExpr (algPrivate [] [] [("F", valueDemandFamily)]
    [.call (resolve "map") [.listLiteral [.num 0, .num 1], resolve "F"]]))) [10, 2]

--------------------------------------------------------------------------------
-- Zero-argument value demand follows ACTUAL call arity (September 2026)
--------------------------------------------------------------------------------
-- A callable may satisfy a zero-argument value demand IF AND ONLY IF an ordinary
-- call supplying zero arguments can bind it
-- (`Algorithm.acceptsZeroSuppliedArguments`, derived from the binder's own
-- `ParameterPattern.minimumSuppliedSlots` rule and from branch dispatch). A
-- COLLECTING parameter contributes ZERO required slots, so `Only(*xs)` is
-- demandable while `Head(x, *rest)` still requires one supplied value. The
-- rejection reports that true minimum, never the flattened declared capture
-- count.

/-- `Only(*xs) = xs`. -/
def onlyAlg : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]

/-- `OnlyCount(*xs) = count(xs)`: a collecting-only callable whose zero-argument
    value is NUMERIC, so the `string` intrinsic's demanded receiver renders. -/
def onlyCountAlg : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] []
    [.call (resolve "count") [.param "xs"]]

/-- `Head(x, *rest) = x`. -/
def headAlg : Algorithm :=
  algWithParameters [{ name := "x" }, { name := "rest", kind := .collecting }] [] []
    [.param "x"]

/-- `Tail(*rest, z) = z`. -/
def tailAlg : Algorithm :=
  algWithParameters [{ name := "rest", kind := .collecting }, { name := "z" }] [] []
    [.param "z"]

/-- `Mid(x, *rest, z) = x`. -/
def midAlg : Algorithm :=
  algWithParameters
    [{ name := "x" }, { name := "rest", kind := .collecting }, { name := "z" }] [] []
    [.param "x"]

/-- `Pair(x, y) = x`. -/
def pairAlg : Algorithm := alg ["x", "y"] [] [] [.param "x"]

/-- `Grouped((x, y)) = x`: ONE supplied slot that the pattern opens. -/
def groupedAlg : Algorithm :=
  algWithParameterPatterns
    [.sequenceValue [.capture { name := "x" }, .capture { name := "y" }]] [] []
    [.param "x"]

/-- `GroupedCollecting((x, *rest)) = x`: still ONE supplied slot — a nested
    collector never lowers the OUTER minimum. -/
def groupedCollectingAlg : Algorithm :=
  algWithParameterPatterns
    [.sequenceValue [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]]
    [] [] [.param "x"]

/-- `GroupedOnly((*xs)) = xs`: the nested collector is inside a group, so the
    callable still requires the ONE slot the group consumes. -/
def groupedOnlyAlg : Algorithm :=
  algWithParameterPatterns
    [.sequenceValue [.capture { name := "xs", kind := .collecting }]] [] [] [.param "xs"]

/-- `GroupThenCollecting((a, b), *rest) = a`: a group plus a top-level collector,
    so the minimum is ONE — the count the binder enforces, not the two slots and
    not the three flattened captures. -/
def groupThenCollectingAlg : Algorithm :=
  algWithParameterPatterns
    [ .sequenceValue [.capture { name := "a" }, .capture { name := "b" }]
    , .capture { name := "rest", kind := .collecting } ] [] [] [.param "a"]

/-- `Captureless(()) = 5`: a host-built pattern with ZERO captures. It still
    consumes one supplied slot, so neither spelling accepts an empty supply — the
    decision is the supplied-slot count, never the capture count. -/
def capturelessAlg : Algorithm :=
  algWithParameterPatterns [.sequenceValue []] [] [] [.num 5]

/-- `ZeroArityFamily() = 7`: a host-built clause family whose branch pattern has
    top-level arity ZERO, so `ZeroArityFamily()` genuinely dispatches. -/
def zeroArityFamily : Algorithm := .conditional none []
  [ { pattern := .sequenceValue [], body := alg [] [] [] [.num 7] } ] none

def arityRoot (props : List (Prod KatLang.Ident Algorithm)) (out : List KatLang.Expr)
    : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] props out)

def signatureFamilies : List (Prod KatLang.Ident Algorithm) :=
  [ ("Zero", sevenAlg), ("Only", onlyAlg), ("OnlyCount", onlyCountAlg)
  , ("Head", headAlg), ("Tail", tailAlg)
  , ("Mid", midAlg), ("Pair", pairAlg), ("Grouped", groupedAlg)
  , ("GroupedCollecting", groupedCollectingAlg), ("GroupedOnly", groupedOnlyAlg)
  , ("GroupThenCollecting", groupThenCollectingAlg), ("Captureless", capturelessAlg)
  , ("ZeroArityFamily", zeroArityFamily) ]

def demandRow (name : KatLang.Ident) : KatLang.Expr := resolve name
def zeroCallRow (name : KatLang.Ident) : KatLang.Expr := .call (resolve name) []

def rowSucceeds (row : KatLang.Expr) : Bool :=
  match runResult (arityRoot signatureFamilies [row]) with
  | EvalOutcome.ok _ => true
  | _ => false

/-- THE METAMORPHIC LAW. For every signature family: bare-`F` zero-argument
    demand eligibility agrees with the legality of the ordinary call `F()`. It
    compares LEGALITY, not cache behavior or evaluation counts, which the rule
    deliberately leaves alone. -/
def zeroDemandEligibilityMatchesZeroCallLegality : Bool :=
  signatureFamilies.all (fun family =>
    rowSucceeds (demandRow family.fst) == rowSucceeds (zeroCallRow family.fst))
#guard zeroDemandEligibilityMatchesZeroCallLegality

-- The eligible side: both spellings produce the same value.
#guard expectFlat (runFlat (arityRoot signatureFamilies [demandRow "Zero"])) [7]
#guard expectFlat (runFlat (arityRoot signatureFamilies [zeroCallRow "Zero"])) [7]
#guard expectFlat (runFlat (arityRoot signatureFamilies [demandRow "ZeroArityFamily"])) [7]
#guard expectFlat (runFlat (arityRoot signatureFamilies [zeroCallRow "ZeroArityFamily"])) [7]

def emptyListRowOf (row : KatLang.Expr) : Bool :=
  match runResult (arityRoot signatureFamilies [row]) with
  | EvalOutcome.ok (Result.listValue []) => true
  | _ => false

-- A bare collecting-only callable IS a valid value expression, at the root and
-- everywhere a zero-argument value demand happens.
#guard emptyListRowOf (demandRow "Only")
#guard emptyListRowOf (zeroCallRow "Only")
#guard emptyListRowOf (.call (resolve "if") [.boolLiteral true, demandRow "Only", .num 0])
-- `Only.count` / `count(Only)` agree, and both see the demanded EMPTY list.
#guard expectFlat (runFlat (arityRoot signatureFamilies
    [.call (resolve "count") [demandRow "Only"]])) [0]
#guard expectFlat (runFlat (arityRoot signatureFamilies
    [.dotCall (demandRow "Only") "count" none])) [0]
#guard expectFlat (runFlat (arityRoot signatureFamilies
    [.call (resolve "count") [zeroCallRow "Only"]])) [0]
-- The `string` intrinsic receiver is a value-demand position too: the demanded
-- zero-argument value of a collecting-only callable renders.
#guard (match runResult (arityRoot signatureFamilies [.dotCall (demandRow "OnlyCount") "string" none]) with
        | EvalOutcome.ok (Result.str "0") => true
        | _ => false)
#guard expectFlat (runFlat (arityRoot signatureFamilies [demandRow "OnlyCount"])) [0]

/-- The REJECTED side reports the callable's true MINIMUM supplied count — the
    count its ordinary zero-argument call reports — never the flattened declared
    capture count (`Head` is 1, not 2; `Grouped` is 1, not 2;
    `GroupThenCollecting` is 1, not 3). -/
def demandRejectsWithMinimum (name : KatLang.Ident) (minimum : Nat) : Bool :=
  match runResult (arityRoot signatureFamilies [demandRow name]) with
  | EvalOutcome.error err =>
      innermostIsArityMismatch minimum 0 err
        && hasContext s!"while evaluating property {name}" err
  | _ => false

#guard demandRejectsWithMinimum "Head" 1
#guard demandRejectsWithMinimum "Tail" 1
#guard demandRejectsWithMinimum "Mid" 2
#guard demandRejectsWithMinimum "Pair" 2
#guard demandRejectsWithMinimum "Grouped" 1
-- A nested pattern binds ONE supplied value of its own kind; it never means
-- the callable accepts zero.
#guard demandRejectsWithMinimum "GroupedCollecting" 1
#guard demandRejectsWithMinimum "GroupedOnly" 1
#guard demandRejectsWithMinimum "GroupThenCollecting" 1
-- A pattern with ZERO captures still consumes its supplied slot.
#guard demandRejectsWithMinimum "Captureless" 1

/-- Each rejected callable's ordinary zero-argument CALL reports the SAME
    minimum, so the two reports cannot drift. -/
def zeroCallRejectsWithMinimum (name : KatLang.Ident) (minimum : Nat) : Bool :=
  match runResult (arityRoot signatureFamilies [zeroCallRow name]) with
  | EvalOutcome.error err => innermostIsArityMismatch minimum 0 err
  | _ => false

#guard zeroCallRejectsWithMinimum "Head" 1
#guard zeroCallRejectsWithMinimum "Tail" 1
#guard zeroCallRejectsWithMinimum "Mid" 2
#guard zeroCallRejectsWithMinimum "Pair" 2
#guard zeroCallRejectsWithMinimum "Grouped" 1
#guard zeroCallRejectsWithMinimum "GroupedCollecting" 1
#guard zeroCallRejectsWithMinimum "GroupedOnly" 1
#guard zeroCallRejectsWithMinimum "GroupThenCollecting" 1
#guard zeroCallRejectsWithMinimum "Captureless" 1

-- The ALGORITHM channel is untouched: `map` still receives `Only` as a callback,
-- so each element is collected, and a callable that cannot accept zero supplied
-- arguments is still a perfectly good callback.
#guard match runResult (arityRoot signatureFamilies
    [.call (resolve "map") [.listLiteral [.num 1, .num 2], resolve "Only"]]) with
  | .ok value => value == .listValue [.listValue [.atom 1], .listValue [.atom 2]]
  | _ => false
#guard expectFlat (runFlat (arityRoot signatureFamilies
    [.call (resolve "map") [.listLiteral [.num 1, .num 2], resolve "Head"]])) [1, 2]

-- A BUILTIN accepts no zero-argument supply, and its rejection stays the
-- builtin's own arity error (the very error `sum()` reports) rather than a
-- parameter-list one.
#guard (match runResult (arityRoot signatureFamilies [resolve "sum"]) with
        | EvalOutcome.error err => innermostIsArityMismatch 1 0 err
        | _ => false)

-- Host-built zero-capture signatures may not take a plain-output shortcut in
-- written slots: the empty group needs one argument and a family must dispatch.
def blockSlotDemandAgrees (a : Algorithm) : Bool :=
  let plain := runResult (arityRoot [] [.algorithmExpr a])
  let captured := runResult (arityRoot [] [.capture [.algorithmExpr a]])
  let listed := runResult (arityRoot [] [.listLiteral [.algorithmExpr a]])
  match plain, captured, listed with
  | .ok value, .ok capturedValue, .ok (.listValue [listedValue]) =>
      value == capturedValue && value == listedValue
  | .error (.unresolvedImplicitParams []), .error (.unresolvedImplicitParams []),
      .error (.unresolvedImplicitParams []) => true
  | _, _, _ => false
#guard blockSlotDemandAgrees capturelessAlg
#guard blockSlotDemandAgrees zeroArityFamily
#guard blockSlotDemandAgrees onlyAlg

-- Connect the acceptance predicate to the ACTUAL Model-C binder (`bindNeedPatterns` over the
-- EMPTY supply), independently of body evaluation and across every user-pattern shape in the
-- hand-authored matrix. The gate half is proved for every signature with at most one top-level
-- collector — acceptance equals the binder's cardinality gate on the empty supply
-- (`zero_argument_acceptance_is_the_binder_gate`), and a refused count is rejected before any
-- effect (`binder_rejects_unaccepted_supply_before_any_effect`); that an ACCEPTED empty supply
-- then binds without error is checked here, not proved.
#guard signatureFamilies.all (fun (_, a) => match a with
  | .mk _ patterns _ _ _ _ =>
      let binds := match runEvalM (KatLang.bindNeedPatterns
          ⟨KatLang.demandNeed, KatLang.projectNeedCallable⟩
          (patterns.map KatLang.NeedPattern.ofParameter) []) with
        | .ok (some _) => true
        | _ => false
      binds == Algorithm.acceptsZeroSuppliedArguments a
  | _ => true)

-- Cache insertion order exposes evaluation order without host operations. A
-- newly eligible source is demanded BEFORE the control's ordinary eager attempt.
-- The collection slot reads `Source` as the ordinary property read, so `Source`'s
-- own entry is stored once its body (which reads `A`) completes. The control's
-- explicit `Next()` then reads `B` and, as Next's owning zero-supply invocation,
-- establishes Next's entry last (CACHE-PUB-1).
def collectingSourceBeforeControl : Bool :=
  let source := algWithParameters [{ name := "xs", kind := .collecting }] [] [] [resolve "A"]
  let next := alg [] [] [] [resolve "B"]
  let program := arityRoot
    [("A", alg [] [] [] [.listLiteral [.num 7]]), ("B", alg [] [] [] [.num 1]),
     ("Source", source), ("Next", next)]
    [.call (resolve "take") [resolve "Source", .call (resolve "Next") []]]
  match (runResultM program).run EvalState.empty with
  | .ok (.listValue [.atom 7], state) =>
      state.zeroArgPropertyCache.map (fun entry => entry.fst.propertyName) == ["A", "Source", "B", "Next"]
  | _ => false
#guard collectingSourceBeforeControl

-- An empty collection never calls its callback. A zero-arity family in that
-- algorithm slot must therefore leave its body's otherwise cacheable read untouched.
def unusedZeroArityCallbackIsNotDemanded (inlineBlock : Bool) : Bool :=
  let family := Algorithm.conditional none []
    [{ pattern := .sequenceValue [], body := alg [] [] [] [resolve "A"] }] none
  let program := arityRoot [("A", sevenAlg), ("F", family)]
    [.call (resolve "map") [.listLiteral [], if inlineBlock then .algorithmExpr family else resolve "F"]]
  match (runResultM program).run EvalState.empty with
  | .ok (.listValue [], state) => state.zeroArgPropertyCache.isEmpty
  | _ => false
#guard unusedZeroArityCallbackIsNotDemanded false
#guard unusedZeroArityCallbackIsNotDemanded true

--------------------------------------------------------------------------------
-- A forwarded callable keeps its ALGORITHM channel in invoking builtin slots
--------------------------------------------------------------------------------
-- A parameter bound to a callable that ALSO satisfies a zero-argument value
-- demand (`OnlyCount(*xs) = count(xs)`) is bound on BOTH channels. A builtin
-- VALUE slot reads the bound value; a slot that INVOKES its argument — the
-- `map` mapper, the `filter` predicate, the `reduce` reducer, a `while` or
-- `repeat` step — invokes the parameter cell's CALLABLE projection
-- (`projectNeedCallable`), so forwarding a callback through a parameter selects
-- the same callable as a direct slot. Ordinary parameter binding
-- may already have demanded its value; slot selection adds no demand.
-- Before, every such slot received the demanded
-- value wrapped as a zero-parameter algorithm and failed with an arity error.

/-- `IsPos(*xs) = count(xs) > 0`. -/
def isPosCollectingAlg : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] []
    [.compare .gt (.call (resolve "count") [.param "xs"]) (.num 0)]

/-- `SumAll(*xs) = sum(xs)`: a reducer over `(item, accumulator)`. -/
def sumAllAlg : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] []
    [.call (resolve "sum") [.param "xs"]]

/-- `CountStep(*s) = count(s) + 1`: a `repeat` step. -/
def countStepAlg : Algorithm :=
  algWithParameters [{ name := "s", kind := .collecting }] [] []
    [.binary .add (.call (resolve "count") [.param "s"]) (.num 1)]

/-- `SumWhile(*s) = sum(s) + 1, sum(s) + 1 < 3`: a `while` step. -/
def sumWhileAlg : Algorithm :=
  let next := KatLang.Expr.binary .add (.call (resolve "sum") [.param "s"]) (.num 1)
  algWithParameters [{ name := "s", kind := .collecting }] [] []
    [next, .compare .lt next (.num 3)]

/-- `Forward(f, xs) = builtin(xs, f)` for a one-callback collection builtin. -/
def forwardCallbackAlg (builtin : String) : Algorithm :=
  alg ["f", "xs"] [] [] [.call (resolve builtin) [.param "xs", .param "f"]]

def forwardingRoot (out : List KatLang.Expr) : KatLang.Expr :=
  arityRoot
    [ ("OnlyCount", onlyCountAlg), ("IsPos", isPosCollectingAlg), ("SumAll", sumAllAlg)
    , ("CountStep", countStepAlg), ("SumWhile", sumWhileAlg), ("Add", reducerAlg)
    , ("Only", onlyAlg), ("A", sevenAlg)
    , ("ApplyMap", forwardCallbackAlg "map"), ("ApplyFilter", forwardCallbackAlg "filter")
    , ("ApplyReduce", alg ["f", "xs"] [] []
        [.call (resolve "reduce") [.param "xs", .param "f", .num 0]])
    , ("ApplyRepeat", alg ["g"] [] [] [.call (resolve "repeat") [.call (.param "g") [.num 9], .num 3]])
    , ("ApplyWhile", alg ["g"] [] [] [.call (resolve "while") [.call (.param "g") [.num 0]]])
    , ("ApplyCount", alg ["xs"] [] [] [.call (resolve "count") [.param "xs"]])
    , ("ApplyInitial", alg ["i"] [] []
        [.call (resolve "reduce") [.listLiteral [.num 1, .num 2], resolve "Add", .param "i"]]) ]
    out

def oneTwo : KatLang.Expr := .listLiteral [.num 1, .num 2]

/-- The forwarded spelling produces exactly the direct spelling's value. -/
def forwardedCallbackAgrees (direct forwarded : KatLang.Expr) (expected : List Int) : Bool :=
  expectFlat (runFlat (forwardingRoot [direct])) expected
    && expectFlat (runFlat (forwardingRoot [forwarded])) expected
    && (match runResult (forwardingRoot [direct]), runResult (forwardingRoot [forwarded]) with
        | .ok d, .ok f => d == f
        | _, _ => false)

-- Callbacks: `map`, `filter`, `reduce`.
#guard forwardedCallbackAgrees
  (.call (resolve "map") [oneTwo, resolve "OnlyCount"])
  (.call (resolve "ApplyMap") [resolve "OnlyCount", oneTwo]) [1, 1]
#guard forwardedCallbackAgrees
  (.call (resolve "filter") [oneTwo, resolve "IsPos"])
  (.call (resolve "ApplyFilter") [resolve "IsPos", oneTwo]) [1, 2]
#guard forwardedCallbackAgrees
  (.call (resolve "reduce") [.listLiteral [.num 1, .num 2, .num 3], resolve "SumAll", .num 0])
  (.call (resolve "ApplyReduce") [resolve "SumAll", .listLiteral [.num 1, .num 2, .num 3]]) [6]
-- Loop steps: `repeat` and `while`.
#guard forwardedCallbackAgrees
  (.call (resolve "repeat") [.call (resolve "CountStep") [.num 9], .num 3])
  (.call (resolve "ApplyRepeat") [resolve "CountStep"]) [2]
#guard forwardedCallbackAgrees
  (.call (resolve "while") [.call (resolve "SumWhile") [.num 0]])
  (.call (resolve "ApplyWhile") [resolve "SumWhile"]) [2]
-- A zero-argument-demand-ineligible callable was never bound on the value
-- channel and keeps working (`Add` needs two supplied values).
#guard expectFlat (runFlat (forwardingRoot
  [.call (resolve "ApplyMap") [resolve "Add", .listLiteral []]])) []

-- VALUE slots keep the value side: the `collection` argument and `reduce`'s
-- `initial` accumulator read the forwarded parameter's bound value.
#guard expectFlat (runFlat (forwardingRoot [.call (resolve "ApplyCount") [resolve "Only"]])) [0]
#guard expectFlat (runFlat (forwardingRoot [.call (resolve "ApplyInitial") [resolve "OnlyCount"]])) [3]
#guard expectFlat (runFlat (forwardingRoot [.call (resolve "ApplyInitial") [resolve "A"]])) [10]

-- A parameter bound on the VALUE channel only has no algorithm binding, so an
-- invoking slot finds no CALLABLE identity and reports `notAnAlgorithm` (Q-06)
-- — exactly what the direct spelling `map([1, 2], 5)` reports; a forwarded
-- zero-parameter property is invoked like the direct one and rejected by the
-- ordinary binder (`arityMismatch 0 1`) the same way.
def invokedRejectsLikeDirect (direct forwarded : KatLang.Expr) (expected : Error -> Bool) : Bool :=
  match runResult (forwardingRoot [direct]), runResult (forwardingRoot [forwarded]) with
  | .error d, .error f => expected d && expected f
  | _, _ => false
#guard invokedRejectsLikeDirect
  (.call (resolve "map") [oneTwo, .num 5])
  (.call (resolve "ApplyMap") [.num 5, oneTwo])
  (innermostIsNotAnAlgorithm "map transform")
#guard invokedRejectsLikeDirect
  (.call (resolve "map") [oneTwo, resolve "A"])
  (.call (resolve "ApplyMap") [resolve "A", oneTwo])
  (innermostIsArityMismatch 0 1)

--------------------------------------------------------------------------------
-- The zero-argument VALUE demand of an inline callable alias (FA-OQ-1, owner
-- decision Option B, 2026-10-10)
--------------------------------------------------------------------------------
-- An inline block whose ONE row names a callable that declares parameterized
-- structure (`{ Inc }`) is a callable ALIAS (`Algorithm.alias`, FWD-02): binding
-- indirection with no signature and no report of its own. A rejected
-- zero-argument VALUE demand of it is therefore reported exactly as its written
-- target reference reports it — the target's own contract: a user algorithm's
-- property-context `arityMismatch` (its true minimum), a family's
-- `noMatchingBranch`, a builtin's own arity error, a navigated member's bare
-- `arityMismatch` — never the written block's `unresolvedImplicitParams`, which
-- named the TARGET's parameters as if they were implicit parameters of the
-- program (the report until this decision). A block with its OWN inferred
-- parameters keeps `unresolvedImplicitParams`, and accepted, unused and
-- callback uses of an alias are unchanged. Every demand site reaches the alias
-- through the one law (`zeroArgumentDemandError?`): value position, a spread
-- operand, a builtin value slot (re-classified by the sequence builtins too),
-- the `.string` receiver, and a parameter read. The C# side is
-- `InlineAliasValueDemandLawTests` and the `inline-alias-*` spec cases.

/-- The elaborated inline alias block `{ target }`. -/
def inlineAlias (target : KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (.alias none [] [] target)

/-- `Fam(0) = 0` / `Fam(n) = n`: a nameable clause family. -/
def inlineAliasFamily : Algorithm :=
  Algorithm.elaborateClauseGroup
    [ { pattern := .litInt 0, body := alg [] [] [] [.num 0] }
    , { pattern := .bind "n", body := alg [] [] [] [param "n"] } ]

/-- `Inc(x) = x + 1`, `Pair(a, b) = a + b`, `Id(v) = v`, `Collect(*xs) = xs`, the named
    alias `IA = Inc`, the family `Fam`, and `Lib = { Sub(x) = x }`. -/
def inlineAliasRoot (out : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] []
    [ ("Inc", incAlg), ("Pair", alg ["a", "b"] [] [] [.binary .add (param "a") (param "b")])
    , ("Id", alg ["v"] [] [] [param "v"]), ("Collect", collectingAlg)
    , ("IA", .alias none [] [] (resolve "Inc")), ("Fam", inlineAliasFamily)
    , ("Lib", libWithParameterizedMember) ]
    out)

/-- The run fails, and its error is the TARGET reference's property-context arity
    report — never `unresolvedImplicitParams`. -/
def inlineAliasRejectsAsPropertyArity (name : String) (expected : Nat) (row : KatLang.Expr) : Bool :=
  match runResult (inlineAliasRoot [row]) with
  | EvalOutcome.error err =>
      innermostIsArityMismatch expected 0 err && hasContext s!"while evaluating property {name}" err
  | _ => false

def inlineAliasFailsWith (check : Error -> Bool) (row : KatLang.Expr) : Bool :=
  match runResult (inlineAliasRoot [row]) with
  | EvalOutcome.error err => check err
  | _ => false

-- The canonical witness `K(z) = count({ Inc })`: Inc's own cardinality, the same
-- report as the direct reference `count(Inc)` — formerly `unresolvedImplicitParams [x]`.
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (.call (resolve "count") [inlineAlias (resolve "Inc")])
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (.call (resolve "count") [resolve "Inc"])
#guard !(inlineAliasFailsWith (innermostIsUnresolvedImplicitParams ["x"])
  (.call (resolve "count") [inlineAlias (resolve "Inc")]))

-- Every VALUE consumer reaches the same law: a parameter read, an operand, a
-- list element, a selected `if` branch, the `.string` receiver, a spread operand,
-- the value position itself.
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (.call (resolve "Id") [inlineAlias (resolve "Inc")])
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (.binary .add (inlineAlias (resolve "Inc")) (.num 1))
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (.listLiteral [inlineAlias (resolve "Inc")])
#guard inlineAliasRejectsAsPropertyArity "Inc" 1
  (.call (resolve "if") [.boolLiteral true, inlineAlias (resolve "Inc"), .num 0])
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (.dotCall (inlineAlias (resolve "Inc")) "string" none)
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (.listLiteral [.sequenceSpread (inlineAlias (resolve "Inc"))])
#guard inlineAliasRejectsAsPropertyArity "Inc" 1 (inlineAlias (resolve "Inc"))

-- The target's TRUE minimum (`Pair` needs 2), and an inline alias of the named
-- alias `IA = Inc` reports exactly what `count(IA)` reports: IA's property arity.
#guard inlineAliasRejectsAsPropertyArity "Pair" 2 (.call (resolve "count") [inlineAlias (resolve "Pair")])
#guard inlineAliasRejectsAsPropertyArity "IA" 1 (.call (resolve "count") [resolve "IA"])
#guard inlineAliasRejectsAsPropertyArity "IA" 1 (.call (resolve "count") [inlineAlias (resolve "IA")])

-- Each target category keeps its own contract: a family's `noMatchingBranch`
-- (named by the written reference, as `count(Fam)` reports it), a builtin's own
-- arity error (`{ count }` is count's own rejection, as before), a navigated
-- member's bare arity.
#guard inlineAliasFailsWith (innermostIsNoMatchingBranch "Fam")
  (.call (resolve "count") [inlineAlias (resolve "Fam")])
#guard inlineAliasFailsWith (innermostIsNoMatchingBranch "Fam") (.call (resolve "count") [resolve "Fam"])
#guard inlineAliasFailsWith (innermostIsArityMismatch 1 0)
  (.call (resolve "count") [inlineAlias (resolve "count")])
#guard inlineAliasFailsWith
  (fun err => innermostIsArityMismatch 1 0 err && !(hasContext "while evaluating property Sub" err))
  (.call (resolve "count") [inlineAlias (.dotCall (resolve "Lib") "Sub" none)])

-- A written block with its OWN inferred parameter keeps `unresolvedImplicitParams`.
#guard inlineAliasFailsWith (innermostIsUnresolvedImplicitParams ["x"])
  (.call (resolve "count") [.algorithmExpr (alg ["x"] [] [] [.binary .add (param "x") (.num 1)])])

-- Accepted, unused and invoked aliases are unchanged: `count({ Collect })` counts
-- `Collect()`'s empty list, an unselected branch is never demanded, and a
-- callback slot invokes the target.
#guard expectFlat (runFlat (inlineAliasRoot [.call (resolve "count") [inlineAlias (resolve "Collect")]])) [0]
#guard expectFlat (runFlat (inlineAliasRoot
  [.call (resolve "if") [.boolLiteral false, inlineAlias (resolve "Inc"), .num 7]])) [7]
#guard expectFlat (runFlat (inlineAliasRoot
  [.call (resolve "map") [.listLiteral [.num 1, .num 2], inlineAlias (resolve "Inc")]])) [2, 3]

-- Independent final-review seams: local declarations select the target in the alias's own
-- scope, nested ordinary blocks preserve the innermost alias demand, and transport stays lazy.
#guard inlineAliasRejectsAsPropertyArity "Local" 1
  (.call (resolve "count") [.algorithmExpr (.alias none []
    (Algorithm.props (algPrivate [] [] [("Local", .alias none [] [] (resolve "Inc"))] []))
    (resolve "Local"))])
#guard inlineAliasRejectsAsPropertyArity "Inc" 2
  (.call (resolve "count") [.algorithmExpr (.alias none []
    (Algorithm.props (algPrivate [] [] [("Inc", alg ["a", "b"] [] []
      [.binary .add (param "a") (param "b")])] [])) (resolve "Inc"))])
#guard inlineAliasRejectsAsPropertyArity "Inc" 1
  (.sequenceSpread (.algorithmExpr (alg [] [] []
    [.algorithmExpr (alg [] [] [] [inlineAlias (resolve "Inc")])])))
#guard expectFlat (runFlat (inlineAliasRoot
  [.call (.algorithmExpr (alg ["v"] [] [] [.num 7])) [inlineAlias (resolve "Inc")]])) [7]
#guard inlineAliasFailsWith (innermostIsNoMatchingBranch "Fam")
  (.call (resolve "reduce") [.listLiteral [.num 1], resolve "Pair", inlineAlias (resolve "Fam")])

--------------------------------------------------------------------------------
-- Builtin VALUE-slot rejection reports (aligned with C# on 2026-10-13)
--------------------------------------------------------------------------------
-- A builtin's arguments are the call's supplied cells, each with its WRITTEN source
-- (`formNeedSupplySourced`). When a VALUE slot's demand FAILS, the call item records the
-- cell's CALLABLE projection unless the written slot is a parameter
-- (`demandSequenceBuiltinCallItemValue`), so the slot's rejection report judges the callable
-- the argument names (`sequenceBuiltinValueDemandErrorWith?`): the zero-argument law's
-- report keyed by the written source, and `reduce`'s dedicated initial-accumulator report
-- (`reduceInitialRejection`; PV-05: "the dedicated accumulator hint stays as the value
-- slot's REJECTION report"). A written parameter keeps its established failure (CALL-06),
-- and a clause family the law's own `noMatchingBranch`. Model C (2026-10-02) left Lean's
-- call items with neither the written source nor the projection, so until 2026-10-13 Lean
-- reported the cell's own failure instead: `reduce([1, 2], Add, Inc)` was the property-arity
-- error, `reduce(xs, Add, { x + 1 })` even `unresolvedImplicitParams`, and `count(Lib.M)`
-- kept the member's dot-call frame — while C# (`FinishNeedCallItemDemand`) kept the reports.
--
-- The cross-engine table. Each program is the C# AST of the source in its doc comment
-- (elaborated), encoded by `LeanAstEncoder`; the C# test class
-- `ReduceInitialReportAlignmentTests` renders the C# error tree of the same program in the
-- same neutral spelling on every C# route, and checks that this section holds the same
-- programs and the same expectations. The neutral tree keeps the call, dot-call and property
-- frames by kind — a dot-call frame without its receiver description, whose `(kind)`
-- spelling is a documented presentation difference — and reduce's initial-accumulator frame
-- as `reduceInitial`; it drops Lean's builtin-arity frame (C# keeps that content on the
-- leaf) and C#'s implicit-parameter and output-less argument blame frames (C#-only
-- presentation); then the leaf with its payload, or `ok` and the value.

section BuiltinValueSlotRejectionReports
open KatLang (Expr privateProp publicProp privateLocalProp)

/-- One frame of the neutral tree, or `none` for a frame the tree omits. -/
def rirNeutralFrame (message : String) : Option String :=
  let callPrefix := "while evaluating call to "
  let dotCallPrefix := "while evaluating dotCall ."
  let propertyPrefix := "while evaluating property "
  if message.startsWith callPrefix then
    some ("call " ++ (message.drop callPrefix.length).toString)
  else if message.startsWith dotCallPrefix then
    some ("dotCall ." ++ (((message.drop dotCallPrefix.length).toString.splitOn " of ").headD ""))
  else if message.startsWith propertyPrefix then
    some ("property " ++ (message.drop propertyPrefix.length).toString)
  else if message == "while preparing reduce initial accumulator" then
    some "reduceInitial"
  else if message == KatLang.reduceStepContext then
    some "reduceStep"
  else if message.startsWith "expected " && message.endsWith " arguments" then
    none
  else
    some message

/-- The leaf of the neutral tree: the error kind and its payload. -/
def rirNeutralLeaf : Error -> String
  | .arityMismatch expected actual => s!"arityMismatch {expected} {actual}"
  | .badArity => "badArity"
  | .noMatchingBranch name => s!"noMatchingBranch {name}"
  | .unresolvedImplicitParams names => "unresolvedImplicitParams [" ++ String.intercalate ", " names ++ "]"
  | .notAnAlgorithm description => s!"notAnAlgorithm {description}"
  | .divByZero => "divByZero"
  | .missingOutput _ => "missingOutput"
  | other => s!"other {reprStr other}"

/-- The neutral error tree: the kept frames outermost first, then the leaf. -/
def rirNeutralError : Error -> String
  | .withContext message inner =>
      match rirNeutralFrame message with
      | some frame => frame ++ " > " ++ rirNeutralError inner
      | none => rirNeutralError inner
  | leaf => rirNeutralLeaf leaf

/-- The neutral spelling of a value. -/
partial def rirNeutralResult : Result -> String
  | .atom n => toString n
  | .str s => "'" ++ s ++ "'"
  | .bool b => Result.boolText b
  | .sequenceValue items => "S[" ++ String.intercalate ", " (items.map rirNeutralResult) ++ "]"
  | .listValue items => "L[" ++ String.intercalate ", " (items.map rirNeutralResult) ++ "]"
  -- A run result never holds a call reference (the run boundary refuses it).
  | .callRef _ => "CallReference"
  | .argView _ => "CallReference"
  | .deferred _ => "Deferred"
  | .pendingList _ => "Deferred"

/-- The neutral observation of a program: `ok <value>`, or its neutral error tree. -/
def rirObserve (program : Expr) : String :=
  match runResult program with
  | .ok value => "ok " ++ rirNeutralResult value
  | .error err => rirNeutralError err
  | .incomplete => "incomplete"

/-- `Inc(x) = x + 1` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, Inc)` / `Probe(0)` -/
def rirReduceInitialProperty : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .resolve "Inc"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialProperty == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `K(x) = 5` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, K)` / `Probe(0)` -/
def rirReduceInitialIgnoredParameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["x"] [] [] [.num 5]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .resolve "K"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialIgnoredParameter == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, { x + 1 })` / `Probe(0)` -/
def rirReduceInitialBlock : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", (.algorithmExpr (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]))])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialBlock == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, { Inc })` / `Probe(0)` —
    the written `{ Inc }` is a structural forwarding carrier (M4★); its failed slot names the carrier's
    VALUE terminal, Inc, so it reports exactly as the written `Inc` does: reduce's hint (FA-OQ-1). -/
def rirReduceInitialInlineAlias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", (.algorithmExpr (.alias none [] [] (.resolve "Inc") none false))])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialInlineAlias == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `C = { Inc }` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, C)` / `Probe(0)` —
    a NAMED carrier is judged on its VALUE terminal too (FA-OQ-1 under M4★), while every other value slot keeps
    the law's report keyed by the written `C` (`count(C)`). -/
def rirReduceInitialNamedCarrier : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (.alias none [] [] (.resolve "Inc") none false), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .resolve "C"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialNamedCarrier == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `C = { Inc }` / `Probe(unused) = count(C)` / `Probe(0)` -/
def rirCountNamedCarrier : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (.alias none [] [] (.resolve "Inc") none false), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "count") [.resolve "C"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirCountNamedCarrier == "call Probe > call count > property C > arityMismatch 1 0"

/-- `C = { Inc }` / `Inc(x) = x + 1` / `Add(e, a) = e + a` / `Unused(q) = { W = q ⏎ W }` /
    `Probe(unused) = reduce([1, 2], Add, C)` / `Probe(0)` — the same named carrier in a program with a runtime-row
    alias (`W = q`), which C# pre-marks: its failed slot still names the carrier's VALUE terminal (FA-OQ-1). -/
def rirReduceInitialNamedCarrierPremarked : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (.alias none [] [] (.resolve "Inc") none false), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Unused" (alg ["q"] [] [{ (privateLocalProp "W" (.localCapturedAncestorParams ["q"]) (.alias none [] [] (.param "q"))) with requiredOwnerDepths := some [("q", some 0)] }] [.resolve "W"]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .resolve "C"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialNamedCarrierPremarked == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `Add(e, a) = e + a` / `Unused(q) = { W = q ⏎ W }` /
    `Probe(unused) = reduce([1, 2], Add, { Inc })` / `Probe(0)` — the inline carrier in the same pre-marked program. -/
def rirReduceInitialInlineAliasPremarked : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Unused" (alg ["q"] [] [{ (privateLocalProp "W" (.localCapturedAncestorParams ["q"]) (.alias none [] [] (.param "q"))) with requiredOwnerDepths := some [("q", some 0)] }] [.resolve "W"]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", (.algorithmExpr (.alias none [] [] (.resolve "Inc") none false))])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialInlineAliasPremarked == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `A = Inc` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, A)` / `Probe(0)` -/
def rirReduceInitialAlias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Inc")), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .resolve "A"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialAlias == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Lib = { public M(a) = a }` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, Lib.M)` / `Probe(0)` -/
def rirReduceInitialMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "M" (alg ["a"] [] [] [.param "a"])] []), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", (.dotCall (.resolve "Lib") "M" none)])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialMember == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `P((p, q)) = p` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, P)` / `Probe(0)` -/
def rirReduceInitialStructuralPattern : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (algWithParameterPatterns [.sequenceValue [.capture { name := "p" }, .capture { name := "q" }]] [] [] [.param "p"]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .resolve "P"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialStructuralPattern == "call Probe > call reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `Add(e, a) = e + a` / `Probe(unused) = [1, 2].reduce(Add, Inc)` / `Probe(0)` -/
def rirReduceInitialDotted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "reduce" (some [.resolve "Add", .resolve "Inc"]))])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialDotted == "call Probe > dotCall .reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `Add(e, a) = e + a` / `Probe(unused) = reduce([], Add, Inc)` / `Probe(0)` -/
def rirReduceInitialEmptyCollection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral []), .resolve "Add", .resolve "Inc"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialEmptyCollection == "call Probe > call reduce > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `Add(e, a) = e + a` / `G(*xs) = reduce([1, 2], Add, xs*)` / `G(Inc)` -/
def rirReduceInitialCollectorTransport : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "G" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", (.sequenceSpread (.param "xs"))])])] [(.call (.resolve "G") [.resolve "Inc"])])
#guard rirObserve rirReduceInitialCollectorTransport == "call G > call reduce > reduceStep > reduceInitial > badArity"

/-- `Inc(x) = x + 1` / `G(*xs) = count(xs*)` / `G(Inc)` -/
def rirCountCollectorTransport : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "G" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "count") [(.sequenceSpread (.param "xs"))])])] [(.call (.resolve "G") [.resolve "Inc"])])
#guard rirObserve rirCountCollectorTransport == "call G > call count > property Inc > arityMismatch 1 0"

/-- `F(0) = 1` / `F(n) = n` / `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, F)` / `Probe(0)` -/
def rirReduceInitialFamily : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .resolve "F"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialFamily == "call Probe > call reduce > reduceStep > noMatchingBranch F"

/-- `Inc(x) = x + 1` / `Add(e, a) = e + a` / `G(v) = reduce([1, 2], Add, v)` / `G(Inc)` -/
def rirReduceInitialThroughParameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "G" (alg ["v"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .param "v"])])] [(.call (.resolve "G") [.resolve "Inc"])])
#guard rirObserve rirReduceInitialThroughParameter == "call G > call reduce > reduceStep > property Inc > arityMismatch 1 0"

/-- `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, 7)` / `Probe(0)` -/
def rirReduceInitialValue : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Add" (alg ["e", "a"] [] [] [(.binary .add (.param "e") (.param "a"))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .num 7])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirReduceInitialValue == "ok 10"

/-- `Lib = { public M(a) = a }` / `Probe(unused) = count(Lib.M)` / `Probe(0)` -/
def rirCountMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "M" (alg ["a"] [] [] [.param "a"])] []), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "count") [(.dotCall (.resolve "Lib") "M" none)])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirCountMember == "call Probe > call count > arityMismatch 1 0"

/-- `Deep = { public Sub = { public N(b) = b } }` / `Probe(unused) = count(Deep.Sub.N)` / `Probe(0)` -/
def rirCountNestedMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Deep" (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "N" (alg ["b"] [] [] [.param "b"])] [])] []), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "count") [(.dotCall (.dotCall (.resolve "Deep") "Sub" none) "N" none)])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirCountNestedMember == "call Probe > call count > arityMismatch 1 0"

/-- `Lib = { public M(a) = a }` / `Probe(unused) = take([1, 2], Lib.M)` / `Probe(0)` -/
def rirTakeMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "M" (alg ["a"] [] [] [.param "a"])] []), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "take") [(.listLiteral [.num 1, .num 2]), (.dotCall (.resolve "Lib") "M" none)])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirTakeMember == "call Probe > call take > arityMismatch 1 0"

/-- `Inc(x) = x + 1` / `Probe(unused) = count(Inc)` / `Probe(0)` -/
def rirCountProperty : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Probe" (alg ["unused"] [] [] [(.call (.resolve "count") [.resolve "Inc"])])] [(.call (.resolve "Probe") [.num 0])])
#guard rirObserve rirCountProperty == "call Probe > call count > property Inc > arityMismatch 1 0"

/-- `Lib = { public M(a) = a }` / `G(v) = count(v)` / `G(Lib.M)` -/
def rirCountMemberThroughParameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "M" (alg ["a"] [] [] [.param "a"])] []), privateProp "G" (alg ["v"] [] [] [(.call (.resolve "count") [.param "v"])])] [(.call (.resolve "G") [(.dotCall (.resolve "Lib") "M" none)])])
#guard rirObserve rirCountMemberThroughParameter == "call G > call count > dotCall .M > arityMismatch 1 0"

-- A written parameter's failed VALUE demand is reported as the argument's own (CALL-06) and
-- performs NO callable projection, like the parameter branch of C#'s
-- `FinishNeedCallItemDemand`: after `G(v) = reduce([1, 2], Add, v)` / `G(Inc)` fails, the one
-- supplied cell that holds a projection is the reducer's own (`Add`: the fold resolves its
-- reducer before a step reads the start, lazy `reduce`, November 2026); the cell of the failed
-- argument `Inc` and every other cell hold none.
def rirParameterSlotProjectsNothing : Bool :=
  let writes (name : String) (cell : KatLang.NeedCell) : Bool := match cell.suspension with
    | .expression (.resolve written) _ _ => written == name
    | _ => false
  match KatLang.runEvalM (do
      let outcome <- KatLang.evalAttempt (KatLang.runResultM rirReduceInitialThroughParameter)
      let state <- get
      pure (outcome.isOk,
        state.needs.all (fun cell => writes "Add" cell || cell.callable matches .unprojected),
        state.needs.any (writes "Inc") && state.needs.any (writes "Add"))) with
  | .ok (false, true, true) => true
  | _ => false
#guard rirParameterSlotProjectsNothing

end BuiltinValueSlotRejectionReports

end KatLangTests
