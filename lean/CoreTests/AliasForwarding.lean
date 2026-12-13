import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (alg algWithParameterPatterns algPrivate runResultM Algorithm Error Result EvalState
  ParameterPattern Pattern bareForwardingRow bareForwardingArguments bareForwardingRowOf
  BareForwardingRejection)
open KatLang (resolve param num)

--------------------------------------------------------------------------------
-- Callable aliases, bare forwarding and written calls (FWD-02; binding
-- indirection decided 2026-10-01)
--------------------------------------------------------------------------------
-- A body whose ONE written row is a bare reference is not a formula:
--   * an OPEN `A = F` naming any resolved algorithm (since M4★, ALIAS-UNIFY-1, whatever
--     its arity) is an ALIAS (`Algorithm.alias`): BINDING INDIRECTION. `A` keeps its own
--     declaration, while every use of `A` is `F`'s, resolved in `A`'s own scope
--     (`resolveAliasTarget`): a call through `A` IS `F`'s call, for every builtin (the
--     adapters, `if`'s laziness, a callback slot's non-demand, a loop's minimum arity),
--     every user shape and every clause family — nameable or not — and a bare read of
--     `A` IS `F`'s read, under `F`'s entry (OD-E: an alias owns no cache entry). An
--     unbraced row is a transparent REFERENCE (written members navigate the target); a
--     braced `A = { F }` is a structural forwarding CARRIER (`reference = false`: it
--     declares only its own members). No wrapper is invoked: an alias opens no binding
--     context and evaluates nothing;
--   * a CLOSED `G(params) = F`, `F` declaring parameterized callable structure
--     (`Algorithm.declaresParameterizedStructure`), is BARE FORWARDING: each of `F`'s
--     parameters is supplied from an
--     EXISTING compatible binding of the SAME NAME (`bareForwardingRow`) — never
--     renamed, never matched by position, never added to G's closed list, never
--     reshaped from same-named leaves — and a target with NO forwarding contract (an
--     unnameable family, through any alias) is the front-end error
--     (`bareForwardingRowOf`, narrowed Q-77);
--   * `G(params) = F(exprs)` is an ORDINARY WRITTEN CALL, whose arguments need not
--     match F's names — deliberately NOT the same thing as the bare row;
--   * `G = F(exprs)` is a FORMULA whose parameters are the free names written in
--     `exprs`: `G = Add((x, y))` is `G(x, y) = Add((x, y))`.
-- Lean models no elaboration: the alias and bare-forwarding trees below are BUILT
-- with the Lean specification (`Algorithm.alias`, `bareForwardingRow`), the
-- written-call trees are the detector's output, hand-encoded, and the guards
-- evaluate them. The C# front end produces the same trees
-- (`ImplicitArgumentResolver.TryCompleteLoneCalleeRow`), which the derived programs of
-- the `alias-*`, `bare-forwarding-*` and `written-call-*` spec cases and the `alias*` /
-- `bareForwarding*` / `writtenCall*` explorer specials check against Lean.
--
-- Evaluation-count evidence without host operations (as in
-- `RepeatedNameConstraints.lean`): every user call whose parameters BIND opens one
-- binding context, so a forwarding definition adds exactly ONE context — its own —
-- an alias adds NONE (it is no invocation), and an argument whose evaluation opens
-- contexts (`Id(7)`) is evaluated once however many levels hand it on.

def afCap (name : String) : ParameterPattern := .capture { name := name }

def afColl (name : String) : ParameterPattern := .capture { name := name, kind := .collecting }

/-- `Single([x]) = x`: one list parameter. -/
def afSingleSignature : List ParameterPattern := [.listValue [afCap "x"]]

/-- `Add((a, b)) = a + b` and its binder-renamed twin `AddR((left, right)) = left + right`. -/
def afAddSignature : List ParameterPattern := [.sequenceValue [afCap "a", afCap "b"]]

/-- `P(x, x) = x`: a repeated-name constraint (Q-05). -/
def afPSignature : List ParameterPattern := [afCap "x", afCap "x"]

/-- `E((), []) = 1`: two binderless structural parameters. -/
def afESignature : List ParameterPattern := [.sequenceValue [], .listValue []]

/-- `Coll(*xs) = xs`: a collector-only callee — it works with no arguments too. -/
def afCollSignature : List ParameterPattern := [afColl "xs"]

/-- `LC([*xs]) = xs` and `SC((*xs)) = xs`: the one-list and the one-sequence collectors. -/
def afLCSignature : List ParameterPattern := [.listValue [afColl "xs"]]

def afSCSignature : List ParameterPattern := [.sequenceValue [afColl "xs"]]

/-- `Mid([first, *middle, last]) = [first, middle, last]`. -/
def afMidSignature : List ParameterPattern := [.listValue [afCap "first", afColl "middle", afCap "last"]]

/-- `Sub(y, x) = y - x`: its parameters in the order opposite to `G(x, y)`'s. -/
def afSubSignature : List ParameterPattern := [afCap "y", afCap "x"]

/-- The elaborated callable alias `A = callee`: binding indirection, nothing synthesized. -/
def afAlias (callee : String) : Algorithm := .alias none [] [] (resolve callee)

/-- The names a closed parameter list binds, at any depth. -/
def afNames (own : List ParameterPattern) : List String :=
  (own.flatMap ParameterPattern.captures).map (fun parameter => parameter.name)

/-- The row bare forwarding elaborates `name(own) = callee` to, for a callee whose signature is
    `signature`, with `captured` the enclosing parameter bindings (Q-04). A rejected row would
    read an undeclared name, so a guard that evaluates it fails loudly. -/
def afBareRow (callee : String) (own : List ParameterPattern) (signature : List ParameterPattern)
    (captured : List KatLang.CallableParameter := []) : KatLang.Expr :=
  (bareForwardingRow callee own (afNames own) captured signature).getD (resolve "$rejected")

/-- The elaborated bare-forwarding definition `name(own) = callee`. -/
def afBare (callee : String) (own : List ParameterPattern) (signature : List ParameterPattern)
    (captured : List KatLang.CallableParameter := []) : Algorithm :=
  algWithParameterPatterns own [] [] [afBareRow callee own signature captured]

def afCall (callee : String) (args : List KatLang.Expr) : KatLang.Expr := .call (resolve callee) args

/-- A bare-forwarding clause branch `name(head) = callee`, elaborated. -/
def afBranch (callee : String) (head : Pattern) (signature : List ParameterPattern) : KatLang.CondBranch :=
  { pattern := head
    body := alg [] [] []
      [(bareForwardingRow callee (Pattern.bareForwardingOwn head) head.boundNames [] signature).getD
        (resolve "$rejected")] }

/-- `Fact(0) = 1` / `Fact(n) = n * Fact(n - 1)`: a nameable clause family. -/
def afFact : Algorithm :=
  Algorithm.elaborateClauseGroup
    [ { pattern := .litInt 0, body := alg [] [] [] [num 1] }
    , { pattern := .bind "n"
        body := alg [] [] [] [.binary .mul (param "n") (afCall "Fact" [.binary .sub (param "n") (num 1)])] } ]

/-- `S(1) = 1` / `S(-1) = -1`: an UNNAMEABLE family — no clause names its position. -/
def afSign : Algorithm :=
  Algorithm.elaborateClauseGroup
    [ { pattern := .litInt 1, body := alg [] [] [] [num 1] }
    , { pattern := .litInt (-1), body := alg [] [] [] [num (-1)] } ]

/-- Every builtin of the prelude, by its written name. -/
def afBuiltinNames : List String :=
  [ "if", "while", "repeat", "atoms", "range", "filter", "map", "order", "orderDesc", "count", "contains"
  , "first", "last", "distinct", "take", "skip", "min", "max", "sum", "avg", "reduce" ]

/-- The alias `A_<b> = <b>` of every builtin. -/
def afBuiltinAliases : List (String × Algorithm) :=
  afBuiltinNames.map fun name => ("A_" ++ name, afAlias name)

/-- `L0 = Single`, `L1 = L0`, …, `L<n-1> = L<n-2>`: an `n`-link alias chain. -/
def afChain (n : Nat) : List (String × Algorithm) :=
  (List.range n).map fun i => (s!"L{i}", afAlias (if i == 0 then "Single" else s!"L{i - 1}"))

def afRoot (out : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] []
    ([ ("Single", algWithParameterPatterns afSingleSignature [] [] [param "x"])
    , ("Add", algWithParameterPatterns afAddSignature [] [] [.binary .add (param "a") (param "b")])
    , ("AddR", algWithParameterPatterns [.sequenceValue [afCap "left", afCap "right"]] [] []
        [.binary .add (param "left") (param "right")])
    , ("P", algWithParameterPatterns afPSignature [] [] [param "x"])
    , ("E", algWithParameterPatterns afESignature [] [] [num 1])
    , ("Coll", algWithParameterPatterns afCollSignature [] [] [param "xs"])
    , ("LC", algWithParameterPatterns afLCSignature [] [] [param "xs"])
    , ("SC", algWithParameterPatterns afSCSignature [] [] [param "xs"])
    , ("Mid", algWithParameterPatterns afMidSignature [] []
        [.listLiteral [param "first", param "middle", param "last"]])
    , ("Id", alg ["v"] [] [] [param "v"])
    , ("Bad", alg [] [] [] [.binary .div (.call (resolve "Id") [num 1]) (num 0)])
    , ("Inc", alg ["z"] [] [] [.binary .add (param "z") (num 1)])
    , ("Acc", alg ["item", "acc"] [] [] [.binary .add (param "item") (param "acc")])
    , ("Double", alg ["x"] [] [] [.binary .mul (param "x") (num 2)])
    , ("Other", alg ["y"] [] [] [.binary .mul (param "y") (num 2)])
    , ("Sub", algWithParameterPatterns afSubSignature [] [] [.binary .sub (param "y") (param "x")])
    , ("Ten", alg [] [] [] [num 10])
    , ("F10", alg ["n"] [] [] [.binary .mul (param "n") (num 10)])
    -- Callable aliases, among them a three-level chain.
    , ("A", afAlias "Single"), ("B", afAlias "A"), ("C", afAlias "B")
    , ("AAdd", afAlias "Add"), ("AP", afAlias "P")
    , ("AE", afAlias "E"), ("AColl", afAlias "Coll")
    , ("ALC", afAlias "LC"), ("ASC", afAlias "SC")
    , ("AMid", afAlias "Mid")
    -- Families: a nameable one with its alias and an alias chain, an unnameable one with its alias.
    , ("Fact", afFact), ("AFact", afAlias "Fact"), ("BFact", afAlias "AFact")
    , ("S", afSign), ("SA", afAlias "S")
    -- A builtin alias chain.
    , ("CountA", afAlias "count"), ("CountB", afAlias "CountA"), ("CountC", afAlias "CountB")
    -- Callable identity (§11): `PF(f, f) = f(7)` with `Only(*xs) = 0` and `OnlyA = Only`.
    , ("PF", alg ["f", "f"] [] [] [.call (param "f") [num 7]])
    , ("Only", algWithParameterPatterns [afColl "xs"] [] [] [.call (resolve "Id") [num 0]])
    , ("OnlyA", afAlias "Only")
    -- A zero-parameter target is aliased too since M4★: `ZA = Z` is a transparent reference.
    , ("Z", alg [] [] [] [.call (resolve "Id") [num 3]])
    , ("ZA", afAlias "Z")
    -- Navigation: `Lib(x) = { K = 5 ⏎ x }` declares K; its reference alias `LibA = Lib` navigates
    -- Lib's members, its braced carrier `LibC = { Lib }` declares nothing of its own, and a
    -- callable passed through either IS Lib (`Navigate(f) = f.K`).
    , ("Lib", algPrivate ["x"] [] [("K", alg [] [] [] [num 5])] [param "x"])
    , ("LibA", afAlias "Lib")
    , ("LibC", .alias none [] [] (resolve "Lib") none false)
    , ("Navigate", alg ["f"] [] [] [.dotMember (param "f") "K" (resolve "K") none])
    -- Bare forwarding by name.
    , ("Forward", afBare "Double" [afCap "x"] [afCap "x"])
    , ("ForwardUnused", afBare "Double" [afCap "x", afCap "unused"] [afCap "x"])
    , ("GSub", afBare "Sub" [afCap "x", afCap "y"] afSubSignature)
    , ("SameShape", afBare "Single" afSingleSignature afSingleSignature)
    , ("GPair", afBare "Add" afAddSignature afAddSignature)
    , ("GColl", afBare "Coll" [afColl "xs"] afCollSignature)
    , ("GOne", afBare "Coll" [afCap "xs"] afCollSignature)
    , ("GList", afBare "Id" [afColl "v"] [afCap "v"])
    , ("GMid", afBare "Mid" afMidSignature afMidSignature)
    , ("GP", afBare "P" [afCap "x"] afPSignature)
    , ("GRead", afBare "Coll" [afCap "p"] afCollSignature)
    -- Bare forwarding THROUGH an alias reads the target's contract: `W(collection) = CountC`.
    , ("WCount", afBare "CountC" [afCap "collection"] [afCap "collection"])
    , ("Always", alg ["p"] [] [] [resolve "Ten"])
    , ("W", Algorithm.elaborateClauseGroup
        [{ pattern := .litInt 0, body := alg [] [] [] [num 0] }, afBranch "F10" (.bind "n") [afCap "n"]])
    -- Q-04: a name the local list does not bind is the enclosing parameter binding; a local
    -- parameter of the same name is nearer.
    , ("OuterX", algPrivate ["v"] []
        [("Local", afBare "Id" [afCap "y"] [afCap "v"] [{ name := "v" }])] [afCall "Local" [num 5]])
    , ("OuterOwn", algPrivate ["v"] []
        [("Local", afBare "Id" [afCap "v"] [afCap "v"] [{ name := "v" }])] [afCall "Local" [num 5]])
    -- Explicit calls and written-call formulas: the detector's trees, hand-encoded.
    , ("Explicit", alg ["x"] [] [] [.call (resolve "Single") [param "x"]])
    , ("ExplicitOther", alg ["x"] [] [] [.call (resolve "Other") [param "x"]])
    , ("GSubExplicit", alg ["x", "y"] [] [] [.call (resolve "Sub") [param "x", param "y"]])
    , ("Construct", alg ["x"] [] [] [.call (resolve "Single") [.listLiteral [param "x"]]])
    , ("F", alg ["x", "y"] [] [] [.call (resolve "Add") [.capture [param "x", param "y"]]])
    , ("FR", alg ["x", "y"] [] [] [.call (resolve "AddR") [.capture [param "x", param "y"]]])
    -- Formula lifting (H): `Formula = Double + 1` is `Formula(x) = Double(x) + 1`.
    , ("Formula", alg ["x"] [] [] [.binary .add (.call (resolve "Double") [param "x"]) (num 1)]) ]
    ++ afBuiltinAliases)
    out)

/-- The root with an `n`-link alias chain over `Single` (kept out of `afRoot`: every run validates
    the whole tree, and the static cycle check chases each link). -/
def afChainRoot (n : Nat) (out : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] []
    ([ ("Single", algWithParameterPatterns afSingleSignature [] [] [param "x"])
     , ("Id", alg ["v"] [] [] [param "v"]) ] ++ afChain n)
    out)

def afChainRun (n : Nat) (out : List KatLang.Expr) : Except Error Result × Nat :=
  let (result, state) := (runResultM (afChainRoot n out)).runState EvalState.empty
  (result, state.nextBindingContext - 1)

/-- The outcome of a run AND the binding contexts it opened, kept for a FAILED run too. -/
def afRun (out : List KatLang.Expr) : Except Error Result × Nat :=
  let (result, state) := (runResultM (afRoot out)).runState EvalState.empty
  (result, state.nextBindingContext - 1)

def afSucceedsWith (out : List KatLang.Expr) (expected : Result) : Bool :=
  match (afRun out).fst with
  | .ok value => value == expected
  | .error _ => false

def afFailsWith (check : Error -> Bool) (out : List KatLang.Expr) : Bool :=
  match (afRun out).fst with
  | .error err => check err
  | .ok _ => false

def afInnermost : Error -> Error
  | .withContext _ inner => afInnermost inner
  | error => error

/-- Two outcomes agree modulo evaluation-context frames: the same value, or the same innermost
    error. -/
def afSameOutcome : Except Error Result -> Except Error Result -> Bool
  | .ok left, .ok right => left == right
  | .error left, .error right => reprStr (afInnermost left) == reprStr (afInnermost right)
  | _, _ => false

-- 1. THE ALIAS LAW (`alias_call_is_target_call`): an alias — directly and through a chain —
--    has its callee's outcome for every supply: the same value, or the same failure.
def afSupplies : List (List KatLang.Expr) :=
  [ [], [num 7], [num 7, num 7], [num 7, num 8], [.listLiteral [num 7]], [.listLiteral [.listLiteral [num 7]]]
  , [.capture [num 2, num 3]], [.listLiteral [num 2, num 3]], [.capture [num 1, num 2, num 3]]
  , [.listLiteral [num 1, num 2, num 3]], [.emptySequence 0, .listLiteral []], [.listLiteral [], .emptySequence 0]
  , [.emptySequence 0], [.listLiteral []], [resolve "Bad"], [resolve "Inc"], [num 7, resolve "Bad"]
  , [.listLiteral [.call (resolve "Id") [num 7]]] ]

def afAliasPairs : List (String × String) :=
  [ ("Single", "A"), ("Single", "C"), ("Add", "AAdd"), ("P", "AP"), ("E", "AE")
  , ("Coll", "AColl"), ("LC", "ALC"), ("SC", "ASC"), ("Mid", "AMid") ]

#guard afAliasPairs.all fun (callee, alias) =>
  afSupplies.all fun supply => afSameOutcome (afRun [afCall alias supply]).fst (afRun [afCall callee supply]).fst

-- ... and through a 100-link chain (`static_alias_chain_example_reaches_its_target`).
#guard afSupplies.all fun supply =>
  afSameOutcome (afChainRun 100 [afCall "L99" supply]).fst (afChainRun 100 [afCall "Single" supply]).fst

-- 2. EVERY BUILTIN through its alias is the builtin itself: its adapter, its laziness, its
--    callback non-demand, its minimum arity — for every supply below, the same outcome.
def afBuiltinSupplies : List (List KatLang.Expr) :=
  [ [], [num 3], [.listLiteral [num 3, num 1, num 2]], [.listLiteral [num 3, num 1, num 2], num 2]
  , [.listLiteral [num 1, num 2, num 3], resolve "Inc"], [.listLiteral [num 1, num 2], resolve "Acc", num 0]
  , [.boolLiteral true, num 1, resolve "Bad"], [.boolLiteral false, resolve "Bad", num 2]
  , [resolve "Inc", num 2, num 0], [resolve "Inc"], [num 1, num 4], [.listLiteral [], resolve "Bad"]
  , [.listLiteral [.listLiteral [num 1, num 2], num 3]], [.capture [num 1, num 2]] ]

#guard afBuiltinNames.all fun name =>
  afBuiltinSupplies.all fun supply =>
    afSameOutcome (afRun [afCall ("A_" ++ name) supply]).fst (afRun [afCall name supply]).fst

-- The §33 witnesses: `count`'s adapter, `if`'s laziness, `map`'s callback non-demand, `repeat`'s
-- own exact arity (META-S3-3: `repeat(meta step, count)`), and a builtin alias chain.
#guard afSucceedsWith [afCall "A_count" [.listLiteral [num 1, num 2, num 3]]] (.atom 3)
#guard afSucceedsWith [afCall "A_if" [.boolLiteral true, num 1, .binary .div (num 1) (num 0)]] (.atom 1)
#guard afSucceedsWith [afCall "A_map" [.listLiteral [], resolve "Bad"]] (.listValue [])
#guard afSameOutcome (afRun [afCall "A_repeat" [resolve "Inc"]]).fst (afRun [afCall "repeat" [resolve "Inc"]]).fst
#guard afFailsWith (innermostIsArityMismatch 2 1) [afCall "A_repeat" [resolve "Inc"]]
#guard afSucceedsWith [afCall "CountC" [.listLiteral [num 1, num 2]]] (.atom 2)
-- A builtin alias as a CALLBACK step and as a callback argument: the callable is the builtin.
#guard afSucceedsWith [afCall "map" [.listLiteral [.listLiteral [num 1], .listLiteral [num 1, num 2]], resolve "CountC"]]
  (.listValue [.atom 1, .atom 2])

-- 3. FAMILY DISPATCH through an alias is the family's own: `F = Fact` / `F(1, 2)` is
--    `noMatchingBranch` exactly like `Fact(1, 2)` (named by the WRITTEN callee), recursion inside
--    the target refers to the target, and an alias chain dispatches alike.
#guard afSucceedsWith [afCall "AFact" [num 4]] (.atom 24)
#guard afSucceedsWith [afCall "BFact" [num 3]] (.atom 6)
#guard afFailsWith (innermostIsArityMismatch 1 2) [afCall "AFact" [num 1, num 2]]
#guard afFailsWith (innermostIsArityMismatch 1 2) [afCall "Fact" [num 1, num 2]]

-- 4. AN UNNAMEABLE FAMILY CAN BE ALIASED (`unnameable_family_can_be_aliased`): the alias dispatches
--    as the family ...
#guard afSucceedsWith [afCall "SA" [num 1]] (.atom 1)
#guard afSucceedsWith [afCall "SA" [num (-1)]] (.atom (-1))
#guard afFailsWith (innermostIsNoMatchingBranch "SA") [afCall "SA" [num 0]]
-- ... while a CLOSED lone row asking it for bare forwarding is the front-end error
-- (`unnameable_family_target_cannot_bare_forward`, narrowed Q-77) — and a nameable
-- target forwards by its own names through every alias of it.
def afRejectedWith (rejection : BareForwardingRejection) : Except BareForwardingRejection KatLang.Expr -> Bool
  | .error actual => actual == rejection
  | .ok _ => false

#guard afRejectedWith .noForwardingContract (bareForwardingRowOf "SA" [afCap "x"] ["x"] [] afSign)
#guard reprStr (bareForwardingRowOf "CountC" [afCap "collection"] ["collection"] [] (.builtin .countBuiltin)).toOption
  == reprStr (some (afCall "CountC" [param "collection"]))
#guard afRejectedWith .unforwardableParameter
  (bareForwardingRowOf "CountC" [afCap "items"] ["items"] [] (.builtin .countBuiltin))
#guard afSucceedsWith [afCall "WCount" [.listLiteral [num 1, num 2, num 3]]] (.atom 3)

-- 5. AN ALIAS IS NO INVOCATION: it opens no binding context of its own at any chain length, and
--    evaluates no argument twice (the `Id(7)` inside the argument opens one context in every run).
#guard (afRun [afCall "A" [.listLiteral [.call (resolve "Id") [num 7]]]]).snd
  == (afRun [afCall "Single" [.listLiteral [.call (resolve "Id") [num 7]]]]).snd
#guard (afRun [afCall "C" [.listLiteral [.call (resolve "Id") [num 7]]]]).snd
  == (afRun [afCall "Single" [.listLiteral [.call (resolve "Id") [num 7]]]]).snd
#guard (afChainRun 100 [afCall "L99" [.listLiteral [.call (resolve "Id") [num 7]]]]).snd
  == (afChainRun 100 [afCall "Single" [.listLiteral [.call (resolve "Id") [num 7]]]]).snd

-- 6. CALLABLE IDENTITY IS THE TARGET'S (`alias_callable_identity_is_target`): `PF(OnlyA, Only)`
--    binds the repeated `f` to ONE callable — the alias IS Only's callable — while two different
--    callables are still rejected.
#guard afSucceedsWith [afCall "PF" [resolve "OnlyA", resolve "Only"]] (.atom 0)
#guard afSucceedsWith [afCall "PF" [resolve "Only", resolve "OnlyA"]] (.atom 0)
#guard afFailsWith (fun _ => true) [afCall "PF" [resolve "OnlyA", resolve "Inc"]]

-- 7. AN ALIAS OWNS NO CACHE ENTRY (OD-E, M4★; the KEY still names its binding,
--    `zero_arg_cache_key_carries_the_binding_name` — the binding is the TARGET's): a bare read of
--    the alias `OnlyA` IS Only's read — Only's zero-supply demand under Only's ONE entry — so
--    `OnlyA, Only, OnlyA` evaluates Only's body ONCE (Only binds its empty supply and calls `Id`:
--    two contexts; formerly twice, one entry per binding), and each of the three reads opens the
--    entry of the exported calculation (owner decision 2026-12-12, option B with B1 (ii): `EvalCtx.enterExportedCalculation`). An explicit `OnlyA()` is Only's fresh
--    call; under CACHE-PUB-1 a qualifying zero-supply call that finds the TARGET's entry empty
--    establishes it (the publication origin is the target, never the alias): `OnlyA(), OnlyA` and
--    `OnlyA(), Only` each evaluate once, while `OnlyA, OnlyA()` still evaluates twice.
#guard afSucceedsWith [resolve "OnlyA", resolve "Only", resolve "OnlyA"] (.sequenceValue [.atom 0, .atom 0, .atom 0])
#guard (afRun [resolve "OnlyA", resolve "Only", resolve "OnlyA"]).snd == 5
#guard (afRun [resolve "OnlyA", resolve "Only", resolve "OnlyA"]).snd == (afRun [resolve "Only"]).snd + 2
#guard (afRun [afCall "OnlyA" [], resolve "OnlyA"]).snd == 4
#guard (afRun [resolve "OnlyA", afCall "OnlyA" []]).snd == 6
#guard (afRun [afCall "OnlyA" [], resolve "Only"]).snd == 4
-- A ZERO-PARAMETER target is aliased too since M4★ (`ZA = Z` is a transparent reference; only a
-- CLOSED body still reads `declaresParameterizedStructure`,
-- `zero_parameter_user_algorithm_is_not_an_alias_target`): `ZA, Z, ZA` reads Z's ONE entry and
-- evaluates Z's body once (its `Id` call), each read opening its entry.
#guard afSucceedsWith [resolve "ZA", resolve "Z", resolve "ZA"] (.sequenceValue [.atom 3, .atom 3, .atom 3])
#guard (afRun [resolve "ZA", resolve "Z", resolve "ZA"]).snd == 4
#guard (afRun [resolve "ZA", resolve "ZA"]).snd == (afRun [resolve "Z"]).snd + 1
-- A call through it is Z's own fresh call (its entry, its own binding context and `Id`'s), which on an
-- empty entry establishes Z's entry (CACHE-PUB-1, target origin): the later bare `Z` reads it,
-- exactly as after the direct `Z()`; the target's arity contract stands (`ZA(1)` is Z's rejection).
#guard (afRun [afCall "ZA" [], resolve "Z"]).snd == 4
#guard (afRun [afCall "ZA" [], resolve "Z"]).snd == (afRun [afCall "ZA" []]).snd + 1
#guard (afRun [afCall "ZA" [], resolve "Z"]).snd == (afRun [afCall "Z" [], resolve "Z"]).snd
#guard afFailsWith (innermostIsArityMismatch 0 1) [afCall "ZA" [num 1]]

-- 8. NAVIGATION (M4★): the STRUCTURE chase follows a REFERENCE and stops at a CARRIER. Written
--    `LibA.K` navigates the target's members exactly like `Lib.K` (formerly a fallback failure),
--    while the carrier `LibC` declares only its own members and inherits none from its forwarding
--    target, so `LibC.K` falls back lexically and fails. Passing is WHOLE-ALGORITHM TRANSPORT: a
--    reference passed as an argument is its target (`Navigate(LibA)` navigates Lib's K exactly like
--    `Navigate(Lib)`), while a passed carrier stays the carrier, so `Navigate(LibC)` misses K
--    exactly like the written `LibC.K`.
#guard afSucceedsWith [.dotMember (resolve "Lib") "K" (resolve "K") none] (.atom 5)
#guard afSucceedsWith [.dotMember (resolve "LibA") "K" (resolve "K") none] (.atom 5)
#guard afFailsWith (fun _ => true) [.dotMember (resolve "LibC") "K" (resolve "K") none]
#guard afSucceedsWith [afCall "Navigate" [resolve "Lib"]] (.atom 5)
#guard afSucceedsWith [afCall "Navigate" [resolve "LibA"]] (.atom 5)
#guard afFailsWith (fun _ => true) [afCall "Navigate" [resolve "LibC"]]
-- ... while a CALL through the carrier forwards to Lib with exactly its supply.
#guard afSucceedsWith [afCall "LibC" [num 8]] (.atom 8)
#guard afSucceedsWith [afCall "LibA" [num 8]] (.atom 8)

-- 9. HOST-BUILT ALIAS TREES the surface pass never forms are rejected before evaluation: a cycle
--    (`staticAliasCycle`) and a target that is not a static path.
def afHostRoot (props : List (String × Algorithm)) (out : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] props out)

def afHostFails (props : List (String × Algorithm)) (out : List KatLang.Expr) (message : String) : Bool :=
  match KatLang.runResult (afHostRoot props out) with
  | .error err => innermostIsIllegalInEval message err
  | .ok _ => false

#guard afHostFails [("X", afAlias "Y"), ("Y", afAlias "X")] [afCall "X" [num 1]] KatLang.aliasCycleMessage
#guard afHostFails [("X", afAlias "X")] [afCall "X" [num 1]] KatLang.aliasCycleMessage
#guard afHostFails [("X", .alias none [] [] (num 1))] [afCall "X" []]
  (KatLang.aliasTargetNotStaticPathMessage "(num)")

def afHostScopeCycle (cyclicFirst : Bool) : KatLang.Expr :=
  let shared := afAlias "F"
  let terminal := alg ["x"] [] [] [param "x"]
  let safe := algPrivate [] [] [("A", shared), ("F", terminal)] []
  let cyclic := algPrivate [] [] [("A", shared), ("F", afAlias "A")] []
  let owners := if cyclicFirst then [("Cyclic", cyclic), ("Safe", safe)]
    else [("Safe", safe), ("Cyclic", cyclic)]
  afHostRoot owners [num 99]

#guard [false, true].all fun cyclicFirst =>
  match KatLang.runResult (afHostScopeCycle cyclicFirst) with
  | .error error => innermostIsIllegalInEval KatLang.aliasCycleMessage error
  | .ok _ => false

def afHostScopeRevisit : KatLang.Expr :=
  let shared := afAlias "F"
  let terminal := alg ["x"] [] [] [param "x"]
  let lib := algPrivate [] [] [("A", shared), ("F", terminal)] []
  let indirect := Algorithm.alias none [] [] (.dotMember (resolve "Lib") "A" (resolve "A") none)
  afHostRoot [("A", shared), ("F", indirect), ("Lib", lib)] [afCall "A" [num 5]]

#guard match KatLang.runResult afHostScopeRevisit with
  | .ok value => value == .atom 5
  | .error _ => false

-- THE STRATIFIED OPEN STRUCTURE OF A LONG CHAIN (`openStructureFuel`, November 2026): the walk's fuel
-- is a structured bound — one more than the aliases of its static world — so an admitted ACYCLIC chain
-- of any length opens its target: here 4,100 references, past the former constant fuel of 4096, which
-- reported this chain as a cycle. The long chain is resolved directly (`resolveOpen`), because the
-- pre-evaluation gate's chase from every alias is quadratic in a chain's length; the whole run is
-- guarded on a short chain. A host-built cycle through a reference RECEIVER (`A = B.C` / `B = A`),
-- which the static gate (`staticAliasCycle`) does not see, is still the alias cycle, opened at either
-- alias (C#: `OpenStructureChainTests`).
def afOpenChainLib : Algorithm := Algorithm.mk none [] [] [KatLang.publicProp "X" (alg [] [] [] [num 7])] []

def afOpenChainRoot (length : Nat) : Algorithm :=
  algPrivate [] [resolve s!"A{length}"]
    (("A0", afOpenChainLib) :: (List.range length).map fun i => (s!"A{i + 1}", afAlias s!"A{i}"))
    [resolve "X"]

def afOpenChainProvides (length : Nat) : Bool :=
  let root := KatLang.wireToCaller { callStack := [KatLang.preludeAlg] } (afOpenChainRoot length)
  match ((KatLang.resolveOpen (resolve s!"A{length}") { callStack := [root, KatLang.preludeAlg] }).runState
      EvalState.empty).fst with
  | .ok (.mk _ _ _ props _ _, _) => props.any (·.name == "X")
  | _ => false

#guard afOpenChainProvides 4100
#guard KatLang.openStructureFuel afOpenChainLib == 0
#guard match KatLang.runResult (.algorithmExpr (afOpenChainRoot 300)) with
  | .ok value => value == .atom 7
  | .error _ => false

def afReceiverCycleRoot (opened : String) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [resolve opened]
    [("A", .alias none [] [] (.dotMember (resolve "B") "C" (resolve "C") none)), ("B", afAlias "A")]
    [resolve "Y"])

#guard ["A", "B"].all fun opened =>
  match KatLang.runResult (afReceiverCycleRoot opened) with
  | .error error => innermostIsIllegalInEval KatLang.aliasCycleMessage error
  | .ok _ => false

-- NESTED RECEIVER WALKS (November 2026): a member path whose receiver is itself a member-path
-- reference, n deep — `Z0 = Lib`, `Zk = Z(k-1).N` with `Lib.N = Lib` — and the MIXED form with a
-- bare-name reference between each pair (`Dk = Z(k-1)`, `Zk = Dk.N`). Each receiver walk runs on its
-- enclosing path's remaining fuel, which the wired target's alias count bounds. The C# walk keeps the
-- receivers on an explicit stack (`Evaluator.OpenStructure`) and pins the same outcomes — the provider,
-- a cycle met in the innermost receiver, a never-accessible member there (`OpenStructureChainTests`,
-- `EvaluatorOpenChainStackProcessTests.NestedReceiverChain_CompletesOnSmallThreads`). As above, the long
-- chain is resolved directly and the whole run is guarded on short chains.
def afReceiverLib (more : List KatLang.PropDef := []) : Algorithm :=
  Algorithm.mk none [] []
    ([KatLang.publicProp "X" (alg [] [] [] [num 7]), KatLang.publicProp "N" (afAlias "Lib")] ++ more) []

def afMemberRef (receiver member : String) : Algorithm :=
  .alias none [] [] (.dotMember (resolve receiver) member (resolve member) none)

/-- `Z0 = first`, then `Zk = Z(k-1).N`, or `Dk = Z(k-1)` and `Zk = Dk.N` when `mixed`. -/
def afReceiverChain (length : Nat) (mixed : Bool) (first : Algorithm) : List (String × Algorithm) :=
  ("Z0", first) :: (List.range length).flatMap fun i =>
    if mixed then [(s!"D{i + 1}", afAlias s!"Z{i}"), (s!"Z{i + 1}", afMemberRef s!"D{i + 1}" "N")]
    else [(s!"Z{i + 1}", afMemberRef s!"Z{i}" "N")]

def afReceiverChainRoot (length : Nat) (mixed : Bool) (lib : Algorithm := afReceiverLib)
    (first : Algorithm := afAlias "Lib") (more : List (String × Algorithm) := []) (read : String := "X") :
    Algorithm :=
  algPrivate [] [resolve s!"Z{length}"] (("Lib", lib) :: more ++ afReceiverChain length mixed first) [resolve read]

def afReceiverChainProvides (length : Nat) (mixed : Bool) : Bool :=
  let root := KatLang.wireToCaller { callStack := [KatLang.preludeAlg] } (afReceiverChainRoot length mixed)
  match ((KatLang.resolveOpen (resolve s!"Z{length}") { callStack := [root, KatLang.preludeAlg] }).runState
      EvalState.empty).fst with
  | .ok (.mk _ _ _ props _ _, _) => props.any (·.name == "X")
  | _ => false

#guard afReceiverChainProvides 300 false
#guard afReceiverChainProvides 300 true
#guard [false, true].all fun mixed =>
  match KatLang.runResult (.algorithmExpr (afReceiverChainRoot 24 mixed)) with
  | .ok value => value == .atom 7
  | .error _ => false

-- A cycle met in the innermost receiver walk — `Z0 = A` with `A = B.C` / `B = A` — is the alias cycle at
-- the bottom of the chain: every enclosing walk is still on the path.
def afReceiverCycleAtDepth (length : Nat) : Bool :=
  match KatLang.runResult (.algorithmExpr (afReceiverChainRoot length false (first := afAlias "A")
      (more := [("A", afMemberRef "B" "C"), ("B", afAlias "A")]) (read := "Y"))) with
  | .error error => innermostIsIllegalInEval KatLang.aliasCycleMessage error
  | .ok _ => false

#guard [1, 24].all afReceiverCycleAtDepth

-- A member that is never accessible (a conditional branch's own declaration) as the innermost receiver's
-- step (`Z0 = Lib.S`) is refused as that receiver's `localOnlyProperty`, named as written.
def afReceiverInaccessibleAtDepth (length : Nat) : Bool :=
  let lib := afReceiverLib [{ name := "S", alg := afAlias "Lib", isPublic := true, exposure := .localConditional }]
  match KatLang.runResult (.algorithmExpr (afReceiverChainRoot length false lib (afMemberRef "Lib" "S"))) with
  | .error error => innermostIsLocalOnlyProperty "Lib" "S" .localConditional error
  | .ok _ => false

#guard [1, 24].all afReceiverInaccessibleAtDepth

-- 10. THE BARE-FORWARDING DECISION: by name, never renamed, never positional, never added to the
--    closed list, never reshaped from same-named leaves.
-- (B) `F(p)` / `A(p) = F` forwards; (C) `F(q)` / `A(p) = F` is rejected, never `F(p)`.
#guard reprStr (bareForwardingRow "Double" [afCap "x"] ["x"] [] [afCap "x"])
  == reprStr (some (afCall "Double" [param "x"]))
#guard (bareForwardingRow "Other" [afCap "x"] ["x"] [] [afCap "y"]).isNone
-- (F) `F(p, q)` / `A(p) = F` is rejected, never an inferred `q`; (G) an unused `A` parameter is fine.
#guard (bareForwardingRow "F" [afCap "p"] ["p"] [] [afCap "p", afCap "q"]).isNone
#guard reprStr (bareForwardingRow "Double" [afCap "x", afCap "unused"] ["x", "unused"] [] [afCap "x"])
  == reprStr (some (afCall "Double" [param "x"]))
-- Not positional: `G(x, y) = Sub` with `Sub(y, x)` is `Sub(y, x)`.
#guard reprStr (bareForwardingArguments [afCap "x", afCap "y"] ["x", "y"] [] afSubSignature)
  == reprStr (some [param "y", param "x"])
-- Structural compatibility is whole-pattern: `G(x) = Single` and `G(x, y) = Add` are rejected,
-- `G([x]) = Single` and `G((a, b)) = Add` forward the same pattern rebuilt as its own kind.
#guard (bareForwardingRow "Single" [afCap "x"] ["x"] [] afSingleSignature).isNone
#guard (bareForwardingRow "Add" [afCap "a", afCap "b"] ["a", "b"] [] afAddSignature).isNone
#guard reprStr (bareForwardingRow "Single" afSingleSignature ["x"] [] afSingleSignature)
  == reprStr (some (afCall "Single" [.listLiteral [param "x"]]))
#guard (bareForwardingRow "Add" [.sequenceValue [afCap "x", afCap "y"]] ["x", "y"] [] afAddSignature).isNone
-- A whole value needs a top-level binding: `F(v)` / `G([v]) = F` is rejected.
#guard (bareForwardingRow "Id" [.listValue [afCap "v"]] ["v"] [] [afCap "v"]).isNone
-- Renaming the callee's binders may invalidate bare forwarding (intentional), never an explicit call.
#guard (bareForwardingRow "Double" [afCap "x"] ["x"] [] [afCap "value"]).isNone
-- A collector nothing of its name supplies receives nothing, so the row is the bare name (Q-03).
#guard reprStr (bareForwardingRow "Coll" [afCap "p"] ["p"] [] afCollSignature) == reprStr (some (resolve "Coll"))
-- A clause branch forwards the binders of its own pattern: `W(n) = F10` forwards, `W(0) = Id`
-- (a pattern that binds no `v`) is rejected.
#guard (bareForwardingRow "Id" (Pattern.bareForwardingOwn (.litInt 0)) (Pattern.boundNames (.litInt 0))
  [] [afCap "v"]).isNone

-- 11. THE BARE-FORWARDING LAW, evaluated: the rebuilt call reads the existing bindings.
#guard afSucceedsWith [afCall "Forward" [num 5]] (.atom 10)
#guard afFailsWith (innermostIsArityMismatch 1 2) [afCall "Forward" [num 5, num 6]]
#guard afSucceedsWith [afCall "ForwardUnused" [num 5, num 999]] (.atom 10)
#guard afSucceedsWith [afCall "GSub" [num 10, num 3]] (.atom (-7))
#guard afSucceedsWith [afCall "GSubExplicit" [num 10, num 3]] (.atom 7)
#guard afSucceedsWith [afCall "SameShape" [.listLiteral [num 7]]] (.atom 7)
#guard afSucceedsWith [afCall "SameShape" [.listLiteral [.listLiteral [num 7]]]] (.listValue [.atom 7])
#guard afFailsWith innermostIsAnyTypeMismatch [afCall "SameShape" [num 7]]
#guard afSucceedsWith [afCall "GPair" [.capture [num 2, num 3]]] (.atom 5)
-- A collector re-spreads its supplied range, 0, 1 and N arguments alike; the SOURCE kind decides.
#guard afSucceedsWith [afCall "GColl" []] (.listValue [])
#guard afSucceedsWith [afCall "GColl" [num 1]] (.listValue [.atom 1])
#guard afSucceedsWith [afCall "GColl" [num 1, num 2]] (.listValue [.atom 1, .atom 2])
#guard afSucceedsWith [afCall "GOne" [.capture [num 1, num 2]]] (.listValue [.sequenceValue [.atom 1, .atom 2]])
#guard afSucceedsWith [afCall "GList" [num 1, num 2]] (.listValue [.atom 1, .atom 2])
-- A structural source rebuilds its own kind and shape.
#guard afSucceedsWith [afCall "GMid" [.listLiteral [num 1, num 2, num 3, num 4]]]
  (.listValue [.atom 1, .listValue [.atom 2, .atom 3], .atom 4])
-- Repeated names: Q's one binding reaches both occurrences, `P(x, x)`.
#guard afSucceedsWith [afCall "GP" [num 7]] (.atom 7)
-- (E) A callee that needs nothing is read; a collector-only callee receiving nothing is its value.
#guard afSucceedsWith [afCall "Always" [num 999]] (.atom 10)
#guard afSucceedsWith [afCall "GRead" [num 9]] (.listValue [])
-- A clause branch forwards its binder.
#guard afSucceedsWith [afCall "W" [num 0]] (.atom 0)
#guard afSucceedsWith [afCall "W" [num 3]] (.atom 30)
-- Q-04: the enclosing binding is reused when the local list does not declare the name, and a
-- local parameter of the same name is nearer.
#guard afSucceedsWith [afCall "OuterX" [num 100]] (.atom 100)
#guard afSucceedsWith [afCall "OuterOwn" [num 100]] (.atom 5)
-- Bare forwarding adds exactly its OWN binding context and evaluates the argument once.
#guard (afRun [afCall "Forward" [.call (resolve "Id") [num 5]]]).snd
  == (afRun [afCall "Double" [.call (resolve "Id") [num 5]]]).snd + 1

-- 12. EXPLICIT CALLS ARE DIFFERENT (D): `ExplicitOther(x) = Other(x)` passes its argument whatever
--    Other calls its parameter, and `Explicit(x) = Single(x)` passes its whole x as Single's list.
#guard afSucceedsWith [afCall "ExplicitOther" [num 5]] (.atom 10)
#guard afSucceedsWith [afCall "Explicit" [.listLiteral [num 7]]] (.atom 7)
#guard afFailsWith innermostIsAnyTypeMismatch [afCall "Explicit" [num 7]]

-- 13. FORMULA LIFTING (H) is a separate mechanism: the open formula takes Double's `x`.
#guard afSucceedsWith [afCall "Formula" [num 5]] (.atom 11)

-- 14. THE WRITTEN-CALL LAW (J): a formula's parameters are the names written in it, and the
--    callee's binder names are encapsulated — renaming Add's binders changes no outcome.
#guard afSucceedsWith [afCall "Construct" [num 7]] (.atom 7)
#guard afSucceedsWith [afCall "F" [num 2, num 3]] (.atom 5)
#guard [[num 2, num 3], [num 7], [.capture [num 1, num 2]], [num 2, resolve "Bad"]].all fun supply =>
  afSameOutcome (afRun [afCall "F" supply]).fst (afRun [afCall "FR" supply]).fst

-- 15. A host-built unpacking receiver has no written delimiters. Its display can coincide
-- with its children, but its contract cannot: list [x, y] and list [unpacking [x, y]]
-- consume different structures. The same distinction matters for binderless groups.
-- C# twin: HostBuiltBareForwarding_ComparesStructureRatherThanDisplay.
#guard [[], [afCap "x", afCap "y"]].all fun items =>
  let flat : ParameterPattern := .listValue items
  let nested : ParameterPattern := .listValue [.unpacking items]
  !flat.sameContract nested && !nested.sameContract flat &&
  (bareForwardingRow "F" [flat] (afNames [flat]) [] [nested]).isNone &&
  (bareForwardingRow "F" [nested] (afNames [nested]) [] [flat]).isNone

-- 16. RUNTIME-TARGET ALIASES (META-S3-2; FWD-02 D1/D2/D3; M4★ L-RUN): an alias whose row is a
--    RUNTIME ROW (`Expr.isRuntimeAliasRow`: a parameter, an `.Algorithm` link, a parameter-rooted
--    member path) calls the identity its binding cell projects WHATEVER its arity, with exactly the
--    written new supply; when the projection supplies no identity (a value) it is the alias's VALUE
--    VIEW (`Algorithm.aliasPropertyView`), whose zero-supply call reads the binding cell and whose
--    nonempty call is the arity rejection. Its bare read is the binding cell's VALUE. The C# front end
--    classifies such a body only after Q-75 inference and formula lifting left it parameterless
--    (Option A; FORMAL-02: a front-end fact). Laws: `KatLangArityLaws/RuntimeAlias.lean`; whole-program
--    guards with heap evidence: `KatLangArityLaws/RuntimeAliasGuards.lean`.

/-- `Sq(x) = x * x`, `Use(f) = { A = f ⏎ A(9), A(2) }`, `UseV(f) = { A = f ⏎ A + 1 }`,
    `Chain(f) = { B = A ⏎ A = f ⏎ B(3) }` (a link declared before its target). -/
def afRuntimeRoot (out : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] []
    [ ("Sq", alg ["x"] [] [] [.binary .mul (param "x") (param "x")])
    , ("Use", algPrivate ["f"] [] [("A", .alias none [] [] (param "f"))]
        [afCall "A" [num 9], afCall "A" [num 2]])
    , ("UseV", algPrivate ["f"] [] [("A", .alias none [] [] (param "f"))]
        [.binary .add (resolve "A") (num 1)])
    , ("Chain", algPrivate ["f"] [] [("B", afAlias "A"), ("A", .alias none [] [] (param "f"))]
        [afCall "B" [num 3]]) ]
    out)

def afRuntimeRun (out : List KatLang.Expr) : Except Error Result × Nat :=
  let (result, state) := (runResultM (afRuntimeRoot out)).runState EvalState.empty
  (result, state.nextBindingContext - 1)

def afRuntimeSucceedsWith (out : List KatLang.Expr) (expected : Result) : Bool :=
  match (afRuntimeRun out).fst with
  | .ok value => value == expected
  | .error _ => false

def afFailsWithArity (r : Except Error Result) (expected actual : Nat) : Bool :=
  match r with
  | .error err =>
      match afInnermost err with
      | .arityMismatch e a => e == expected && a == actual
      | _ => false
  | .ok _ => false

-- D1/D3: the supplied callable, called afresh with each written supply.
#guard afRuntimeSucceedsWith [afCall "Use" [resolve "Sq"]] (.sequenceValue [.atom 81, .atom 4])
-- The bare read is the parameter's own VALUE; a value supplies no identity (the ordinary property).
#guard afRuntimeSucceedsWith [afCall "UseV" [num 5]] (.atom 6)
#guard afFailsWithArity (afRuntimeRun [afCall "Use" [num 5]]).fst 0 1
-- A chain link declared before its runtime target is the same callable.
#guard afRuntimeSucceedsWith [afCall "Chain" [resolve "Sq"]] (.atom 9)
-- An alias is no invocation: through the runtime alias, `Use(Sq)` opens Use's context and Sq's two,
-- exactly as `Ap(f, x) = f(x)` would — nothing for the alias itself.
#guard (afRuntimeRun [afCall "Use" [resolve "Sq"]]).snd == 3

-- ALIAS-CELL-LIFETIME (November 2026; owner decision 2026-11-15, PROPERTY LIFETIME): the binding cell
-- of a runtime alias lives as long as the cache entry of the same row written as a property would
-- (`aliasBindingCellKey`). EXPORTED alias: one cell per OWNING INVOCATION — every actual call of its
-- owner has a fresh cell, and a read from outside every call has the one run-scoped cell (the
-- inner-property lifetime rule, November 2026; one cell per run from 2026-11-15 until then).
-- LOCAL-ONLY alias: one cell per declaring
-- binding context — property-style reads share it, an explicit call gets a fresh one. Each program's
-- PROPERTY TWIN (the same row as an ordinary property) is the oracle and is guarded beside it.
-- `Cap(meta r) = r`, `Ten(x) = x * 10`, `Hun(x) = x * 100`,
-- `Pick(n) = if(n == 1, Cap(Ten(0)), Cap(Hun(0)))`: `Pick(tick()).Algorithm` is `Ten` in the cell
-- established first and `Hun` in a later one, so `(10, 10)` is ONE cell and `(10, 100)` two.
-- `GT(x) = tick() + x * 0`.
def afTick : KatLang.Expr := .call (resolve "tick") []
def afCapture (callee : String) : KatLang.Expr := afCall "Cap" [afCall callee [num 0]]
def afLifetimePrelude : List (String × Algorithm) :=
  [ ("Cap", KatLang.algWithParameters [{ name := "r", kind := .metaRef }] [] [] [param "r"])
  , ("Ten", alg ["x"] [] [] [.binary .mul (param "x") (num 10)])
  , ("Hun", alg ["x"] [] [] [.binary .mul (param "x") (num 100)])
  , ("Pick", alg ["n"] [] []
      [.call (resolve "if") [.compare .eq (param "n") (num 1), afCapture "Ten", afCapture "Hun"]])
  , ("GT", alg ["x"] [] [] [.binary .add afTick (.binary .mul (param "x") (num 0))]) ]

def afLifetimeRun (decls : List KatLang.PropDef) (out : List KatLang.Expr) : Option Result :=
  match KatLang.runResult (.algorithmExpr
      (alg [] [] (KatLang.propsPrivate afLifetimePrelude ++ decls) out)) with
  | .ok value => some value
  | .error _ => none

def afPair (a b : Int) : Result := .sequenceValue [.atom a, .atom b]

-- The EXPORTED row and its property twin: `A = Pick(tick()).Algorithm` / `A(1)` against
-- `P = Pick(tick())` / `P.Algorithm(1)`.
def afPicked : KatLang.Expr := afCall "Pick" [afTick]
def afAlgorithmOf (receiver : KatLang.Expr) : KatLang.Expr :=
  .dotMember receiver "Algorithm" (resolve "Algorithm") none
def afExportedAlias : Algorithm := .alias none [] [] (afAlgorithmOf afPicked)
def afTwinCall : KatLang.Expr := .dotCall (resolve "P") "Algorithm" (some [num 1])
def afTwinMemberCall (owner : String) : KatLang.Expr :=
  .dotCall (.dotCall (resolve owner) "P" none) "Algorithm" (some [num 1])

-- e4: `Outer(k) = { A = Pick(tick()).Algorithm ⏎ A(1) }` / `Outer(0), Outer(0)` — every call of the
-- owner has a fresh cell, so the second receiver ticks again and picks `Hun` (under the run-wide
-- exported cell of 2026-11-15: `(10, 10)`).
#guard afLifetimeRun
    [KatLang.privateProp "Outer" (algPrivate ["k"] [] [("A", afExportedAlias)] [afCall "A" [num 1]])]
    [afCall "Outer" [num 0], afCall "Outer" [num 0]] == some (afPair 10 100)
#guard afLifetimeRun
    [KatLang.privateProp "Outer" (algPrivate ["k"] [] [("P", alg [] [] [] [afPicked])] [afTwinCall])]
    [afCall "Outer" [num 0], afCall "Outer" [num 0]] == some (afPair 10 100)
-- esc: `Outer(k) = { public A = Pick(tick()).Algorithm ⏎ A(1) }` / `Outer(0), Outer.A(1)` — the member
-- read from outside the owner has the separate run-scoped cell, apart from the call's (under the
-- run-wide exported cell: `(10, 10)`).
#guard afLifetimeRun
    [KatLang.privateProp "Outer" (alg ["k"] [] [KatLang.publicProp "A" afExportedAlias] [afCall "A" [num 1]])]
    [afCall "Outer" [num 0], .call (.dotCall (resolve "Outer") "A" none) [num 1]] == some (afPair 10 100)
#guard afLifetimeRun
    [KatLang.privateProp "Outer" (alg ["k"] [] [KatLang.publicProp "P" (alg [] [] [] [afPicked])] [afTwinCall])]
    [afCall "Outer" [num 0], afTwinMemberCall "Outer"] == some (afPair 10 100)
-- Two reads from outside share that one run-scoped cell.
#guard afLifetimeRun
    [KatLang.privateProp "Outer" (alg ["k"] [] [KatLang.publicProp "A" afExportedAlias] [afCall "A" [num 1]])]
    [.call (.dotCall (resolve "Outer") "A" none) [num 1], .call (.dotCall (resolve "Outer") "A" none) [num 1]]
    == some (afPair 10 10)
#guard afLifetimeRun
    [KatLang.privateProp "Outer" (alg ["k"] [] [KatLang.publicProp "P" (alg [] [] [] [afPicked])] [afTwinCall])]
    [afTwinMemberCall "Outer", afTwinMemberCall "Outer"] == some (afPair 10 10)
-- e3: `F(k) = { Outer = { U = k + 0 ⏎ A = Pick(tick()).Algorithm ⏎ A(1) } ⏎ Outer(), Outer() }` — each
-- explicit call of `Outer` has a fresh cell, and the unused local-only sibling `U` changes nothing
-- (before ALIAS-CELL-LIFETIME: `(10, 100)` with `U` against `(10, 10)` without it; under the
-- run-wide exported cell: `(10, 10)` for both).
def afSiblingOwner (sibling : Bool) (member : KatLang.PropDef) (row : KatLang.Expr) : KatLang.PropDef :=
  KatLang.privateProp "F" (alg ["k"] []
    [KatLang.privateProp "Outer" (alg [] []
      ((if sibling then
          [KatLang.privateLocalProp "U" (.localCapturedAncestorParams ["k"])
            (alg [] [] [] [.binary .add (param "k") (num 0)])]
        else []) ++ [member])
      [row])]
    [afCall "Outer" [], afCall "Outer" []])
#guard [false, true].all fun sibling =>
  afLifetimeRun [afSiblingOwner sibling (KatLang.privateProp "A" afExportedAlias) (afCall "A" [num 1])]
    [afCall "F" [num 0]] == some (afPair 10 100)
#guard [false, true].all fun sibling =>
  afLifetimeRun [afSiblingOwner sibling (KatLang.privateProp "P" (alg [] [] [] [afPicked])) afTwinCall]
    [afCall "F" [num 0]] == some (afPair 10 100)

-- The LOCAL-ONLY row and its twin: `F(b) = { B = { public A = b.GT ⏎ A + 0 } ⏎ rows }` against
-- `P = b.GT + 0`.
def afLocalOwner (member : KatLang.PropDef) (name : String) (rows : List KatLang.Expr) : KatLang.PropDef :=
  KatLang.privateProp "F" (alg ["b"] []
    [KatLang.privateLocalProp "B" (.localCapturedAncestorParams ["b"])
      (alg [] [] [member] [.binary .add (resolve name) (num 0)])]
    rows)
def afExtension : KatLang.Expr := .dotCall (param "b") "GT" none
def afLocalAlias : KatLang.PropDef :=
  KatLang.publicLocalProp "A" (.localCapturedAncestorParams ["b"]) (.alias none [] [] afExtension)
def afLocalTwin : KatLang.PropDef :=
  KatLang.publicLocalProp "P" (.localCapturedAncestorParams ["b"])
    (alg [] [] [] [.binary .add afExtension (num 0)])
def afMember (name : String) : KatLang.Expr := .dotCall (resolve "B") name none

-- spec1: `B.A, B` (formerly `(1, 2)`).
#guard afLifetimeRun [afLocalOwner afLocalAlias "A" [afMember "A", resolve "B"]] [afCall "F" [num 5]]
  == some (afPair 1 1)
#guard afLifetimeRun [afLocalOwner afLocalTwin "P" [afMember "P", resolve "B"]] [afCall "F" [num 5]]
  == some (afPair 1 1)
-- spec3: `B, B, B.A, B.A, B(), B.A` (formerly `(1, 1, 2, 2, 3, 2)`).
def afSpec3 (name : String) : List KatLang.Expr :=
  [resolve "B", resolve "B", afMember name, afMember name, afCall "B" [], afMember name]
def afSpec3Value : Result := .sequenceValue [.atom 1, .atom 1, .atom 1, .atom 1, .atom 2, .atom 1]
#guard afLifetimeRun [afLocalOwner afLocalAlias "A" (afSpec3 "A")] [afCall "F" [num 5]] == some afSpec3Value
#guard afLifetimeRun [afLocalOwner afLocalTwin "P" (afSpec3 "P")] [afCall "F" [num 5]] == some afSpec3Value

--------------------------------------------------------------------------------
-- ALIAS-UNIFY-1 review: an alias step's route decision, and an alias receiver's frames
--------------------------------------------------------------------------------
-- `A = A.Algorithm`: an alias step's `.Algorithm` route reads its receiver's STRUCTURE in the asking
-- chase's STRUCTURE context (`aliasStepIsRuntime`, `aliasStructureContext`; none for an invocation or
-- VALUE chase), so a receiver whose structure computation leads back into itself — here one level down,
-- in the receiver's own structure chase — is a cycle INSIDE the decision — a runtime step — and the
-- projection then re-enters its own flight:
-- the ordinary demand cycle (NEED-09), never an unbounded re-entry of the decision. The two-alias form
-- `A = B.Algorithm`, `B = A` is the same cycle through a static link.
def afIsDemandCycle : Error → Bool
  | .withContext _ inner => afIsDemandCycle inner
  | .demandCycle => true
  | _ => false

def afLink (receiver : String) : Algorithm :=
  .alias none [] [] (.dotMember (resolve receiver) "Algorithm" (resolve "Algorithm") none)

#guard match KatLang.runResult (.algorithmExpr (algPrivate [] [] [("A", afLink "A")] [resolve "A"])) with
  | .error err => afIsDemandCycle err
  | .ok _ => false
#guard match KatLang.runResult (.algorithmExpr (algPrivate [] [] [("A", afLink "B"), ("B", afAlias "A")] [afCall "B" [num 1]])) with
  | .error err => afIsDemandCycle err
  | .ok _ => false

-- The `.string` receiver of a binding P with no output: a DIRECT receiver is framed by the dot edge alone
-- (exactly as before M4★), while a receiver reached THROUGH an alias — a reference `RP = P` or a carrier
-- `CP = { P }` — names the TERMINAL binding P, exactly what the alias's former row read reported. C#:
-- `EvalDotStringLexicalPropertyReceiver` / `EvalAliasDotStringLexicalReceiver`.
def afFrameError (row : KatLang.Expr) : Option Error :=
  match KatLang.runResult (.algorithmExpr (algPrivate [] []
      [ ("P", alg [] [] [KatLang.privateProp "Q" (alg [] [] [] [num 1])] [])
      , ("RP", afAlias "P")
      , ("CP", .alias none [] [] (resolve "P") none false) ]
      [row])) with
  | .error err => some err
  | .ok _ => none

#guard match afFrameError (.dotCall (resolve "P") "string" none) with
  | some err => innermostIsMissingOutput err && !hasContext "while evaluating property P" err
  | none => false
#guard match afFrameError (.dotCall (resolve "RP") "string" none) with
  | some err => innermostIsMissingOutput err && hasContext "while evaluating property P" err
  | none => false
#guard match afFrameError (.dotCall (resolve "CP") "string" none) with
  | some err => innermostIsMissingOutput err && hasContext "while evaluating property P" err
  | none => false

--------------------------------------------------------------------------------
-- HP-35: an alias whose `.Algorithm` route selects a DECLARED member (December 2026)
--------------------------------------------------------------------------------
-- `A = Box.Algorithm` with Box declaring `Algorithm`: the alias step's route decision
-- (`aliasStepIsRuntime` → `aliasRouteIsIntrinsicWith` → `selectDotEdge`) is a STATIC step — the
-- declared member is selected, member-first — and only a structural miss is the intrinsic (a
-- runtime step). A member declared only in a clause family's branch is no hit and no miss: still
-- not the intrinsic. The origin binding (`aliasOriginBinding?`, which names the binding `A()`
-- publishes under, OD-E / CACHE-PUB-1) is Box's own `Algorithm` member, for a dotted receiver
-- `Outer.Box` too; a miss and a branch-only member have none. Lean models no front-end verdict, so
-- these steps are those of the host-built cases HP-35a to HP-35j and HP-35m and of the source controls
-- HP-35k/l/n (C# `AliasTargetRows.IsRuntimeRow`: a source edge whose receiver declares the member is a
-- static path that asks no route; a host-built one asks `NavigateRoute` → `IsAlgorithmIntrinsicEdge`,
-- `AlgorithmMemberAliasRouteTests`). The outcomes and cache entries of every HP-35 case are
-- compared in the generated `CoreTests/HostParentDifferential.lean`.
def afRouteRoot (decls : List KatLang.PropDef) : Algorithm :=
  match (KatLang.identifyPropertyExpr (.algorithmExpr (alg [] [] decls []))).run' 0 with
  | .algorithmExpr a => a
  | _ => alg [] [] [] []

def afRouteBase : KatLang.EvalCtx := { callStack := [KatLang.preludeAlg] }

def afRouteCtx (decls : List KatLang.PropDef) : KatLang.EvalCtx :=
  afRouteBase.push (KatLang.wireToCaller afRouteBase (afRouteRoot decls))

def afRouteSelected (ctx : KatLang.EvalCtx) (name : String) : Option Algorithm :=
  match ctx.callStack with
  | top :: _ =>
      match ((KatLang.lookupLexicalPropertyRaw top name ctx).runState EvalState.empty).1 with
      | .ok found => some found.alg
      | .error _ => none
  | [] => none

def afRouteRow (receiver : KatLang.Expr) : KatLang.Expr := .dotCall receiver "Algorithm" none

def afRouteDecls (box : Algorithm) : List KatLang.PropDef :=
  [KatLang.privateProp "Box" box, KatLang.privateProp "A" (.alias none [] [] (afRouteRow (resolve "Box")))]

/-- The route decision of `A`'s step, as the chase asks it: `some false` is the static step. -/
def afRouteStep (decls : List KatLang.PropDef) : Option Bool :=
  let ctx := afRouteCtx decls
  match afRouteSelected ctx "A" with
  | some (step@(.alias _ _ _ target _ _)) =>
      match ((KatLang.aliasStepIsRuntime step target ctx []).runState EvalState.empty).1 with
      | .ok runtime => some runtime
      | .error _ => none
  | _ => none

/-- `A`'s origin binding: its owner's declaration and the binding's name. -/
def afRouteOrigin (decls : List KatLang.PropDef) : Option (Option (Option KatLang.PropertyIdentity × String)) :=
  let ctx := afRouteCtx decls
  match afRouteSelected ctx "A" with
  | some step =>
      match ((KatLang.aliasOriginBinding? step ctx).runState EvalState.empty).1 with
      | .ok found => some (found.map fun (owner, binding) => (owner.declarationId, binding.name))
      | .error _ => none
  | none => none

def afRouteDeclarationOf (decls : List KatLang.PropDef) (name : String) : Option KatLang.PropertyIdentity :=
  (afRouteSelected (afRouteCtx decls) name).bind (·.declarationId)

def afDeclaringBox (member : Algorithm) : Algorithm :=
  alg [] [] [KatLang.publicProp "Algorithm" member] [num 0]
def afIncrement : Algorithm := alg ["k"] [] [] [.binary .add (param "k") (num 1)]
def afTicking : Algorithm := alg [] [] [] [.call (.algorithmExpr (.builtin .tickBuiltin)) []]
def afMissBox : Algorithm := alg [] [] [KatLang.publicProp "V" (alg [] [] [] [num 7])] [num 5]
def afBranchBox : Algorithm :=
  .conditional none [] [⟨.bind "x", alg [] [] [KatLang.privateProp "Algorithm" (alg [] [] [] [num 7])] [num 0]⟩]
def afOuterBox : KatLang.Expr := .dotCall (resolve "Outer") "Box" none
def afOuterDecls : List KatLang.PropDef :=
  [ KatLang.privateProp "Outer" (alg [] [] [KatLang.publicProp "Box" (afDeclaringBox afIncrement)] [num 0])
  , KatLang.privateProp "A" (.alias none [] [] (afRouteRow afOuterBox)) ]

-- HP-35a/k, HP-35c/l: a declared member is a static step; HP-35j: a miss is the intrinsic;
-- HP-35i: a branch-only member is never the intrinsic; HP-35e: through `Outer.Box`.
#guard afRouteStep (afRouteDecls (afDeclaringBox afIncrement)) == some false
#guard afRouteStep (afRouteDecls (afDeclaringBox afTicking)) == some false
#guard afRouteStep (afRouteDecls afMissBox) == some true
#guard afRouteStep (afRouteDecls afBranchBox) == some false
#guard afRouteStep afOuterDecls == some false
-- The origin binding is the selected member, declared by Box (by `Outer.Box`); none otherwise.
#guard afRouteDeclarationOf (afRouteDecls (afDeclaringBox afIncrement)) "Box" |>.isSome
#guard afRouteOrigin (afRouteDecls (afDeclaringBox afIncrement))
  == some (some (afRouteDeclarationOf (afRouteDecls (afDeclaringBox afIncrement)) "Box", "Algorithm"))
#guard afRouteOrigin (afRouteDecls (afDeclaringBox afTicking))
  == some (some (afRouteDeclarationOf (afRouteDecls (afDeclaringBox afTicking)) "Box", "Algorithm"))
def afNestedBoxId : Option KatLang.PropertyIdentity := do
  let outer ← afRouteSelected (afRouteCtx afOuterDecls) "Outer"
  let box ← outer.props.find? (·.name == "Box")
  box.alg.declarationId

#guard afNestedBoxId.isSome
#guard afRouteOrigin afOuterDecls == some (some (afNestedBoxId, "Algorithm"))
#guard afRouteOrigin (afRouteDecls afMissBox) == some none
#guard afRouteOrigin (afRouteDecls afBranchBox) == some none

end KatLangTests
