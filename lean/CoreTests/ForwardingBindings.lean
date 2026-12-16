import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (OwnerLevel OwnedDeclaration selectOwnedDeclaration elaboratesToParameter conflictingOwnedNames
  validOwnedDeclarations ForwardingSource forwardingSource forwardParameter alg algPrivate privateProp privateLocalProp
  PropExposure runResult Result Expr Algorithm algWithParameters algWithParameterPatterns)

--------------------------------------------------------------------------------
-- Automatic parameter forwarding preserves existing bindings (Q-04, decided 2026-09-28)
--------------------------------------------------------------------------------
-- THE LAW: automatic parameter forwarding must not change what an existing name
-- refers to. Forwarding reuses PARAMETER bindings only — the referencing body's own,
-- or an accessible captured parameter of an enclosing owner, a clause-branch binder
-- included — and a property, an opened name, a module member or a prelude builtin is
-- never forwarded as a parameter. A new (forwarded) parameter is added only when no
-- parameter binding exists, and it is never what a written name denotes.
--
-- Part 1 pins `forwardingSource` on the owner chains of the C# regression matrix
-- (AutomaticForwardingBindingTests), innermost level first; the prelude is the
-- outermost property level. Part 2 evaluates hand-written ELABORATED trees — the tree
-- the decided rule produces beside the one the superseded rule produced — so the
-- observable difference is pinned in Lean too. (Lean has no surface parser: the
-- derived `forwarding-*` cases of LanguageSpecCases.lean compare the real C#
-- elaborations.)

def fwdLevel (parameters properties : List String) (forwarded : List String := []) : OwnerLevel :=
  { parameters := parameters, properties := properties, forwarded := forwarded }

/-- The prelude's names the matrix meets. -/
def fwdPrelude : OwnerLevel := fwdLevel [] ["pi", "count", "min", "max", "abs", "if"]

-- ── 1. Which binding forwarding reuses ─────────────────────────────────────────

/-- PV-01: `A = y + 1` / `F(y) = { G = y * 1000 + A ⏎ H(y) = G ⏎ H(100) }`. G (level 0)
    forwards A's `y`; F (level 1) binds it, and the written `y` in G denotes that very
    binding. -/
def chainPv01 : List OwnerLevel :=
  [fwdLevel [] [], fwdLevel ["y"] ["G", "H"], fwdLevel [] ["A", "F"], fwdPrelude]

#guard forwardingSource chainPv01 true "y" == .capturedParameter 1
#guard selectOwnedDeclaration chainPv01 "y" == .parameter 1
-- The superseded rule lifted `y` into G's own parameters, and the written `y` then
-- selected G's (level 0) instead of F's (level 1): the rebinding PV-01 observed.
#guard selectOwnedDeclaration ((fwdLevel ["y"] []) :: chainPv01.drop 1) "y" == .parameter 0

-- The body's own written or inferred parameter is reused as before.
#guard forwardingSource [fwdLevel ["y"] [], fwdLevel [] ["A"], fwdPrelude] true "y" == .ownParameter
-- Explicit shadowing stays intentional: `Inner(y)` inside `Outer(y)` forwards its own.
#guard forwardingSource [fwdLevel ["y"] [], fwdLevel ["y"] ["Inner"], fwdLevel [] ["A", "Outer"], fwdPrelude] false "y"
  == .ownParameter

-- Several nested levels: the original binding survives every forwarding layer.
#guard forwardingSource [fwdLevel [] [], fwdLevel [] ["Inner"], fwdLevel ["y"] ["Mid"], fwdLevel [] ["A", "Outer"], fwdPrelude]
  true "y" == .capturedParameter 2

-- A clause-branch binder is a parameter binding like any other.
#guard forwardingSource [fwdLevel [] [], fwdLevel ["n"] ["G"], fwdLevel [] ["A", "F"], fwdPrelude] true "n"
  == .capturedParameter 1

-- A CLOSED body whose FORMULA uses `A` (`F(x) = A + 0` inside G, whose rows use `y`)
-- forwards the captured `y` too; with no parameter binding of the name it forwards nothing.
-- (A lone row `F(x) = A` is not a formula: it is bare forwarding, FWD-02, which reuses the
-- same bindings by name — A's `y` from the enclosing `y`, never F's `x` renamed — and adds
-- none: `bareForwardingArgument`, `CoreTests/AliasForwarding.lean`.)
#guard forwardingSource [fwdLevel ["x"] [], fwdLevel ["y"] ["F"], fwdLevel [] ["A", "G"], fwdPrelude] false "y"
  == .capturedParameter 1
#guard forwardingSource [fwdLevel ["m", "d", "t"] [], fwdLevel [] ["Speed", "KE"], fwdPrelude] false "distance"
  == .unavailable

-- A genuinely unbound dependency still becomes a forwarded parameter of an
-- inferring body.
#guard forwardingSource [fwdLevel [] [], fwdLevel [] ["A", "G"], fwdPrelude] true "y" == .forwardedParameter

-- A same-named PROPERTY is never forwarded: `v = 99` / `Need(v) = v` /
-- `Outer = Need + 1` still gives Outer a forwarded `v`.
#guard forwardingSource [fwdLevel [] [], fwdLevel [] ["v", "Need", "Outer"], fwdPrelude] true "v" == .forwardedParameter
#guard forwardingSource [fwdLevel ["q"] [], fwdLevel [] ["v", "Need", "Outer"], fwdPrelude] false "v" == .unavailable

-- A PRELUDE builtin is never forwarded: `Clamp(x, min, max)` / `Safe = Clamp + 0`
-- gives Safe forwarded `min` and `max`.
#guard forwardingSource [fwdLevel [] [], fwdLevel [] ["Clamp", "Safe"], fwdPrelude] true "min" == .forwardedParameter
#guard forwardingSource [fwdLevel [] [], fwdLevel [] ["Clamp", "Safe"], fwdPrelude] true "max" == .forwardedParameter

-- An OPENED name is never forwarded: opens are not owner levels, so the walk finds
-- nothing and the body receives a forwarded parameter.
#guard forwardingSource [fwdLevel [] [], fwdLevel [] ["Lib", "Need", "Outer"], fwdPrelude] true "v" == .forwardedParameter

-- The never-called root's own inferred names are parameter bindings of the walk, but
-- a nearer property decides first (the root's phantom exemption): then the body
-- forwards its own.
#guard forwardingSource [fwdLevel [] [], fwdLevel ["y"] ["G"], fwdPrelude] true "y" == .capturedParameter 1
#guard forwardingSource [fwdLevel [] [], fwdLevel [] ["y"], fwdLevel ["y"] ["M"], fwdPrelude] true "y" == .forwardedParameter

-- ── 2. A forwarded parameter changes no written binding ────────────────────────

/-- `v = 99` / `Need(v) = v` / `Outer = { Inner = v ⏎ Inner + Need }`: Outer (level 1
    from Inner) receives a forwarded `v`; Inner's written `v` still selects the root
    property (level 2), never Outer's forwarded parameter. -/
def chainPropertyReference : List OwnerLevel :=
  [fwdLevel [] [], fwdLevel [] ["Inner"] ["v"], fwdLevel [] ["v", "Need", "Outer"], fwdPrelude]

#guard selectOwnedDeclaration chainPropertyReference "v" == .property 2
#guard !elaboratesToParameter chainPropertyReference "v"
-- The same chain before forwarding added Outer's `v`: identical selection.
#guard selectOwnedDeclaration (chainPropertyReference.set 1 (fwdLevel [] ["Inner"])) "v" == .property 2
-- The superseded rule made the forwarded name an ordinary owner parameter, and the
-- written `v` then selected Outer's (level 1): 14 where the rule gives 106.
#guard selectOwnedDeclaration (chainPropertyReference.set 1 (fwdLevel ["v"] ["Inner"])) "v" == .parameter 1

-- `forwardParameter` itself: adding a forwarded name to the referencing body leaves
-- every selection of that chain unchanged.
#guard [ "v", "y", "min", "absent" ].all fun name =>
  selectOwnedDeclaration (forwardParameter chainPv01 name) name == selectOwnedDeclaration chainPv01 name
#guard [ "v", "y", "min", "absent" ].all fun name =>
  selectOwnedDeclaration (forwardParameter chainPropertyReference name) name
    == selectOwnedDeclaration chainPropertyReference name

-- A builtin reference stays the builtin: `NeedMin(min) = min + 1` /
-- `Safe = NeedMin + min((3, 4))` — Safe's forwarded `min` is not what `min(...)` calls.
#guard selectOwnedDeclaration [fwdLevel [] [] ["min"], fwdLevel [] ["NeedMin", "Safe"], fwdPrelude] "min" == .property 2

-- ── 3. Declaration validity still sees forwarded parameters ────────────────────

-- `A = y + 1` / `F = { y = 3 ⏎ A }`: the property `y` is never forwarded, so F
-- receives a forwarded `y`, and the two collide exactly as before.
#guard !validOwnedDeclarations [fwdLevel [] ["y"] ["y"], fwdLevel [] ["A", "F"]]
#guard conflictingOwnedNames (fwdLevel [] ["y"] ["y"]) == ["y"]
-- A nested property named like an enclosing forwarded parameter collides too.
#guard !validOwnedDeclarations [fwdLevel [] ["v"], fwdLevel [] ["Mid"] ["v"], fwdLevel [] ["Need", "Outer"]]

-- ── 4. The observable difference, on elaborated trees ──────────────────────────

/-- `A = y + 1`, shared by every tree below. -/
def fwdA : KatLang.Algorithm := alg ["y"] [] [] [.binary .add (.param "y") (.num 1)]

/-- F's body for `G = y * 1000 + <helper>` / `H(y) = G` / `H(100)`. When G reads F's
    `y` (the decided rule, and the inlined helper) it is local to F's activation. -/
def fwdPv01Body (g : KatLang.PropDef) (h : KatLang.PropDef) : KatLang.Algorithm :=
  alg ["y"] [] [g, h] [.call (.resolve "H") [.num 100]]

def fwdLocal (name : String) (body : KatLang.Algorithm) : KatLang.PropDef :=
  { privateLocalProp name (.localCapturedAncestorParams ["y"]) body with requiredOwnerDepths := some [("y", some 0)] }

/-- The decided elaboration: G has no parameter; A receives F's `y`. -/
def fwdPv01Decided : Expr :=
  .algorithmExpr (algPrivate [] [] [("A", fwdA), ("F", fwdPv01Body
    (fwdLocal "G" (alg [] [] [] [.binary .add (.binary .mul (.param "y") (.num 1000)) (.call (.resolve "A") [.param "y"])]))
    (fwdLocal "H" (alg ["y"] [] [] [.resolve "G"])))]
    [.call (.resolve "F") [.num 3]])

/-- The superseded elaboration: G lifted its own `y`, the written `y` followed it, and
    H forwarded ITS `y` (100) into G. -/
def fwdPv01Superseded : Expr :=
  .algorithmExpr (algPrivate [] [] [("A", fwdA), ("F", fwdPv01Body
    (privateProp "G" (alg ["y"] [] [] [.binary .add (.binary .mul (.param "y") (.num 1000)) (.call (.resolve "A") [.param "y"])]))
    (privateProp "H" (alg ["y"] [] [] [.call (.resolve "G") [.param "y"]])))]
    [.call (.resolve "F") [.num 3]])

/-- The helper inlined: `G = y * 1000 + (y + 1)` — the extraction-invariance control. -/
def fwdPv01Inlined : Expr :=
  .algorithmExpr (algPrivate [] [] [("F", fwdPv01Body
    (fwdLocal "G" (alg [] [] [] [.binary .add (.binary .mul (.param "y") (.num 1000)) (.binary .add (.param "y") (.num 1))]))
    (fwdLocal "H" (alg ["y"] [] [] [.resolve "G"])))]
    [.call (.resolve "F") [.num 3]])

#guard match runResult fwdPv01Decided with | .ok (Result.atom 3004) => true | _ => false
#guard match runResult fwdPv01Inlined with | .ok (Result.atom 3004) => true | _ => false
#guard match runResult fwdPv01Superseded with | .ok (Result.atom 100101) => true | _ => false

/-- `Area = width * height` / `Report(width, height) = { Doubled = Area * 2 ⏎
    if(width > 1, Doubled, 0) }` / `Report(3, 4)`: the reused helper is an ordinary
    zero-parameter property, so a neutral `if` argument reads it (24); the superseded
    helper took parameters, and the same argument was an arity error. -/
def fwdReport (doubled : KatLang.PropDef) : Expr :=
  let area := alg ["width", "height"] [] [] [.binary .mul (.param "width") (.param "height")]
  let report := alg ["width", "height"] [] [doubled]
    [.call (.resolve "if") [.compare .gt (.param "width") (.num 1), .resolve "Doubled", .num 0]]
  .algorithmExpr (algPrivate [] [] [("Area", area), ("Report", report)] [.call (.resolve "Report") [.num 3, .num 4]])

def fwdReportDecided : Expr :=
  fwdReport { privateLocalProp "Doubled" (.localCapturedAncestorParams ["height", "width"])
      (alg [] [] [] [.binary .mul (.call (.resolve "Area") [.param "width", .param "height"]) (.num 2)])
    with requiredOwnerDepths := some [("height", some 0), ("width", some 0)] }

def fwdReportSuperseded : Expr :=
  fwdReport (privateProp "Doubled"
    (alg ["width", "height"] [] [] [.binary .mul (.call (.resolve "Area") [.param "width", .param "height"]) (.num 2)]))

#guard match runResult fwdReportDecided with | .ok (Result.atom 24) => true | _ => false
#guard match runResult fwdReportSuperseded with | .error err => innermostIsArityMismatch 2 0 err | _ => false

/-- `v = 99` / `Need(v) = v` / `Outer = { Inner = v ⏎ Inner + Need }` / `Outer(7)`:
    Inner's `v` keeps the root property (106); the superseded rebinding read Outer's
    forwarded `v` (14). -/
def fwdPropertyReference (inner : KatLang.PropDef) : Expr :=
  let outer := alg ["v"] [] [inner]
    [.binary .add (.resolve "Inner") (.call (.resolve "Need") [.param "v"])]
  .algorithmExpr (algPrivate [] []
    [("v", alg [] [] [] [.num 99]), ("Need", alg ["v"] [] [] [.param "v"]), ("Outer", outer)]
    [.call (.resolve "Outer") [.num 7]])

#guard match runResult (fwdPropertyReference (privateProp "Inner" (alg [] [] [] [.resolve "v"]))) with
  | .ok (Result.atom 106) => true | _ => false
-- The superseded rebinding makes `Inner` capture Outer's `v`: a LOCAL-ONLY property (an `exported`
-- one is evaluated detached and could not read it; EXPORTED-DETACHED, November 2026).
#guard match runResult (fwdPropertyReference
    (privateLocalProp "Inner" (.localCapturedAncestorParams ["v"]) (alg [] [] [] [.param "v"]))) with
  | .ok (Result.atom 14) => true | _ => false

/-- `v = 99` / `Need(v) = v` / `Outer = Need + 1` / `Outer(7)`: the root property is
    not forwarded; Outer's forwarded `v` receives the argument (8). -/
def fwdRootPropertyNotForwarded : Expr :=
  .algorithmExpr (algPrivate [] []
    [ ("v", alg [] [] [] [.num 99]), ("Need", alg ["v"] [] [] [.param "v"])
    , ("Outer", alg ["v"] [] [] [.binary .add (.call (.resolve "Need") [.param "v"]) (.num 1)]) ]
    [.call (.resolve "Outer") [.num 7]])

#guard match runResult fwdRootPropertyNotForwarded with | .ok (Result.atom 8) => true | _ => false

/-- Explicit shadowing stays intentional: `Outer(y) = { Inner(y) = y * 2 ⏎
    Inner(10) + y }` / `Outer(3)` is 23. -/
def fwdExplicitShadowing : Expr :=
  .algorithmExpr (algPrivate [] []
    [("Outer", alg ["y"] [] [privateProp "Inner" (alg ["y"] [] [] [.binary .mul (.param "y") (.num 2)])]
      [.binary .add (.call (.resolve "Inner") [.num 10]) (.param "y")])]
    [.call (.resolve "Outer") [.num 3]])

#guard match runResult fwdExplicitShadowing with | .ok (Result.atom 23) => true | _ => false

-- ── 5. Every input is selected by its binding name (PAR-07, decided 2026-12-16) ──
-- A formula's input is the binding its callee NAMES; the callee's pattern only says how the
-- argument is assembled. Until 2026-12-16 the C# front end also fed a callee whose whole list is
-- one group holding a lone collector from a caller whose whole written list is one top-level
-- collector, whatever the two names ("forwarding by shape"; ledger FD-F1 and FD-F2).
-- `forwardingSource` never had such an arm: it takes the callee's name and no pattern. The chains
-- below are the acceptance programs of the removal (AutomaticForwardingBindingTests § 6), and the
-- trees after them evaluate the decided elaboration beside the superseded one. (The derived
-- `forwarding-grouped-collector-*` cases of LanguageSpecCases.lean compare the real C# elaborations.)

-- FD-F1. `Get([*xs]) = xs.count` / `Use(*items) = [Get][0]`: `Use` (level 0) binds only `items`,
-- and its written list is closed.
#guard forwardingSource [fwdLevel ["items"] [], fwdLevel [] ["Get", "Use"], fwdPrelude] false "xs" == .unavailable
-- The same caller under the callee's name reads its own collector.
#guard forwardingSource [fwdLevel ["xs"] [], fwdLevel [] ["Get", "Use"], fwdPrelude] false "xs" == .ownParameter
-- FD-F2. `Outer(*xs) = { Use(*items) = [Get][0] ⏎ Use(3, 4) }`: `Outer`'s binding, one level out —
#guard forwardingSource [fwdLevel ["items"] [], fwdLevel ["xs"] ["Use"], fwdLevel [] ["Get", "Outer"], fwdPrelude] false "xs"
  == .capturedParameter 1
-- the NEAREST one (`Outer(*items) = { Mid(*xs) = { Use(*items) = … } }`), past an owner that binds another name,
#guard forwardingSource
    [fwdLevel ["items"] [], fwdLevel ["xs"] ["Use"], fwdLevel ["items"] ["Mid"], fwdLevel [] ["Get", "Outer"], fwdPrelude]
    false "xs" == .capturedParameter 1
-- and the body's own binding before any enclosing one.
#guard forwardingSource [fwdLevel ["xs"] [], fwdLevel ["xs"] ["Use"], fwdLevel [] ["Get", "Outer"], fwdPrelude] false "xs"
  == .ownParameter
-- A PROPERTY of the name is never a source: `F = { xs = [7, 8, 9] ⏎ Use(*items) = [Get][0] ⏎ Use(3, 4) }`.
#guard forwardingSource [fwdLevel ["items"] [], fwdLevel [] ["xs", "Use"], fwdLevel [] ["Get", "F"], fwdPrelude] false "xs"
  == .unavailable
-- A nearer property decides before a more distant parameter. (No written program has this chain:
-- the property and the enclosing parameter collide.)
#guard forwardingSource
    [fwdLevel ["items"] [], fwdLevel [] ["xs", "Use"], fwdLevel ["xs"] ["Mid"], fwdLevel [] ["Get", "Outer"], fwdPrelude]
    false "xs" == .unavailable
#guard !validOwnedDeclarations [fwdLevel [] ["xs", "Use"], fwdLevel ["xs"] ["Mid"], fwdLevel [] ["Get", "Outer"]]
-- An INFERRING body receives the input as a forwarded parameter, under any enclosing collector:
-- `Outer(*items) = { Use = [Get][0] ⏎ Use([3, 4, 5]) }`.
#guard forwardingSource [fwdLevel [] [], fwdLevel ["items"] ["Use"], fwdLevel [] ["Get", "Outer"], fwdPrelude] true "xs"
  == .forwardedParameter

/-- `Get([*xs]) = xs.count`, shared by the trees below. -/
private def byNameGet : Algorithm :=
  algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [.dotCall (.param "xs") "count" none]

/-- `Use(*items) = <row>`. -/
private def byNameUse (row : Expr) : Algorithm :=
  algWithParameters [{ name := "items", kind := .collecting }] [] [] [row]

/-- `[<callee>][0]`. -/
private def byNameFirst (callee : Expr) : Expr := .index (.listLiteral [callee]) [.num 0]

/-- `Get([<name>*])`: the list group rebuilt from a collecting binding, re-spread. -/
private def byNameSpreadCall (name : String) : Expr :=
  .call (.resolve "Get") [.listLiteral [.sequenceSpread (.param name)]]

/-- FD-F1: `Get([*xs]) = xs.count` / `Use(*items) = <row>` / `Use(3, 4)`. -/
def byNameClosed (row : Expr) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Get" byNameGet, privateProp "Use" (byNameUse row)]
    [.call (.resolve "Use") [.num 3, .num 4]])

-- Decided: the reference stays bare, and its zero-argument demand is `Get`'s arity error.
#guard match runResult (byNameClosed (byNameFirst (.resolve "Get"))) with
  | .error err => innermostIsArityMismatch 1 0 err | _ => false
-- Superseded: `Use`'s own `items` stood in for `xs` (2). It is also what the WRITTEN call
-- `Use(*items) = [Get([items*])][0]` means, then and now: the migration for a caller that meant it.
#guard match runResult (byNameClosed (byNameFirst (byNameSpreadCall "items"))) with
  | .ok (Result.atom 2) => true | _ => false

/-- FD-F2: `Get([*xs]) = xs.count` / `Outer(*xs) = { Use(*items) = <row> ⏎ Use(3, 4) }` /
    `Outer(1, 2, 3)`, with `Use` as the given declaration. -/
def byNameEnclosed (use : KatLang.PropDef) : Expr :=
  .algorithmExpr (alg [] []
    [privateProp "Get" byNameGet,
     privateProp "Outer" (algWithParameters [{ name := "xs", kind := .collecting }] [] [use] [.call (.resolve "Use") [.num 3, .num 4]])]
    [.call (.resolve "Outer") [.num 1, .num 2, .num 3]])

-- Decided: `Use` reads `Outer`'s collector, so it is local to `Outer`'s activation, and counts
-- `Outer`'s three items.
#guard match runResult (byNameEnclosed
    { privateLocalProp "Use" (.localCapturedAncestorParams ["xs"]) (byNameUse (byNameFirst (byNameSpreadCall "xs")))
      with requiredOwnerDepths := some [("xs", some 0)] }) with
  | .ok (Result.atom 3) => true | _ => false
-- Superseded: `Use` read its own two items by shape, beside the enclosing binding of the name.
#guard match runResult (byNameEnclosed (privateProp "Use" (byNameUse (byNameFirst (byNameSpreadCall "items"))))) with
  | .ok (Result.atom 2) => true | _ => false

/-- A FIXED source is one whole item of the rebuilt group: `Outer(xs) = { Use(*items) = [Get][0] ⏎
    Use(3, 4) }` / `Outer([1, 2, 3])` calls `Get([xs])`, a one-element list (1). -/
def byNameEnclosedFixed : Expr :=
  .algorithmExpr (alg [] []
    [privateProp "Get" byNameGet,
     privateProp "Outer" (alg ["xs"] []
       [{ privateLocalProp "Use" (.localCapturedAncestorParams ["xs"])
            (byNameUse (byNameFirst (.call (.resolve "Get") [.listLiteral [.param "xs"]])))
          with requiredOwnerDepths := some [("xs", some 0)] }]
       [.call (.resolve "Use") [.num 3, .num 4]])]
    [.call (.resolve "Outer") [.listLiteral [.num 1, .num 2, .num 3]]])

#guard match runResult byNameEnclosedFixed with | .ok (Result.atom 1) => true | _ => false

-- ── 3. The unified formula-lifting law (decided 2026-09-30) ─────────────────────
-- A resolved callable reference lifts when its occurrence is used as a VALUE, with its lifting
-- signature (`Algorithm.liftingSignature?`), whatever its category. These evaluate the elaborated
-- trees the C# front end now produces beside the ones it produced before (the derived
-- `formula-lifting-*` cases of LanguageSpecCases.lean compare the real C# elaborations).

private def uflA : Algorithm := alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]
private def uflId : Algorithm := alg ["v"] [] [] [.param "v"]

/-- `A = x + 1` / `Id(v) = v` / `F = Id(A + 0)`: the `+` demands `A`'s value, so the operand
    lifts although it sits in a user call's argument (`F(x) = Id(A(x) + 0)`, `F(3)` is 4). The
    former tree left it bare: `F` was a zero-parameter formula whose `A + 0` failed (ArityMismatch). -/
def uflNestedValue : Expr :=
  .algorithmExpr (algPrivate [] []
    [("A", uflA), ("Id", uflId),
     ("F", alg ["x"] [] [] [.call (.resolve "Id") [.binary .add (.call (.resolve "A") [.param "x"]) (.num 0)]])]
    [.call (.resolve "F") [.num 3]])

def uflNestedValueFormerly : Expr :=
  .algorithmExpr (algPrivate [] []
    [("A", uflA), ("Id", uflId), ("F", alg [] [] [] [.call (.resolve "Id") [.binary .add (.resolve "A") (.num 0)]])]
    [.resolve "F"])

#guard match runResult uflNestedValue with | .ok (Result.atom 4) => true | _ => false
#guard match runResult uflNestedValueFormerly with | .error err => innermostIsArityMismatch 1 0 err | _ => false

/-- `Twice(f) = f(f(1))` / `F = Twice(A)`: a user callable's whole argument stays neutral, so `A`
    is passed as a callable and `F` stays a zero-parameter formula (3). -/
def uflHigherOrder : Expr :=
  .algorithmExpr (algPrivate [] []
    [("A", uflA),
     ("Twice", alg ["f"] [] [] [.call (.param "f") [.call (.param "f") [.num 1]]]),
     ("F", alg [] [] [] [.call (.resolve "Twice") [.resolve "A"]])]
    [.resolve "F"])

#guard match runResult uflHigherOrder with | .ok (Result.atom 3) => true | _ => false

/-- `G(0) = 100` / `G(n) = n * 2` / `F = G + 1` lifts as `F(n) = G(n) + 1`: one whole-value slot,
    named by the general clause, passed whole — so every dispatch is the direct call's
    (`F(0)` is `G(0) + 1` = 101, `F(3)` is 7). -/
private def uflFamily : Algorithm :=
  Algorithm.elaborateClauseGroup
    [{ pattern := .litInt 0, body := alg [] [] [] [.num 100] },
     { pattern := .bind "n", body := alg [] [] [] [.binary .mul (.param "n") (.num 2)] }]

def uflFamilyLifted (argument : Int) : Expr :=
  .algorithmExpr (algPrivate [] []
    [("G", uflFamily), ("F", alg ["n"] [] [] [.binary .add (.call (.resolve "G") [.param "n"]) (.num 1)])]
    [.call (.resolve "F") [.num argument]])

def uflFamilyDirect (argument : Int) : Expr :=
  .algorithmExpr (algPrivate [] [] [("G", uflFamily)]
    [.binary .add (.call (.resolve "G") [.num argument]) (.num 1)])

#guard (Algorithm.liftingSignature? uflFamily).isSome
#guard match runResult (uflFamilyLifted 0), runResult (uflFamilyDirect 0) with
  | .ok (Result.atom 101), .ok (Result.atom 101) => true | _, _ => false
#guard match runResult (uflFamilyLifted 3), runResult (uflFamilyDirect 3) with
  | .ok (Result.atom 7), .ok (Result.atom 7) => true | _, _ => false

/-- `A = x / 0` / `F = if(false, A, 0)` lifts as `F(x) = if(false, A(x), 0)`: the signature covers
    the branch's dependency (laziness-blind, like a free name written there), while evaluation is
    unchanged — the unselected branch never runs (`F(3)` is 0, no division by zero). -/
def uflLazyBranch : Expr :=
  .algorithmExpr (algPrivate [] []
    [("A", alg ["x"] [] [] [.binary .div (.param "x") (.num 0)]),
     ("F", alg ["x"] [] [] [.call (.resolve "if") [.boolLiteral false, .call (.resolve "A") [.param "x"], .num 0]])]
    [.call (.resolve "F") [.num 3]])

#guard match runResult uflLazyBranch with | .ok (Result.atom 0) => true | _ => false

end KatLangTests
