import KatLangArityLaws.RuntimeAlias
import KatLangArityLaws.AlgorithmProjectionGuards

open KatLang KatLang.CallReferenceGuards KatLang.AlgorithmProjectionGuards

/-!
# META-S3-2 guards: runtime-target callable aliases on whole programs

Every guard runs a whole program through the authoritative `runResult`: the alias chase
(`resolveAliasChase`, `runtimeAliasStepWith`), the binding cell (`aliasBindingCell`), the VALUE chase and
the bare read (`resolveAliasValueTarget`, `aliasValue`), and since M4★ (ALIAS-UNIFY-1) the value view
(`valueViewCell?`) and the target publication origin (`aliasOriginBinding?`). They are executable
evidence for what `KatLangArityLaws/RuntimeAlias.lean` states over the total definitions. Heap observations follow `CallReferenceGuards` /
`AlgorithmProjectionGuards`: every execution of `Sq(x) = Id(x * x)` allocates ONE `x * x` cell, the
captured `5` is one cell, and every execution of `MkC(t) = Id(Capture(Coll(t)))` allocates ONE
`Capture(Coll(t))` cell, so those counts are execution counts.
-/

namespace KatLang.RuntimeAliasGuards

def alias (target : Expr) : Algorithm := .alias none [] [] target

/-- `Coll(*xs) = xs`, `MkC(t) = Id(Capture(Coll(t)))`, `UseA(f) = { A = f ⏎ A(9) }`,
    `G(o) = o + 100`, `Box10 = { G(x) = x * 10 }`, `UseB(b) = { A = b.G ⏎ A(3) }`,
    `LibK(*xs) = { public K = 99 ⏎ 0 }`, `K(v) = 7`, `Navigate(f) = f.K`,
    `UseN(f) = { A = f ⏎ Navigate(A) }`. -/
def extraRA : List (Ident × Algorithm) :=
  [("Coll", algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]),
   ("MkC", alg ["t"] [] [] [callN "Id" [callN "Capture" [callN "Coll" [.param "t"]]]]),
   ("UseA", algPrivate ["f"] [] [("A", alias (.param "f"))] [callN "A" [.num 9]]),
   ("G", alg ["o"] [] [] [add (.param "o") (.num 100)]),
   ("Box10", algPrivate [] [] [("G", alg ["x"] [] [] [mul (.param "x") (.num 10)])] []),
   -- `A` reads `b`, so it is local-only (EXPORTED-DETACHED: an exported alias's row is supplied detached).
   ("UseB", alg ["b"] []
      [privateLocalProp "A" (.localCapturedAncestorParams ["b"]) (alias (.dotCall (.param "b") "G" none))]
      [callN "A" [.num 3]]),
   ("LibK", algWithParameters [{ name := "xs", kind := .collecting }] []
      [publicProp "K" (alg [] [] [] [.num 99])] [.num 0]),
   ("K", alg ["v"] [] [] [.num 7]),
   ("Navigate", alg ["f"] [] [] [.dotCall (.param "f") "K" none]),
   ("UseN", algPrivate ["f"] [] [("A", alias (.param "f"))] [callN "Navigate" [.resolve "A"]])]

def runRA (decls : List (Ident × Algorithm)) (rows : List Expr) : EvalOutcome Result :=
  run (extraRA ++ decls) rows

def heapRA (decls : List (Ident × Algorithm)) (rows : List Expr) : Array NeedCell :=
  heap (extraRA ++ decls) rows

/-- `A = R.Algorithm` over `R = Capture(Sq(5))`, `B = A`. -/
def aliasR : List (Ident × Algorithm) := refR ++ [("A", alias (algorithm R)), ("B", alias (.resolve "A"))]

/-! ## D1 — a runtime alias calls the identity the run supplies -/

-- A parameter row: the supplied `Sq`.
#guard valueIs (runRA [] [callN "UseA" [.resolve "Sq"]]) (.atom 81)
-- An `.Algorithm` row and a chain link: fresh calls of the captured callee.
#guard valueIs (runRA aliasR [callN "A" [.num 9]]) (.atom 81)
#guard valueIs (runRA aliasR [callN "B" [.num 3]]) (.atom 9)
-- A parameter-rooted member path on a structural hit: the member `Box10` declares, never the lexical `G`.
#guard valueIs (runRA [] [callN "UseB" [.resolve "Box10"]]) (.atom 30)
-- Higher-order transport and callbacks.
#guard valueIs (runRA aliasR [callN "Ap" [.resolve "A", .num 7]]) (.atom 49)
#guard valueIs (runRA aliasR [.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [.resolve "A"])])
  (.listValue [.atom 1, .atom 4])

/-! ## D3 — a fresh call with exactly the written new supply -/

-- `A(8)` runs `Sq` once over the new `8`; the captured `5` is never supplied.
#guard cellsOf (heapRA aliasR [callN "A" [.num 8]]) xx == 1
#guard cellsOf (heapRA aliasR [callN "A" [.num 8]]) (.num 5) == 0

/-! ## Absence is the value view; failure is never absence -/

-- A parameter bound to a value supplies no identity: `A(9)` is the value view's own arity rejection.
#guard isArity (runRA [] [callN "UseA" [.num 5]]) 0 1
-- On a structural miss `b.G` is a computed value: the alias is its value view.
#guard isArity (runRA [] [callN "UseB" [.num 5]]) 0 1
-- A non-reference receiver is the projection's FAILURE, with its kind.
#guard isTypeMismatchAny (runRA [("R5", alg [] [] [] [.num 5]), ("A5", alias (algorithm (.resolve "R5")))]
  [callN "A5" [.num 9]])

/-! ## VALUE and CALLABLE share ONE binding cell, and so one receiver -/

def aliasMkC : List (Ident × Algorithm) := [("AC", alias (algorithm (callN "MkC" [.num 5]))), ("BC", alias (.resolve "AC"))]

def captureCell : Expr := callN "Capture" [callN "Coll" [.param "t"]]

-- Bare `AC` is the callee read as a value (`Coll` is `[]`), `AC(7, 8)` a fresh call; the receiver
-- `MkC(5)` runs ONCE for both channels, through ONE binding cell.
#guard valueIs (runRA aliasMkC [.listLiteral [.resolve "AC", callN "AC" [.num 7, .num 8]]])
  (.listValue [.listValue [], .listValue [.atom 7, .atom 8]])
#guard cellsOf (heapRA aliasMkC [.listLiteral [.resolve "AC", callN "AC" [.num 7, .num 8]]]) captureCell == 1
#guard cellsOf (heapRA aliasMkC [.listLiteral [.resolve "AC", callN "AC" [.num 7, .num 8]]])
  (algorithm (callN "MkC" [.num 5])) == 1
-- The other channel order, and a chain link's bare read through the same cell.
#guard cellsOf (heapRA aliasMkC [.listLiteral [callN "AC" [.num 7], .resolve "AC", .resolve "BC"]]) captureCell == 1

/-! ## Transport reads the target's members -/

#guard valueIs (runRA [] [callN "UseN" [.resolve "LibK"]]) (.atom 99)

/-! ## A runtime re-entry is a demand cycle, never a loop -/

#guard isCycle (runRA [("A", alias (algorithm R)), ("R", alg [] [] [] [callN "Capture" [callN "A" [.num 1]]])]
  [callN "A" [.num 2]])

/-! ## A shared declaration keeps its distinct declaring namespaces -/

def sharedRuntimeAlias : Algorithm :=
  .alias none [] [] (algorithm (.resolve "R")) (some (.shared 90001))

def runtimeAliasHolder (callee : Ident) : Algorithm := alg [] []
  [publicProp "R" (alg [] [] [] [callN "Capture" [callN callee [.num 5]]]),
   publicProp "A" sharedRuntimeAlias] []

-- The SAME alias declaration, wired under two unactivated scopes with different local R bindings:
-- the second call must resolve Inc, not reuse the first holder's Sq binding cell. C# host-DAG twin:
-- RuntimeCallableAliasMechanismTests.ASharedDeclaration_KeepsEachDeclaringNamespacesBindingCell.
#guard valueIs (runRA [("Box1", runtimeAliasHolder "Sq"), ("Box2", runtimeAliasHolder "Inc")]
  [.call (.dotCall (.resolve "Box1") "A" none) [.num 3],
   .call (.dotCall (.resolve "Box2") "A" none) [.num 3]])
  (.sequenceValue [.atom 9, .atom 4])

/-! ## L-RUN (M4★): a computed target is established ONCE (per its property-lifetime key); calls are fresh

`AT4 = Mk4(5).Algorithm` captures `Z4()` (a ZERO-parameter callee: since M4★ a callable target forwards
at every arity, so `AT4()` is a fresh `Z4()`, never D4's terminal property). Every execution of Mk4's
body allocates ONE `terminalCapture` cell, so its count is the number of receiver executions: the
binding cell (and with it the link's one receiver) is established once for the run whatever observes
it first — a call, a bare read, a chain link — and never again (formerly D4 re-evaluated the row for
every later terminal call). `AT4` is a root property, hence exported: ONE cell per run
(§ ALIAS-CELL-LIFETIME below). -/

def terminalCapture : Expr := callN "Capture" [callN "Z4" []]
def terminalDecls : List (Ident × Algorithm) :=
  [("Z4", alg [] [] [] [.num 42]),
   ("Mk4", alg ["t"] [] [] [callN "Id" [terminalCapture]]),
   ("AT4", alias (algorithm (callN "Mk4" [.num 5]))),
   ("BT4", alias (.resolve "AT4"))]

#guard valueIs (runRA terminalDecls [callN "AT4" []]) (.atom 42)
#guard cellsOf (heapRA terminalDecls [callN "AT4" []]) terminalCapture == 1
#guard cellsOf (heapRA terminalDecls [callN "AT4" [], callN "AT4" []]) terminalCapture == 1
#guard cellsOf (heapRA terminalDecls [.resolve "AT4", callN "AT4" []]) terminalCapture == 1
#guard cellsOf (heapRA terminalDecls [callN "AT4" [], .resolve "AT4"]) terminalCapture == 1
#guard cellsOf (heapRA terminalDecls [.resolve "AT4", .resolve "AT4"]) terminalCapture == 1
#guard cellsOf (heapRA terminalDecls
  [callN "BT4" [], .resolve "AT4", callN "BT4" [], .resolve "AT4", callN "AT4" []]) terminalCapture == 1
#guard valueIs (runRA terminalDecls [.listLiteral [callN "BT4" [], .resolve "AT4", callN "BT4" []]])
  (.listValue [.atom 42, .atom 42, .atom 42])
-- Arity rejects a structural miss without evaluating its fallback VALUE.
#guard isArity (runRA [] [callN "UseB" [.num 5]]) 0 1

/-! ## RF1 R2 (M4★): a braced carrier is its own namespace; references open their target -/

-- `B = { public K = 10 ⏎ A }` is a CARRIER (written braces): `open B` imports its own public K.
def namespaceOuter : Algorithm := algPrivate ["n"] []
  [("A", alias (.param "n")),
   ("B", .alias none [] [publicProp "K" (alg [] [] [] [.num 10])] (.resolve "A") none false),
   ("P", alg [] [.resolve "B"] [] [.resolve "K"])] [.resolve "P"]
#guard valueIs (run [("RFOuter", namespaceOuter)] [callN "RFOuter" [.num 1]]) (.atom 10)

-- B precedes A as in the forward-reference source control; only B's own public K is imported.
def namespaceForward : Algorithm := algPrivate ["n"] []
  [("B", .alias none [] [publicProp "K" (alg [] [] [] [.num 10])] (.resolve "A") none false),
   ("A", alias (.param "n")),
   ("P", alg [] [.resolve "B"] [] [.resolve "K"])] [.resolve "P"]
#guard valueIs (run [("RFOuter", namespaceForward)] [callN "RFOuter" [.num 1]]) (.atom 10)
-- Every alias that reaches the provider rule is its own namespace (carriers and runtime references);
-- a static reference is normalized to its target first (`openStructure`).
#guard !(alias (.resolve "Sq")).requiresArguments
-- So `open A` with `A = Sq` refuses Sq itself (a parameterized provider) once a name lookup
-- reaches the open...
#guard match run [("A", alias (.resolve "Sq")), ("P", alg [] [.resolve "A"] [] [.resolve "MissingOpened"])]
    [.resolve "P"] with
  | .error e => match innermost e with | .illegalInOpen _ => true | _ => false
  | _ => false
-- ...while `open A` with `A = LibQ` opens LibQ's own public members (OD-C).
#guard valueIs (run [("LibQ", alg [] [] [publicProp "KQ" (alg [] [] [] [.num 99])] []),
    ("A", alias (.resolve "LibQ")), ("P", alg [] [.resolve "A"] [] [.resolve "KQ"])] [.resolve "P"])
  (.atom 99)

def namespaceOpened : Algorithm := algPrivate ["n"] []
  [("A", alias (.param "n")),
   ("Lib", alg [] [] [publicProp "Ref" (alias (.resolve "A"))] []),
   ("B", .alias none [.resolve "Lib", .resolve "Lib"]
      [publicProp "K" (alg [] [] [] [.num 10])] (.resolve "Ref") none false),
   ("P", alg [] [.resolve "B"] [] [.resolve "K"])] [.resolve "P"]
#guard valueIs (run [("RFOuter", namespaceOpened)] [callN "RFOuter" [.num 1]]) (.atom 10)

-- A declared Algorithm member is a static alias, never the intrinsic runtime row.
#guard match run
  [("StaticBox", alg [] [] [publicProp "Algorithm" (alias (.resolve "Sq"))] []),
   ("StaticA", alias (.dotCall (.resolve "StaticBox") "Algorithm" none)),
   ("StaticP", alg [] [.resolve "StaticA"] [] [.resolve "MissingStaticMember"])] [.resolve "StaticP"] with
  | .error e => match innermost e with | .illegalInOpen _ => true | _ => false
  | _ => false

-- The ordinary output boundary retains visible empty values and nested sequences.
def terminalEmptyDecls : List (Ident × Algorithm) := terminalDecls.map fun (name, body) =>
  (name, if name == "Z4" then alg [] [] [] [.emptySequence] else body)
#guard valueIs (runRA terminalEmptyDecls [.listLiteral [callN "AT4" [], .resolve "AT4", callN "AT4" []]])
  (.listValue [.sequenceValue [], .sequenceValue [], .sequenceValue []])
#guard cellsOf (heapRA terminalEmptyDecls [callN "AT4" [], .resolve "AT4", callN "AT4" []]) terminalCapture == 1

/-! ## Structure first (M4★): a carrier's own member never resolves its forwarding target

`AT4 = { public K = 7 ⏎ Mk4(5).Algorithm }` is a CARRIER: `Nav4(AT4)` transports the carrier itself
(its STRUCTURE) and reads its own `K` WITHOUT establishing the binding cell — no receiver work at all;
the first observation that needs the target (a call or a bare read) establishes it once. -/
def terminalNavigationDecls : List (Ident × Algorithm) :=
  (terminalDecls.map fun (name, body) => (name,
    if name == "AT4" then
      match body with
      | .alias p op _ target id _ => .alias p op [publicProp "K" (alg [] [] [] [.num 7])] target id false
      | _ => body
    else body)) ++ [("Nav4", alg ["f"] [] [] [.dotCall (.param "f") "K" none])]
#guard valueIs (runRA terminalNavigationDecls [callN "Nav4" [.resolve "AT4"], callN "AT4" []])
  (.sequenceValue [.atom 7, .atom 42])
#guard cellsOf (heapRA terminalNavigationDecls [callN "Nav4" [.resolve "AT4"]]) terminalCapture == 0
#guard cellsOf (heapRA terminalNavigationDecls
  [callN "Nav4" [.resolve "AT4"], callN "Nav4" [.resolve "AT4"]]) terminalCapture == 0
#guard cellsOf (heapRA terminalNavigationDecls [callN "Nav4" [.resolve "AT4"], callN "AT4" []]) terminalCapture == 1
#guard cellsOf (heapRA terminalNavigationDecls [callN "Nav4" [.resolve "AT4"], .resolve "AT4"]) terminalCapture == 1
#guard cellsOf (heapRA terminalNavigationDecls
  [callN "Nav4" [.resolve "AT4"], callN "AT4" [], .resolve "AT4"]) terminalCapture == 1
#guard cellsOf (heapRA terminalNavigationDecls
  [callN "Nav4" [.resolve "AT4"], .resolve "AT4", callN "AT4" []]) terminalCapture == 1

/-! ## RF1 (M4★): a carrier's target is resolved at its DECLARING activation

`LocalUse(n) = { A = { R = KeepRef(n, Capture(Z4())) ⏎ R.Algorithm }; A(), A, A(), A }`. KeepRef's first
argument makes R local to n; each execution of R allocates exactly one terminalCapture cell. The carrier
A's forwarding target is established ONCE in A's declaring binding context (one LocalUse call): every
`A()` is a fresh `Z4()` and every bare `A` reads the same binding cell, so R executes ONCE. The ordinary
`+ 0` control is a property: each explicit `A()` enters A's body freshly (CACHE-OWNER-D1) and so reads
R in a fresh activation — TWICE. -/

def localR4 : Algorithm := alg [] [] [] [callN "KeepRef4" [.param "n", terminalCapture]]
def localCacheAlias4 : Algorithm := .alias none []
  [privateLocalProp "R4" (.localCapturedAncestorParams ["n"]) localR4] (algorithm (.resolve "R4")) none false
def localCacheControl4 : Algorithm := alg [] []
  [privateLocalProp "R4" (.localCapturedAncestorParams ["n"]) localR4]
  [add (algorithm (.resolve "R4")) (.num 0)]
def localCacheDecls4 (body : Algorithm) : List (Ident × Algorithm) :=
  [("Z4", alg [] [] [] [.num 42]),
   ("KeepRef4", alg ["unused", "reference"] [] [] [.param "reference"]),
   ("LocalUse4", alg ["n"] []
      [privateLocalProp "A4" (.localCapturedAncestorParams ["n"]) body]
      [callN "A4" [], .resolve "A4", callN "A4" [], .resolve "A4"])]
def localCacheExecutions4 (body : Algorithm) : Nat :=
  cellsOf (heapRA (localCacheDecls4 body) [callN "LocalUse4" [.num 5]]) terminalCapture
#guard localCacheExecutions4 localCacheControl4 == 2
#guard localCacheExecutions4 localCacheAlias4 == 1

/-! ## OD-E / R-6 (M4★): an alias owns no entry; an explicit call publishes under its TARGET

Inspect the cache after the invocation alone: a constant result without this state observation
would not distinguish publication from a later independent bare evaluation. -/

def publicationState4 (decls : List (Ident × Algorithm)) (rows : List Expr) : EvalOutcome Result × EvalState :=
  (runResultM (CallReferenceGuards.program (extraRA ++ decls) rows)).runState EvalState.empty

def entries4 (state : EvalState) (name : Ident) : List CountedResult :=
  (state.zeroArgPropertyCache.filter (fun entry => entry.fst.propertyName == name)).map (·.snd)

-- `AT4()` is the fresh `Z4()` whose origin is the captured callee `Z4` (R-6): Z4's empty entry is
-- established, the alias owns none.
#guard let (result, state) := publicationState4 terminalDecls [callN "AT4" []]
  valueIs result (.atom 42) && (entries4 state "AT4").isEmpty && entries4 state "Z4" == [(.atom 42, 1)]
    && state.activeZeroArgProperties.isEmpty
-- A chain link publishes under the same target.
#guard let (result, state) := publicationState4 terminalDecls [callN "BT4" []]
  valueIs result (.atom 42) && (entries4 state "BT4").isEmpty && (entries4 state "AT4").isEmpty
    && entries4 state "Z4" == [(.atom 42, 1)] && state.activeZeroArgProperties.isEmpty
#guard cellsOf (heapRA terminalDecls
  [callN "AT4" [], .resolve "AT4", callN "AT4" [], .resolve "AT4"]) terminalCapture == 1

-- Coll declares a collecting parameter and accepts zero supplied slots: the fresh `Coll()` through the
-- runtime alias AC publishes under Coll (its target), never under AC.
#guard let (result, state) := publicationState4 aliasMkC [callN "AC" []]
  valueIs result (.listValue []) && (entries4 state "AC").isEmpty
    && entries4 state "Coll" == [(.listValue [], 1)] && state.activeZeroArgProperties.isEmpty

/-! ## ALIAS-CELL-LIFETIME (November 2026): the binding cell has its PROPERTY's lifetime

Owner decision 2026-11-15 (adversarial audit of 2026-11-14, §1.7 and SPECS §9/§10): a runtime alias's
binding cell lives exactly as long as the zero-argument cache entry of the same row written as a
property would (`aliasBindingCellKey`). An alias whose own property is EXPORTED has ONE cell per
OWNING INVOCATION (the inner-property lifetime rule, November 2026: every actual call of its owner
has a fresh cell, and the reads from outside every call share the one run-scoped cell; from
2026-11-15 until that rule it had one cell per run);
a LOCAL-ONLY one has one cell per declaring binding context, which property-style reads inherit and
explicit calls replace; an INLINE CARRIER is no property, and the place it is written in decides
(§ INLINE CARRIERS below). The exposure is the front end's classification — an INPUT, written on each
`PropDef` here exactly as the encoder emits it. Formerly the key carried the declaring chain's
ACTIVATIONS, so a property-style read (which records an activation that only inherits the binding
context) established a second cell, and an unrelated local-only sibling — which decides whether a
parameterless owner records an activation at all — changed how explicit calls shared the cell. The
observations: the value, the number of recorded binding cells (`EvalState.aliasCells`), the `tick()`
count, and — for a computed receiver — the receiver's executions (`terminalCapture` cells). The same
programs run as encoder-derived differential cases (`runtime-alias-cell-*` in `LanguageSpecCases.lean`). -/

def tickCall : Expr := callN "tick" []

/-- A run's value, its number of recorded binding cells and its `tick()` count. -/
def lifetimeOf (decls : List (Ident × Algorithm)) (rows : List Expr) : Option (Result × Nat × Nat) :=
  let (result, state) := publicationState4 decls rows
  match result with
  | .ok value => some (value, state.aliasCells.length, state.tickCounter)
  | _ => none

/-- `B = { public A = b.GT ⏎ A + 0 }`: `A` reads the enclosing `b`, so `A` — and with it `B` — is
    LOCAL-ONLY. -/
def localB : Algorithm := alg [] []
  [publicLocalProp "A" (.localCapturedAncestorParams ["b"]) (alias (.dotCall (.param "b") "GT" none))]
  [add (.resolve "A") (.num 0)]

/-- `GT(x) = tick() + x * 0`, `FL(b) = { B = { public A = b.GT ⏎ A + 0 } ⏎ rows }`. -/
def localDecls (rows : List Expr) : List (Ident × Algorithm) :=
  [("GT", alg ["x"] [] [] [add tickCall (mul (.param "x") (.num 0))]),
   ("FL", alg ["b"] [] [privateLocalProp "B" (.localCapturedAncestorParams ["b"]) localB] rows)]

def readB : Expr := .resolve "B"
def memberA : Expr := .dotCall (.resolve "B") "A" none

-- spec1: `B.A, B` — the structural path and the property-style read of the owner are ONE declaring
-- context, hence one cell and one `tick()` (formerly `(1, 2)`: the read's own activation had its own cell).
#guard lifetimeOf (localDecls [memberA, readB]) [callN "FL" [.num 5]]
  == some (.sequenceValue [.atom 1, .atom 1], 1, 1)
-- The other order.
#guard lifetimeOf (localDecls [readB, memberA]) [callN "FL" [.num 5]]
  == some (.sequenceValue [.atom 1, .atom 1], 1, 1)
-- spec3: `B, B, B.A, B.A, B(), B.A` — reads share the declaring context's cell, the explicit `B()` binds
-- a fresh context and gets a fresh cell, and the later `B.A` reads the declaring one again
-- (formerly `(1, 1, 2, 2, 3, 2)`).
#guard lifetimeOf (localDecls [readB, readB, memberA, memberA, callN "B" [], memberA]) [callN "FL" [.num 5]]
  == some (.sequenceValue [.atom 1, .atom 1, .atom 1, .atom 1, .atom 2, .atom 1], 2, 2)
-- A LOCAL-ONLY alias stays one cell per explicit call (CACHE-OWNER-D1), and per call of `FL`.
#guard lifetimeOf (localDecls [callN "B" [], callN "B" []]) [callN "FL" [.num 5]]
  == some (.sequenceValue [.atom 1, .atom 2], 2, 2)
#guard lifetimeOf (localDecls [memberA, readB]) [callN "FL" [.num 5], callN "FL" [.num 7]]
  == some (.sequenceValue [.sequenceValue [.atom 1, .atom 1], .sequenceValue [.atom 2, .atom 2]], 2, 2)

/-- `A = Mk4(5).Algorithm`: the row reads no enclosing input, so `A` is EXPORTED. Every execution of
    the receiver `Mk4(5)` allocates one `terminalCapture` cell. -/
def exportedLink : Algorithm := alias (algorithm (callN "Mk4" [.num 5]))

/-- `OuterE(k) = { A = Mk4(5).Algorithm ⏎ A() }` (e4), `OuterP(k) = { public A = Mk4(5).Algorithm ⏎ A() }`
    (esc), `FE2(k) = { Outer = { A = Mk4(5).Algorithm ⏎ A() } ⏎ Outer(), Outer() }` (e2), `FE3`, which is
    `FE2` with the unused local-only sibling `U = k + 0` as `Outer`'s first declaration (e3), and `FE9`,
    which is `FE2` with the two explicit calls replaced by two READS of `Outer` (e9). -/
def exportedDecls : List (Ident × Algorithm) :=
  [("Z4", alg [] [] [] [.num 42]),
   ("Mk4", alg ["t"] [] [] [callN "Id" [terminalCapture]]),
   ("OuterE", algPrivate ["k"] [] [("A", exportedLink)] [callN "A" []]),
   ("OuterP", alg ["k"] [] [publicProp "A" exportedLink] [callN "A" []]),
   ("FE2", alg ["k"] []
      [privateProp "Outer" (algPrivate [] [] [("A", exportedLink)] [callN "A" []])]
      [callN "Outer" [], callN "Outer" []]),
   ("FE3", alg ["k"] []
      [privateProp "Outer" (alg [] []
        [privateLocalProp "U" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [add (.param "k") (.num 0)]),
         privateProp "A" exportedLink]
        [callN "A" []])]
      [callN "Outer" [], callN "Outer" []]),
   ("FE9", alg ["k"] []
      [privateProp "Outer" (algPrivate [] [] [("A", exportedLink)] [callN "A" []])]
      [.resolve "Outer", .resolve "Outer"])]

/-- The value, the receiver executions and the recorded binding cells of an exported-alias program. -/
def exportedObservation (rows : List Expr) : Option (Result × Nat × Nat) :=
  match lifetimeOf exportedDecls rows with
  | some (value, cells, _) => some (value, cellsOf (heapRA exportedDecls rows) terminalCapture, cells)
  | none => none

def twice42 : Result := .sequenceValue [.atom 42, .atom 42]

-- e4: two explicit calls of the owner have two cells and run the receiver twice — every actual call has
-- fresh bindings (under the run-wide exported cell of 2026-11-15 they shared ONE: `(twice42, 1, 1)`).
#guard exportedObservation [callN "OuterE" [.num 0], callN "OuterE" [.num 0]] == some (twice42, 2, 2)
-- esc: a call of the owner, then the member read from OUTSIDE the owner — the call's cell and the
-- separate run-scoped outside cell, in either order.
#guard exportedObservation [callN "OuterP" [.num 0], .call (.dotCall (.resolve "OuterP") "A" none) []]
  == some (twice42, 2, 2)
#guard exportedObservation [.call (.dotCall (.resolve "OuterP") "A" none) [], callN "OuterP" [.num 0]]
  == some (twice42, 2, 2)
-- Two reads from outside share the ONE run-scoped cell, and a later call of the owner adds its own.
#guard exportedObservation [.call (.dotCall (.resolve "OuterP") "A" none) [], .call (.dotCall (.resolve "OuterP") "A" none) []]
  == some (twice42, 1, 1)
#guard exportedObservation [.call (.dotCall (.resolve "OuterP") "A" none) [], callN "OuterP" [.num 0],
    .call (.dotCall (.resolve "OuterP") "A" none) []]
  == some (.sequenceValue [.atom 42, .atom 42, .atom 42], 2, 2)
-- e2 and e3: each explicit call of `Outer` has its own cell; the unused local-only sibling `U` changes
-- nothing of the alias (before ALIAS-CELL-LIFETIME e3 had two cells where e2 had one).
#guard exportedObservation [callN "FE2" [.num 0]] == some (twice42, 2, 2)
#guard exportedObservation [callN "FE3" [.num 0]] == some (twice42, 2, 2)
#guard exportedObservation [callN "FE3" [.num 0], callN "FE2" [.num 1], callN "FE3" [.num 2]]
  == some (.sequenceValue [twice42, twice42, twice42], 6, 6)
-- e9: two READS of `Outer` inside one call of its owner are one evaluation and one cell; a second call
-- of the owner has its own.
#guard exportedObservation [callN "FE9" [.num 0]] == some (twice42, 1, 1)
#guard exportedObservation [callN "FE9" [.num 0], callN "FE9" [.num 1]]
  == some (.sequenceValue [twice42, twice42], 2, 2)

-- THE KEY ITSELF: an exported alias's key ignores the access context and reads its declaring chain only
-- for the OWNING INVOCATION — the binding context of the nearest level an actual call entered, nothing
-- where there is none; a local-only one reads the declaring chain's owner context, and without an
-- activated level the access context (the property cache's own fallback).
def keyedProp (exposure : PropExposure) : PropDef :=
  privateLocalProp "A" exposure ((alias (algorithm R)).withDeclarationId (some (.shared 7)))
def keyedLevel (exposure : PropExposure) (activation : Option Nat) : ScopeCtx :=
  .mk none ["p"] [] [keyedProp exposure] [] [] activation none
def keyedAlias (exposure : PropExposure) (activation : Option Nat) : Algorithm :=
  ((alias (algorithm R)).withDeclarationId (some (.shared 7))).withParent (some (keyedLevel exposure activation))
def twoContexts : EvalState :=
  { lexicalActivations := #[{ values := [], bindingContext := 10 }, { values := [], bindingContext := 20 },
      { values := [], bindingContext := 10 }] }
def accessCtx (context : Nat) : EvalCtx := { callStack := [], bindingContext := context }

#guard aliasCellIsExported (keyedAlias .exported none) twoContexts
#guard !aliasCellIsExported (keyedAlias (.localCapturedAncestorParams ["p"]) none) twoContexts
#guard aliasBindingCellKey (keyedAlias .exported (some 0)) (accessCtx 1) twoContexts
  == aliasBindingCellKey (keyedAlias .exported (some 1)) (accessCtx 2) EvalState.empty
#guard aliasBindingCellKey (keyedAlias .exported none) (accessCtx 1) twoContexts
  == aliasBindingCellKey (keyedAlias .exported (some 1)) (accessCtx 2) twoContexts
-- The two guards above are over levels that READS activated (`ownsInvocation = false`, the default): a
-- read gives the alias no lifetime of its own, so those keys are the run-scoped one. A level an ACTUAL
-- CALL entered owns the alias's cell: two calls have two keys, the access context takes no part, a
-- read-activated level over no call is still run-scoped, and a call's key is never the run-scoped one.
def twoCalls : EvalState :=
  { lexicalActivations := #[{ values := [], bindingContext := 10, ownsInvocation := true },
      { values := [], bindingContext := 20, ownsInvocation := true },
      { values := [], bindingContext := 10 }] }
#guard aliasBindingCellKey (keyedAlias .exported (some 0)) (accessCtx 1) twoCalls
  != aliasBindingCellKey (keyedAlias .exported (some 1)) (accessCtx 1) twoCalls
#guard aliasBindingCellKey (keyedAlias .exported (some 0)) (accessCtx 1) twoCalls
  == aliasBindingCellKey (keyedAlias .exported (some 0)) (accessCtx 2) twoCalls
#guard aliasBindingCellKey (keyedAlias .exported (some 2)) (accessCtx 1) twoCalls
  == aliasBindingCellKey (keyedAlias .exported none) (accessCtx 2) EvalState.empty
#guard aliasBindingCellKey (keyedAlias .exported (some 0)) (accessCtx 1) twoCalls
  != aliasBindingCellKey (keyedAlias .exported none) (accessCtx 1) twoCalls
-- Local-only: two activations with ONE binding context (a call and a read of it) share the key; another
-- binding context does not; the activation-qualified chase key still separates all three.
#guard aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 0)) (accessCtx 1) twoContexts
  == aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 2)) (accessCtx 2) twoContexts
#guard aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 0)) (accessCtx 1) twoContexts
  != aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 1)) (accessCtx 1) twoContexts
#guard aliasChaseKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 0))
  != aliasChaseKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 2))
-- Local-only on an unactivated chain: the access context decides.
#guard aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) none) (accessCtx 1) twoContexts
  == aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) none) (accessCtx 1) EvalState.empty
#guard aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) none) (accessCtx 1) twoContexts
  != aliasBindingCellKey (keyedAlias (.localCapturedAncestorParams ["p"]) none) (accessCtx 2) twoContexts

-- A shared property list under two distinct declaring OWNERS is two bindings, as in the property
-- cache. Erasing the owner's declaration would merge these exported cells (C# shared-DAG regression).
def keyedOwner (declaration : Nat) : ScopeCtx :=
  .mk none ["p"] [] [keyedProp .exported] [] [] none (some (.shared declaration))

#guard aliasBindingCellKey ((keyedAlias .exported none).withParent (some (keyedOwner 20))) (accessCtx 1) twoContexts
  != aliasBindingCellKey ((keyedAlias .exported none).withParent (some (keyedOwner 21))) (accessCtx 1) twoContexts

/-! ## INLINE CARRIERS (owner decision 2026-12-17): the place decides the cell's lifetime

A forwarding carrier written inline is no property of its declaring scope, so it has no exposure. Where no
actual call owns the place it is written in, the run owns its cell, and every use of that written
occurrence shares it, whichever reader comes first. Where an actual call owns the place, the cell is that
call's. Before the decision an unowned carrier's cell was keyed by the READER's binding context, so each
context ran the computed receiver again: the first five programs below ran it twice. -/

def inlineCarrier (activation : Option Nat) : Algorithm :=
  .alias (some (keyedLevel .exported activation)) [] [] (algorithm R) (some (.shared 8)) false
def hostReference (activation : Option Nat) : Algorithm :=
  .alias (some (keyedLevel .exported activation)) [] [] (algorithm R) (some (.shared 9)) true
def moduleRootAlias : Algorithm :=
  .alias (some preludeAlg.asScopeCtx) [] [] (algorithm R) (some (.module 8)) false

-- THE KEY. No level activated, or a level a read activated: the run owns the cell, and the key is one
-- for every access context and state. A level an actual call entered: the call owns it.
#guard aliasCellIsExported (inlineCarrier none) twoCalls && aliasCellIsExported (inlineCarrier (some 2)) twoCalls
#guard !aliasCellIsExported (inlineCarrier (some 0)) twoCalls
#guard aliasBindingCellKey (inlineCarrier none) (accessCtx 1) twoCalls
  == aliasBindingCellKey (inlineCarrier none) (accessCtx 2) EvalState.empty
#guard aliasBindingCellKey (inlineCarrier (some 2)) (accessCtx 1) twoCalls
  == aliasBindingCellKey (inlineCarrier none) (accessCtx 2) twoCalls
#guard aliasBindingCellKey (inlineCarrier (some 0)) (accessCtx 1) twoCalls
  == aliasBindingCellKey (inlineCarrier (some 0)) (accessCtx 2) twoCalls
#guard aliasBindingCellKey (inlineCarrier (some 0)) (accessCtx 1) twoCalls
  != aliasBindingCellKey (inlineCarrier (some 1)) (accessCtx 1) twoCalls
#guard aliasBindingCellKey (inlineCarrier (some 0)) (accessCtx 1) twoCalls
  != aliasBindingCellKey (inlineCarrier none) (accessCtx 1) twoCalls
-- A transparent reference has the declaring context even without a call. A read activation
-- supplies it and an unactivated chain uses the reader's.
#guard !aliasCellIsExported (hostReference none) twoCalls
#guard aliasBindingCellKey (hostReference none) (accessCtx 1) twoCalls
  != aliasBindingCellKey (hostReference none) (accessCtx 2) twoCalls
#guard aliasCellBindingContext (hostReference (some 2)) (accessCtx 1) twoContexts == some 10
#guard aliasBindingCellKey (hostReference (some 0)) (accessCtx 1) twoCalls
  == aliasBindingCellKey (hostReference (some 0)) (accessCtx 2) twoCalls
#guard aliasBindingCellKey (hostReference (some 0)) (accessCtx 1) twoCalls
  != aliasBindingCellKey (hostReference (some 1)) (accessCtx 1) twoCalls
-- At the prelude the module declaration determines the key across reader contexts and states.
-- CoreTests/ModuleUnits.lean exercises the corresponding whole programs.
#guard aliasCellIsExported moduleRootAlias twoCalls
#guard aliasBindingCellKey moduleRootAlias (accessCtx 1) twoCalls
  == aliasBindingCellKey moduleRootAlias (accessCtx 2) EvalState.empty
#guard aliasBindingCellKey moduleRootAlias (accessCtx 1) twoCalls
  != aliasBindingCellKey (moduleRootAlias.withDeclarationId (some (.module 9))) (accessCtx 1) twoCalls
-- A module mark alone cannot turn a host's transparent reference into a carrier.
#guard !aliasCellIsExported ((hostReference none).withDeclarationId (some (.module 8))) twoCalls

/-- `{ props ⏎ Mk4(n).Algorithm }` written inline, as one declaration. -/
def inlineLink (declaration : Nat) (n : Expr) (props : List PropDef := []) : Expr :=
  .algorithmExpr (.alias none [] props (algorithm (callN "Mk4" [n])) (some (.shared declaration)) false)

/-- `CallRead(f) = f(), f`, `ReadCall(f) = f, f()`, `Call4(g) = g()`, `Two(f) = f(), Call4(f)`,
    `Use4 = CallRead({ Mk4(5).Algorithm })` and `UseK4(k) = CallRead({ Mk4(k).Algorithm })`. -/
def inlineDecls : List (Ident × Algorithm) :=
  [("Z4", alg [] [] [] [.num 42]),
   ("Mk4", alg ["t"] [] [] [callN "Id" [terminalCapture]]),
   ("CallRead", alg ["f"] [] [] [.call (.param "f") [], .param "f"]),
   ("ReadCall", alg ["f"] [] [] [.param "f", .call (.param "f") []]),
   ("Call4", alg ["g"] [] [] [.call (.param "g") []]),
   ("Two", alg ["f"] [] [] [.call (.param "f") [], callN "Call4" [.param "f"]]),
   ("Use4", alg [] [] [] [callN "CallRead" [inlineLink 811 (.num 5)]]),
   ("UseK4", alg ["k"] [] [] [callN "CallRead" [inlineLink 812 (.param "k")]])]

/-- The value, the receiver executions and the recorded binding cells of an inline-carrier program. -/
def inlineObservation (rows : List Expr) : Option (Result × Nat × Nat) :=
  match lifetimeOf inlineDecls rows with
  | some (value, cells, _) => some (value, cellsOf (heapRA inlineDecls rows) terminalCapture, cells)
  | none => none

-- WHOLE PROGRAMS. No call owns the place: one receiver and one cell for the written occurrence, through a
-- call and a value read in either order, through two contexts, from a property's row and beside a helper.
#guard inlineObservation [callN "CallRead" [inlineLink 801 (.num 5)]] == some (twice42, 1, 1)
#guard inlineObservation [callN "ReadCall" [inlineLink 801 (.num 5)]] == some (twice42, 1, 1)
#guard inlineObservation [callN "Two" [inlineLink 801 (.num 5)]] == some (twice42, 1, 1)
#guard inlineObservation [.resolve "Use4"] == some (twice42, 1, 1)
#guard inlineObservation [callN "CallRead" [inlineLink 801 (.num 5) [privateProp "Helper" (alg [] [] [] [.num 0])]]]
  == some (twice42, 1, 1)
-- Each written occurrence has its own cell.
#guard inlineObservation [callN "CallRead" [inlineLink 801 (.num 5)], callN "CallRead" [inlineLink 802 (.num 5)]]
  == some (.sequenceValue [twice42, twice42], 2, 2)
-- An actual call owns the place: one cell per owning call, as before the decision.
#guard inlineObservation [callN "UseK4" [.num 5]] == some (twice42, 1, 1)
#guard inlineObservation [callN "Use4" []] == some (twice42, 1, 1)
#guard inlineObservation [callN "UseK4" [.num 5], callN "UseK4" [.num 5]]
  == some (.sequenceValue [twice42, twice42], 2, 2)

/-! ## Supplied transparent references (FWD-04, PROP-06, Option C, 2026-12-18) -/

def receiverTest : Expr := .comparison tickCall [{ op := .gt, operand := .num 0 }]
def hostCapture : PropDef := privateProp "C" (algWithParameters [{ name := "c", kind := .metaRef }] [] []
  [callN "if" [receiverTest, .param "c", .num 0]])
def hostArgument (reference : Bool) : Expr :=
  .algorithmExpr (.alias none [] [] (algorithm (callN "C" [callN "T" []])) none reference)

/-- T = tick(), C(meta c) = if(tick() > 0, c, 0), B(f) = f(), f (or the reverse).
    The host's transparent argument and the braced control differ only in alias kind. -/
def hostObservation (reference : Bool) (rows : List Expr) (forwarded : Bool := false) :
    Option (Result × Nat × Nat) :=
  let relay := if forwarded then [privateProp "Relay" (alg ["g"] [] [] [callN "B" [.param "g"]])] else []
  let e := alg [] [] ([privateProp "T" (alg [] [] [] [tickCall]), hostCapture,
    privateProp "B" (alg ["f"] [] [] rows)] ++ relay)
    [callN (if forwarded then "Relay" else "B") [hostArgument reference]]
  match (runResultM (.algorithmExpr e)).runState {} with
  | (.ok value, state) => do
      -- One test of C's condition, one link to the captured T and one publication, even
      -- with no subsequent read. The final explicit call must leave that entry intact.
      let [(key, cell)] := state.aliasCells | none
      guard (key.carrier == !reference && cellsOf state.needs receiverTest == 1)
      let callee := NeedPlan.originCalleeIn state.needs cell
      let some (.expression (.resolve "T") _ _) := (state.needs[callee]?).map NeedCell.suspension | none
      guard (entries4 state "T" == [(.atom 2, 1)] && state.zeroArgPropertyCache.length == 1 &&
        state.activeZeroArgProperties.isEmpty)
      some (value, state.aliasCells.length, state.tickCounter)
  | _ => none

def hostOrder (reference callFirst : Bool) : Option (Result × Nat × Nat) :=
  let invoke := Expr.call (.param "f") []
  hostObservation reference (if callFirst then [invoke, .param "f"] else [.param "f", invoke])

#guard hostOrder true true == some (.sequenceValue [.atom 2, .atom 2], 1, 2)
#guard hostOrder true false == some (.sequenceValue [.atom 2, .atom 3], 1, 3)
#guard hostOrder false true == some (.sequenceValue [.atom 2, .atom 2], 1, 2)
#guard hostOrder false false == some (.sequenceValue [.atom 2, .atom 3], 1, 3)

#guard [true, false].all fun reference =>
  let invoke := Expr.call (.param "f") []
  hostObservation reference [invoke] true == some (.atom 2, 1, 2) &&
  hostObservation reference [invoke, .param "f", invoke, .param "f"] true ==
    some (.sequenceValue [.atom 2, .atom 2, .atom 3, .atom 2], 1, 3) &&
  hostObservation reference [.param "f", invoke, .param "f"] true ==
    some (.sequenceValue [.atom 2, .atom 3, .atom 2], 1, 3)

-- One written argument in two calls of Owner. Each T closes over its own n. The relay
-- and the two uses in B keep the same target, even with a shadowing T in B.
def owningCalls (reference : Bool) : Bool :=
  let owner := alg ["n"] []
    [privateLocalProp "T" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [add (.param "n") tickCall])]
    [callN "Relay" [hostArgument reference]]
  let e := alg [] [] [hostCapture, privateProp "Owner" owner,
    privateProp "Relay" (alg ["g"] [] [] [callN "B" [.param "g"]]),
    privateProp "B" (algPrivate ["f"] [] [("T", alg [] [] [] [.num 99])] [.call (.param "f") [], .param "f"])]
    [callN "Owner" [.num 10], callN "Owner" [.num 20]]
  let (result, state) := (runResultM (.algorithmExpr e)).runState {}
  valueIs result (.sequenceValue [.sequenceValue [.atom 12, .atom 12], .sequenceValue [.atom 24, .atom 24]]) &&
    state.tickCounter == 4 && cellsOf state.needs receiverTest == 2 && state.aliasCells.length == 2 &&
    (entries4 state "T").length == 2

#guard owningCalls true && owningCalls false

-- The reference projects T's member. The carrier keeps its own namespace, so Tag is
-- the lexical extension. Neither lookup gives the subsequent call a new receiver.
def hostMember (reference : Bool) : Bool :=
  let e := alg [] [] [hostCapture, privateProp "T" (alg [] [] [publicProp "Tag" (alg [] [] [] [.num 9])] [tickCall]),
    privateProp "Tag" (alg ["o"] [] [] [.num 99]),
    privateProp "B" (alg ["f"] [] [] [.dotCall (.param "f") "Tag" none, .call (.param "f") [], .param "f"])]
    [callN "B" [hostArgument reference]]
  let (result, state) := (runResultM (.algorithmExpr e)).runState {}
  valueIs result (.sequenceValue [.atom (if reference then 9 else 99), .atom 2, .atom 2]) &&
    state.tickCounter == 2 && cellsOf state.needs receiverTest == 1 && state.aliasCells.length == 1

#guard hostMember true && hostMember false

/-- A missing member on the collector is the value-only extension G(o) = tick().
    Invoke the same host declaration directly twice. Passing a value-only transparent reference
    through a parameter would drop callability. The single tick belongs to the original cell. -/
def viewOrder (reference callFirst invoked : Bool) : Option (Result × Nat × Nat) :=
  let arg := Expr.algorithmExpr (.alias none [] [] (.dotCall (.param "xs") "GV" none) (some (.shared 819)) reference)
  let rows := if callFirst then [Expr.call arg [], arg, .call arg []] else [arg, .call arg [], .call arg []]
  lifetimeOf [("GV", alg ["o"] [] [] [tickCall]),
    ("CV", algWithParameters [{ name := "xs", kind := .collecting }] [] [] rows)]
    [if invoked then callN "CV" [] else .resolve "CV"]

#guard [true, false].all fun reference => [true, false].all fun first => [true, false].all fun invoked =>
  viewOrder reference first invoked == some (.sequenceValue [.atom 1, .atom 1, .atom 1], 1, 1)

-- A value-only reference has no callable when passed, even after its VALUE was read.
def passedValueOnly (readFirst : Bool) : Bool :=
  let arg := Expr.algorithmExpr (.alias none [] [] (.dotCall (.param "xs") "GV" none) none true)
  let rows := (if readFirst then [Expr.param "f"] else []) ++ [.call (.param "f") []]
  let (outcome, state) := publicationState4 [("GV", alg ["o"] [] [] [tickCall]), ("B", alg ["f"] [] [] rows),
    ("CV", algWithParameters [{ name := "xs", kind := .collecting }] [] [] [callN "B" [arg]])] [callN "CV" []]
  isNotAnAlgorithm outcome "param(f)" && state.tickCounter == (if readFirst then 1 else 0) &&
    state.aliasCells.length == 1

#guard passedValueOnly false && passedValueOnly true

-- The program stops on its first error. Resume both channels at the retained cell.
def retainedFailure (outcome : EvalOutcome Result) (state : EvalState) : Bool :=
  match state.aliasCells with
  | [(_, cell)] =>
      let (projection, afterProjection) := (projectNeedCallable cell).runState state
      let (value, afterRead) := (demandNeedRecursive cell).runState afterProjection
      match projection, value with
      | .error p, .error v =>
          isDivByZero outcome && isDivByZero (.error p) && isDivByZero (.error v) &&
            state.tickCounter == 1 && afterRead.tickCounter == 1 && afterRead.aliasCells.length == 1
      | _, _ => false
  | _ => false

def badReceiver : Algorithm := alg ["n"] [] [] [callN "if" [receiverTest,
  .binary .div (.num 1) (.num 0), .param "n"]]

def failingOrder (reference callFirst : Bool) : Bool :=
  let rows : List Expr := if callFirst then [.call (.param "f") [], .param "f"] else [.param "f", .call (.param "f") []]
  let receiver := callN "Bad" [.num 1]
  let (outcome, state) := publicationState4 [("Bad", badReceiver), ("Check", alg ["f"] [] [] rows)]
    [callN "Check" [.algorithmExpr (.alias none [] [] (algorithm receiver) none reference)]]
  retainedFailure outcome state

#guard [true, false].all fun reference => [true, false].all (failingOrder reference)

-- A second reader of the loaded root finds the failed cell even in another binding context.
def failedModuleRoot (invoke : Bool) : Bool :=
  let row := algorithm (callN "Bad" [.num 1])
  let root := Algorithm.alias none [] [privateProp "Bad" badReceiver] row (some (.module 7)) false
  let e := alg [] [] [privateProp "M" root] [if invoke then callN "M" [] else .resolve "M"]
  let (outcome, state) := (runResultM (.algorithmExpr e)).runState {}
  let wired := root.withParent (some preludeAlg.asScopeCtx)
  let (found, after) := (aliasBindingCell wired row (accessCtx state.nextBindingContext)).runState state
  match found, state.aliasCells with
  | .ok cell, [(_, first)] => cell == first && retainedFailure outcome after
  | _, _ => false

#guard failedModuleRoot true && failedModuleRoot false

/-! ## Call-owned carriers (FWD-04, Option B, 2026-12-18)

`LanguageSpecCases` checks the eight source programs independently. Here inspect the cells, the
published Helper entries and the tick counter too. The caller of Take binds k to 99 there, while
the Helper in the argument still reads the k of Use. -/

namespace CallOwned

def invokeF : Expr := .call (.param "f") []
def helper : Expr := .dotCall (.param "f") "Helper" none
def use (k : Int) : Expr := callN "Use" [.num k]

def observe (named : Bool) (body rows : List Expr) (fail : Bool := false) : EvalOutcome Result × EvalState :=
  let localK := PropExposure.localCapturedAncestorParams ["k"]
  let member := publicLocalProp "Helper" localK (alg [] [] [] [add (.param "k") tickCall])
  let carrier := Algorithm.alias none [] [member] (algorithm (callN "Mk" [.resolve "Helper"])) none false
  let both := privateLocalProp "Both" localK (alg ["f"] [] [] body)
  let props := if named then [privateLocalProp "B" localK carrier, both] else [both]
  let arg := if named then Expr.resolve "B" else .algorithmExpr carrier
  let receiver := callN "if" [.comparison (.param "n") [{ op := .gt, operand := .num 0 }],
    if fail then .binary .div (.num 1) (.num 0) else callN "Capture" [callN "Only" [.param "n"]], .num 0]
  let e := alg [] [] [
    privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]),
    privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [mul tickCall (.num 100)]),
    privateProp "Mk" (alg ["n"] [] [] [receiver]),
    privateProp "Take" (alg ["g", "k"] [] [] [.call (.param "g") [], .call (.param "g") [], .param "k"]),
    privateProp "Use" (alg ["k"] [] props [callN "Both" [arg]])] rows
  (runResultM (.algorithmExpr e)).runState {}

def check (named : Bool) (body rows : List Expr) (expected : Result) (ticks cells entries : Nat) : Bool :=
  let (outcome, state) := observe named body rows
  valueIs outcome expected && state.tickCounter == ticks && state.aliasCells.length == cells &&
    (entries4 state "Helper").length == entries && (entries4 state "B").isEmpty

-- Each order uses just one Helper and one cell. The explicit target remains fresh.
#guard [true, false].all fun named => [Expr.param "f", invokeF].all fun read =>
  check named [read, helper] [use 5] (.sequenceValue [.atom 200, .atom 6]) 2 1 1 &&
  check named [helper, read] [use 5] (.sequenceValue [.atom 6, .atom 200]) 2 1 1
#guard [true, false].all fun named =>
  check named [callN "Take" [.param "f", .num 99], helper] [use 5, use 5]
    (.sequenceValue [.sequenceValue [.sequenceValue [.atom 200, .atom 300, .atom 99], .atom 6],
                     .sequenceValue [.sequenceValue [.atom 500, .atom 600, .atom 99], .atom 9]]) 6 2 2
-- The outer call reads its own member again after the recursive invocation returns.
#guard [true, false].all fun named =>
  let recur := callN "if" [.comparison (.param "k") [{ op := .gt, operand := .num 1 }],
    callN "Use" [.binary .sub (.param "k") (.num 1)], .num 0]
  check named [invokeF, recur, helper] [use 2]
    (.sequenceValue [.atom 200, .sequenceValue [.atom 400, .atom 0, .atom 4], .atom 3]) 4 2 2
-- Neither ignoring the argument nor reading just its structure needs a receiver.
#guard [true, false].all fun named =>
  check named [.num 7] [use 5] (.atom 7) 0 0 0 && check named [helper] [use 5] (.atom 6) 1 0 1
#guard [true, false].all fun named => [Expr.param "f", invokeF].all fun read =>
  let (outcome, state) := observe named [read] [use 5] true
  retainedFailure outcome state && (entries4 state "Helper").length == 1

end CallOwned

/-! ## Carriers under a collecting-only owner (FWD-04, Option A, 2026-12-19)

The read of Coll binds xs without owning an invocation. Check the exposure judgment on
the elaborated shapes, then observe the result, effects, cells and member publications.
The named cell is local to Coll's binding. The inline cell outside calls is run-scoped. -/

namespace CollectingOwner

def h : Expr := .dotCall (.param "f") "H" none
def coll : Expr := .resolve "Coll"
def pair (n m : Int) : Result := .sequenceValue [.atom n, .atom m]

def worksheet (named : Bool) (body rows : List Expr) (receiver := "Choose") (outer := false) : Expr :=
  let captures := PropExposure.localCapturedAncestorParams ["xs"]
  let member := { (publicLocalProp "H" captures
    (alg [] [] [] [add (callN "count" [.param "xs"]) tickCall])) with
      requiredOwnerDepths := some [("xs", some 1)] }
  let carrier := Algorithm.alias none [] [member] (algorithm (callN receiver [.resolve "H"])) none false
  let b := { (privateLocalProp "B" captures carrier) with requiredOwnerDepths := some [("xs", some 0)] }
  let both := privateProp "Both" (alg ["f"] [] [] body)
  let props := (if body.isEmpty then [] else [both]) ++ (if named then [b] else [])
  let output := if body.isEmpty then [callN "B" [], Expr.dotCall (.resolve "B") "H" none]
    else [callN "Both" [if named then .resolve "B" else .algorithmExpr carrier]]
  let owner := privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] props output)
  let scope := if outer then privateProp "Outer" (alg ["xs"] [] [owner] [coll, callN "count" [.param "xs"]]) else owner
  let positive := Expr.comparison (.param "n") [{ op := .gt, operand := .num 0 }]
  .algorithmExpr (alg [] [] [
    privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]),
    privateProp "One" (alg [] [] [] [.num 1]),
    privateProp "Two" (alg [] [] [] [.num 2]),
    privateProp "Choose" (alg ["n"] [] [] [callN "if" [.comparison (.param "n") [{ op := .eq, operand := .num 1 }],
      callN "Capture" [callN "One" []], callN "Capture" [callN "Two" []]]]),
    privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [mul tickCall (.num 100)]),
    privateProp "Mk" (alg ["n"] [] [] [callN "if" [positive, callN "Capture" [callN "Only" [.param "n"]], .num 0]]),
    privateProp "Fail" (alg ["n"] [] [] [callN "if" [positive, .binary .div (.num 1) (.num 0), .num 0]]),
    scope] rows)

def check (program : Expr) (expected : Result) (ticks : Nat) (bindings := 1) : Bool :=
  let (outcome, state) := (runResultM program).runState {}
  let keys := (state.zeroArgPropertyCache.filter (·.fst.propertyName == "H")).map (·.fst.bindingContext)
  valueIs outcome expected && state.tickCounter == ticks && state.aliasCells.length == bindings &&
    keys.length == bindings && keys.all Option.isSome && keys.eraseDups.length == bindings &&
    (entries4 state "B").isEmpty

open CallOwned (invokeF)

#guard [true, false].all fun named =>
  exposureAgrees (worksheet named [invokeF, h] [coll]) &&
  check (worksheet named [invokeF, h, invokeF, h, tickCall] [coll])
    (.sequenceValue [.atom 1, .atom 1, .atom 1, .atom 1, .atom 2]) 2
#guard check (worksheet true [] [coll]) (pair 1 1) 1
#guard [true, false].all fun named => [Expr.param "f", invokeF].all fun read =>
  check (worksheet named [read, h] [coll]) (pair 1 1) 1 &&
  check (worksheet named [h, read] [coll]) (pair 1 1) 1 &&
  check (worksheet named [read, h] [coll, tickCall] "Mk") (.sequenceValue [pair 200 1, .atom 3]) 3 &&
  check (worksheet named [h, read] [coll, tickCall] "Mk") (.sequenceValue [pair 1 200, .atom 3]) 3
#guard [true, false].all fun named =>
  let empty := callN "Coll" []
  let supplied := callN "Coll" [.num 5]
  let outer := callN "Outer" [.listLiteral [.num 5]]
  check (worksheet named [invokeF, h, invokeF, h] [coll, tickCall] "Mk")
    (.sequenceValue [.sequenceValue [.atom 200, .atom 1, .atom 300, .atom 1], .atom 4]) 4 &&
  check (worksheet named [invokeF, h] [coll, coll]) (.sequenceValue [pair 1 1, pair 1 1]) 1 &&
  check (worksheet named [invokeF, h] [empty, empty]) (.sequenceValue [pair 1 1, pair 2 2]) 2 2 &&
  check (worksheet named [h, invokeF] [supplied, supplied]) (.sequenceValue [pair 2 2, pair 3 2]) 2 2 &&
  check (worksheet named [invokeF, h] [outer, outer] "Choose" true)
    (.sequenceValue [.sequenceValue [pair 1 1, .atom 1], .sequenceValue [pair 2 2, .atom 1]]) 2 2
#guard [true, false].all fun named => [Expr.param "f", invokeF].all fun read =>
  let (outcome, state) := (runResultM (worksheet named [h, read] [coll] "Fail")).runState {}
  retainedFailure outcome state && (entries4 state "H").length == 1

end CollectingOwner

end KatLang.RuntimeAliasGuards
