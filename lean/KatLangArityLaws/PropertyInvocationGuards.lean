import KatLangArityLaws.PropertyInvocationLaws
import KatLangArityLaws.AlgorithmProjectionGuards

open KatLang

namespace KatLang.PropertyInvocationGuards

/-- Source-equivalent to `A = 5; R = Capture(A()); Call0(f) = f(); Call0(R.Algorithm)`.
    The call through a supplied link must publish A, without demanding A's original captured VALUE.
    The heap, rather than a rendered constant result, distinguishes publication from bypass. -/
def linkProgram (nested : Bool) : Expr :=
  let call (f : String) (args : List Expr) := Expr.call (.resolve f) args
  let link (f : String) := Expr.dotCall (.resolve f) "Algorithm" none
  CallReferenceGuards.program
    [("A", alg [] [] [] [.num 5]),
     ("R", alg [] [] [] [call "Capture" [call "A" []]]),
     ("S", alg [] [] [] [call "Capture" [.dotCall (.resolve "R") "Algorithm" (some [])]]),
     ("Call0", alg ["f"] [] [] [.call (.param "f") []])]
    [call "Call0" [link (if nested then "S" else "R")]]

def linkPublishes (nested : Bool) : Bool :=
  let (result, state) := (runResultM (linkProgram nested)).runState EvalState.empty
  CallReferenceGuards.valueIs result (.atom 5)
    && (state.zeroArgPropertyCache.filter (fun entry => entry.fst.propertyName == "A")).map (·.snd)
         == [(.atom 5, 1)]
    && state.activeZeroArgProperties.isEmpty

#guard linkPublishes false
#guard linkPublishes true

/-!
## A forwarding carrier publishes alike, named or inline (PROP-06)

Owner decision of 2026-12-16, Option B: an explicit call through a forwarding carrier is its
target's fresh call under the target's binding, whether the carrier is the named `B = { A }` or the
inline `{ A }`. Each guard reads the run's value, its `tick` count, its WHOLE final property cache
and its active-owner set. One `A` entry beside one tick distinguishes a publication from a second
evaluation, and the absence of any other entry shows that no carrier owns one.

These are executable checks of whole programs on the live evaluator. No theorem states their
values: the step laws of `PropertyInvocationLaws` hold for whichever binding `originBinding?`
answers and say nothing about which callee has one.
-/

def tick : Expr := .call (.algorithmExpr (.builtin .tickBuiltin)) []

/-- `{ target }` written inline: a structural forwarding carrier with no declaration of its own. -/
def inlineCarrier (target : Expr) : Expr := .algorithmExpr (.alias none [] [] target none false)

/-- `{ A + 10 }`: an anonymous calculation block, which is no carrier. -/
def calculationBlock : Expr :=
  .algorithmExpr (alg [] [] [] [CallReferenceGuards.add (.resolve "A") (.num 10)])

/-- `A = tick()`, `B = { A }`, `Only(*xs) = tick()`, `Fails = 1 / 0`, `Call0(f) = f()`,
    `Twice0(f) = f(), f()`, `Call1(f) = f(5)`, `Ignore(f) = 0`, `Forward(g) = Call0(g)` and the
    root rows. -/
def carrierProgram (rows : List Expr) : Expr :=
  CallReferenceGuards.program
    [("A", alg [] [] [] [tick]),
     ("B", .alias none [] [] (.resolve "A") none false),
     ("Only", algWithParameters [{ name := "xs", kind := .collecting }] [] [] [tick]),
     ("Fails", alg [] [] [] [.binary .div (.num 1) (.num 0)]),
     ("Call0", alg ["f"] [] [] [.call (.param "f") []]),
     ("Twice0", alg ["f"] [] [] [.call (.param "f") [], .call (.param "f") []]),
     ("Call1", alg ["f"] [] [] [.call (.param "f") [.num 5]]),
     ("Ignore", alg ["f"] [] [] [.num 0]),
     ("Forward", alg ["g"] [] [] [CallReferenceGuards.call "Call0" [.param "g"]])]
    rows

/-- A run's tick count and its whole final cache as property names with their counted values,
    provided no owner stayed active. -/
def published (state : EvalState) : Option (Nat × List (Ident × CountedResult)) :=
  if state.activeZeroArgProperties.isEmpty then
    some (state.tickCounter, state.zeroArgPropertyCache.map fun entry => (entry.fst.propertyName, entry.snd))
  else none

/-- The run succeeds with `value` after `ticks` ticks and leaves exactly `entries`. -/
def leaves (rows : List Expr) (value : Result) (ticks : Nat) (entries : List (Ident × CountedResult)) : Bool :=
  let (result, state) := (runResultM (carrierProgram rows)).runState EvalState.empty
  CallReferenceGuards.valueIs result value && published state == some (ticks, entries)

/-- The expected failure occurs before any tick or publication and leaves no active owner. -/
def failsCleanly (rows : List Expr) (expected : Except Error Result → Bool) : Bool :=
  let (result, state) := (runResultM (carrierProgram rows)).runState EvalState.empty
  expected result && published state == some (0, [])

def name (n : Ident) : Expr := .resolve n
def through (f : Ident) (carrier : Expr) : Expr := CallReferenceGuards.call f [carrier]
def seq (values : List Int) : Result := .sequenceValue (values.map .atom)
def entryOf (n : Ident) (value : Int) : List (Ident × CountedResult) := [(n, (.atom value, 1))]

-- `Call0({ A }), A` and `Call0(B), A`: one tick, and the one entry is A's, holding the call's result.
#guard leaves [through "Call0" (inlineCarrier (name "A")), name "A"] (seq [1, 1]) 1 (entryOf "A" 1)
#guard leaves [through "Call0" (name "B"), name "A"] (seq [1, 1]) 1 (entryOf "A" 1)
-- The call alone establishes the entry: no read took part.
#guard leaves [through "Call0" (inlineCarrier (name "A"))] (.atom 1) 1 (entryOf "A" 1)
#guard leaves [through "Call0" (name "B")] (.atom 1) 1 (entryOf "A" 1)
-- `Twice0({ A }), A`: the second call is fresh and replaces nothing.
#guard leaves [through "Twice0" (inlineCarrier (name "A")), name "A"]
  (.sequenceValue [seq [1, 2], .atom 1]) 2 (entryOf "A" 1)
#guard leaves [through "Twice0" (name "B"), name "A"]
  (.sequenceValue [seq [1, 2], .atom 1]) 2 (entryOf "A" 1)
-- `A, Call0({ A }), A`: an established entry is neither read nor replaced.
#guard leaves [name "A", through "Call0" (inlineCarrier (name "A")), name "A"] (seq [1, 2, 1]) 2 (entryOf "A" 1)
#guard leaves [name "A", through "Call0" (name "B"), name "A"] (seq [1, 2, 1]) 2 (entryOf "A" 1)
-- A further forwarding hop transports the same origin: `Forward({ A }), A`.
#guard leaves [through "Forward" (inlineCarrier (name "A")), name "A"] (seq [1, 1]) 1 (entryOf "A" 1)
#guard leaves [through "Forward" (name "B"), name "A"] (seq [1, 1]) 1 (entryOf "A" 1)
-- An inline carrier of the named carrier reaches the same terminal binding: `Call0({ B }), A`.
#guard leaves [through "Call0" (inlineCarrier (name "B")), name "A"] (seq [1, 1]) 1 (entryOf "A" 1)
-- A carrier's target is a name or a declared member path, so a carrier of an inline block is no
-- carrier form: such a host-built tree is refused before it runs, and nothing is published.
#guard failsCleanly [through "Call0" (inlineCarrier (inlineCarrier (name "A"))), name "A"]
  (fun r => CallReferenceGuards.isIllegal r (aliasTargetNotStaticPathMessage "(inline library)"))
-- A collecting-only target accepts the empty supply: `Call0({ Only }), Only`.
#guard leaves [through "Call0" (inlineCarrier (name "Only")), name "Only"] (seq [1, 1]) 1 (entryOf "Only" 1)

-- `Call0({ A + 10 }), A`: a calculation block names no binding, and its row READS A.
#guard leaves [through "Call0" calculationBlock, name "A"] (seq [11, 1]) 1 (entryOf "A" 1)
-- Passing a carrier evaluates nothing and establishes nothing.
#guard leaves [through "Ignore" (inlineCarrier (name "A"))] (.atom 0) 0 []
#guard leaves [through "Ignore" (name "B")] (.atom 0) 0 []
-- A supplied argument establishes nothing: `Call1({ Only }), Only` evaluates `Only` twice.
#guard leaves [through "Call1" (inlineCarrier (name "Only")), name "Only"] (seq [1, 2]) 2 (entryOf "Only" 2)
-- A failed call publishes nothing and leaves no active owner; an arity rejection runs nothing.
#guard failsCleanly [through "Call0" (inlineCarrier (name "Fails"))] CallReferenceGuards.isDivByZero
#guard failsCleanly [through "Call1" (inlineCarrier (name "A"))] (fun r => CallReferenceGuards.isArity r 0 1)

end KatLang.PropertyInvocationGuards
