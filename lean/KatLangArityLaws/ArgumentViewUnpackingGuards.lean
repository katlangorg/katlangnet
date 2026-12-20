import KatLangArityLaws.ArgumentViewUnpacking
import KatLangArityLaws.ArgumentViewGuards

open KatLang KatLang.CallReferenceGuards KatLang.ArgumentViewGuards

/-!
# Issue #207 / Q-84 guards: assignment deconstruction of `R.Arguments` on whole programs

Every guard runs a whole program through the authoritative `runResult` / `runResultWithState`: the
root demand, the deconstruction target's property, the helper call whose head is the unpacking
receiver, `EvalBody.bindUserHead` and `EvalBody.unpackedHead`, the plan's supply
(`argumentViewCells`) and the cell VALUE demands that follow. A deconstruction is written as the
front end elaborates it (`decon`): one hoisted source property and one helper call per target,
every helper with the SAME unpacking receiver.

As in `ArgumentViewGuards.lean`, heap observations count production `NeedCell`s: an `x * x` cell
is one execution of `Sq`, a `Sq(5)` cell is one prepared argument of the captured call (ZERO such
cells means the supply was never prepared), and a Ready `1` cell counts executions of the spread
`Pair()*`. SELECTIVE DEMAND is observed through those counts, never through final values alone.
The laws are in `ArgumentViewUnpacking.lean`; the same programs run on the C# engines in
`ArgumentViewDeconstructionTests` and `conformance/features/argument-view-deconstruction.json`.
-/

namespace KatLang.ArgumentViewUnpackingGuards

def fix (name : Ident) : ParameterPattern := .capture { name := name }
def col (name : Ident) : ParameterPattern := .capture { name := name, kind := .collecting }

def targetName : ParameterPattern → Option Ident
  | .capture p => some p.name
  | _ => none

/-- The helper of one target: its one parameter is the unpacking receiver shared by the group. -/
def helper (targets : List ParameterPattern) (name : Ident) : Algorithm :=
  algWithParameterPatterns [.unpacking targets] [] [] [.param name]

/-- `targets = rhs` as the front end elaborates it. -/
def decon (targets : List ParameterPattern) (rhs : Expr) : List (Ident × Algorithm) :=
  ("$deconstruct$0", alg [] [] [] [rhs]) ::
    targets.filterMap fun target => (targetName target).map fun name =>
      (name, alg [] [] [] [.call (.algorithmExpr (helper targets name)) [.resolve "$deconstruct$0"]])

def div0 : Expr := .binary .div (.num 1) (.num 0)
def V : Expr := .resolve "V"
def name (x : Ident) : Expr := .resolve x
def at' (target : Expr) (index : Int) : Expr := .index target [.num index]
def tick : Expr := .call (.resolve "tick") []

/-- `V = R.Arguments`. -/
def storedV : List (Ident × Algorithm) := [("V", alg [] [] [] [args R])]

/-- `Pack(*items) = 0`: a callee that accepts any number of arguments. -/
def pack : List (Ident × Algorithm) :=
  [("Pack", algWithParameters [{ name := "items", kind := .collecting }] [] [] [.num 0])]

def packOf (items : List Expr) : Expr := callF "Pack" items
def atoms (ns : List Int) : Result := .listValue (ns.map Result.atom)
def seq (ns : List Int) : Result := .sequenceValue (ns.map Result.atom)

/-! ## The issue's example -/

def issueCall : Expr := callF "Add" [.num 10, div0]
def issueDecon : List (Ident × Algorithm) := storedV ++ decon [fix "firstArg", col "others"] V

-- `firstArg, *others = V` / `firstArg` is 10: the failing second argument is never demanded.
#guard valueIs (run issueCall [name "firstArg"] issueDecon) (.atom 10)
-- With only the final row changed to `others[0]`: the second argument's own failure, as `V[1]`.
#guard isDivByZero (run issueCall [at' (name "others") 0] issueDecon)
#guard isDivByZero (run issueCall [at' V 1] issueDecon)
-- Counting the ordinary tail demands the same slice as reading the tail.
#guard isDivByZero (run issueCall [callF "count" [name "others"]] issueDecon)
#guard isDivByZero (run issueCall [name "others"] issueDecon)
-- A direct view (`= R.Arguments`) is the same value.
#guard valueIs (run issueCall [name "firstArg"] (decon [fix "firstArg", col "others"] (args R))) (.atom 10)

/-! ## Allocation: fixed targets from both ends, the collector the exact middle -/

#guard valueIs (run add1020 [name "a", name "b"] (decon [fix "a", fix "b"] (args R))) (seq [10, 20])
#guard valueIs (run add1020 [name "b", name "a"] (storedV ++ decon [fix "a", fix "b"] V)) (seq [20, 10])
#guard valueIs (run add1020 [name "all"] (decon [col "all"] (args R))) (atoms [10, 20])
#guard valueIs (run add1020 [callF "count" [name "all"]] (decon [col "all"] (args R))) (.atom 2)
-- An empty view: a lone collector binds `[]`; a fixed target has no position.
#guard valueIs (run (callF "Zero" []) [name "all"] (decon [col "all"] (args R))) (atoms [])
#guard isArity (run (callF "Zero" []) [name "a"] (decon [fix "a", col "rest"] (args R))) 1 0
#guard valueIs (run (callF "Zero" []) [.num 1] (decon [fix "a", col "rest"] (args R))) (.atom 1)
-- Prefix, collector and suffix.
def fiveTargets : List ParameterPattern := [fix "a", fix "b", col "m", fix "y", fix "z"]
def fiveRows : List Expr := [name "a", name "b", name "m", name "y", name "z"]
#guard valueIs (run (packOf [.num 1, .num 2, .num 3, .num 4, .num 5, .num 6]) fiveRows (pack ++ decon fiveTargets (args R)))
  (.sequenceValue [.atom 1, .atom 2, atoms [3, 4], .atom 5, .atom 6])
#guard valueIs (run (packOf [.num 1, .num 2, .num 3, .num 4]) fiveRows (pack ++ decon fiveTargets (args R)))
  (.sequenceValue [.atom 1, .atom 2, atoms [], .atom 3, .atom 4])
#guard isArity (run (packOf [.num 1, .num 2, .num 3]) [name "a"] (pack ++ decon fiveTargets (args R))) 4 3
#guard valueIs (run (packOf [.num 1, .num 2, .num 3]) [name "init", name "z"] (pack ++ decon [col "init", fix "z"] (args R)))
  (.sequenceValue [atoms [1, 2], .atom 3])
-- The EFFECTIVE supply: an explicit spread's items are separate positions.
#guard valueIs (run (packOf [.num 1, .sequenceSpread (callF "Pair" []), .num 4]) [name "a", name "m", name "z"]
    (pack ++ decon [fix "a", col "m", fix "z"] (args R)))
  (.sequenceValue [.atom 1, atoms [1, 2], .atom 4])

/-! ## A structured argument is one position -/

#guard valueIs (run (packOf [.num 1, .capture [.num 2, .num 3], .listLiteral [.num 4, .num 5], .num 6])
    [name "a", name "b", name "rest"] (pack ++ decon [fix "a", fix "b", col "rest"] (args R)))
  (.sequenceValue [.atom 1, seq [2, 3], .listValue [atoms [4, 5], .atom 6]])
-- One sequence argument is one item: two targets cannot bind it.
#guard isArity (run (packOf [.capture [.num 1, .num 2]]) [name "a"] (pack ++ decon [fix "a", fix "b"] (args R))) 2 1
#guard valueIs (run (packOf [.capture [.num 1, .num 2]]) [name "all"] (pack ++ decon [col "all"] (args R)))
  (.listValue [seq [1, 2]])

/-! ## Cardinality comes before every argument VALUE -/

-- Three positions, the first of which would fail if it were demanded.
def failingFirst : Expr := callF "Pick" [div0, .num 2, .num 3]
#guard isArity (run failingFirst [name "a"] (decon [fix "a", fix "b"] (args R))) 2 3
#guard isArity (run failingFirst [name "a"] (decon [fix "a", fix "b", fix "c", fix "d"] (args R))) 4 3
#guard isArity (run failingFirst [name "a"] (decon [fix "a", fix "b", fix "c", col "d", fix "e"] (args R))) 4 3
-- The mismatch is reported only when a target is used.
#guard valueIs (run failingFirst [.num 7] (decon [fix "a", fix "b"] (args R))) (.atom 7)
-- With the right count the failing argument is its target's own, and the others are readable.
#guard isDivByZero (run failingFirst [name "a"] (decon [fix "a", fix "b", fix "c"] (args R)))
#guard valueIs (run failingFirst [name "b"] (decon [fix "a", fix "b", fix "c"] (args R))) (.atom 2)

/-! ## Selective demand, observed on the heap -/

/-- `R = Capture(Pick(Sq(5), Sq(6), Sq(7)))`. -/
def threeSq : Expr := callF "Pick" [sq 5, sq 6, sq 7]
def threeFixed : List (Ident × Algorithm) := storedV ++ decon [fix "a", fix "b", fix "c"] V
def headRest : List (Ident × Algorithm) := storedV ++ decon [fix "first", col "others"] V

-- An unused deconstruction leaves the supply unprepared: no `Sq(5)` argument cell exists.
#guard valueIs (run threeSq [.num 7] threeFixed) (.atom 7)
#guard cellsOf (heap threeSq [.num 7] threeFixed) (sq 5) == 0
-- Reading one fixed target prepares the supply (one cell per argument) and runs ONE `Sq`.
#guard valueIs (run threeSq [name "b"] threeFixed) (.atom 36)
#guard cellsOf (heap threeSq [name "b"] threeFixed) (sq 5) == 1
#guard cellsOf (heap threeSq [name "b"] threeFixed) xx == 1
-- The target and the view share that one execution, whoever reads first.
#guard valueIs (run threeSq [name "b", at' V 1, name "b"] threeFixed) (seq [36, 36, 36])
#guard cellsOf (heap threeSq [name "b", at' V 1, name "b"] threeFixed) xx == 1
#guard cellsOf (heap threeSq [at' V 1, name "b"] threeFixed) xx == 1
#guard cellsOf (heap threeSq [name "a", name "c"] threeFixed) xx == 2
-- Counting the collected list reads both cells in its slice.
#guard valueIs (run threeSq [callF "count" [name "others"]] headRest) (.atom 2)
#guard cellsOf (heap threeSq [callF "count" [name "others"]] headRest) xx == 2
-- Selecting one collected position reads the same whole slice, shared with the view.
#guard valueIs (run threeSq [at' (name "others") 1] headRest) (.atom 49)
#guard cellsOf (heap threeSq [at' (name "others") 1] headRest) xx == 2
#guard cellsOf (heap threeSq [at' (name "others") 1, at' V 2, at' (name "others") 1] headRest) xx == 2
-- A whole read runs every collected argument, and none twice.
#guard valueIs (run threeSq [name "others"] headRest) (atoms [36, 49])
#guard cellsOf (heap threeSq [name "others"] headRest) xx == 2
#guard cellsOf (heap threeSq [at' (name "others") 1, name "others", at' V 1] headRest) xx == 2

-- A fixed read skips a failing tail. Any tail read must construct the entire slice.
def failingMiddle : Expr := callF "Pick" [.num 10, div0, .num 30]
#guard valueIs (run failingMiddle [name "first"] headRest) (.atom 10)
#guard isDivByZero (run failingMiddle [callF "count" [name "others"]] headRest)
#guard isDivByZero (run failingMiddle [at' (name "others") 1, callF "count" [name "others"], name "first"]
    (decon [fix "first", col "others"] (args R)))
#guard isDivByZero (run failingMiddle [at' (name "others") 0] (decon [fix "first", col "others"] (args R)))
#guard isDivByZero (run failingMiddle [name "others"] (decon [fix "first", col "others"] (args R)))

-- `tick()` as the argument: one execution for the target and the view together.
#guard valueIs (run (callF "Add" [tick, .num 5]) [name "a", at' V 0, name "a", tick]
    (storedV ++ decon [fix "a", fix "b"] V)) (seq [1, 1, 1, 2])
#guard valueIs (run (callF "Add" [tick, .num 5]) [at' V 0, name "a", tick]
    (storedV ++ decon [fix "a", fix "b"] V)) (seq [1, 1, 2])

/-! ## The captured target is never invoked -/

-- `R = Capture(Sq(5))`: unpacking lists the argument and executes no `Sq` (no `x * x` cell).
#guard valueIs (run (sq 5) [name "all"] (decon [col "all"] (args R))) (atoms [5])
#guard cellsOf (heap (sq 5) [name "all"] (decon [col "all"] (args R))) xx == 0
-- An explicit invocation still runs it, over the same argument cell.
#guard valueIs (run (sq 5) [name "a", invoke R] (decon [fix "a"] (args R))) (seq [5, 25])

/-! ## Preparation: an explicit spread runs when a target is first read, once -/

def spreadPair : Expr := callF "Add" [.sequenceSpread (callF "Pair" [])]
-- Unused: the spread never ran (no Ready `1` cell).
#guard readyCellsOf (heap spreadPair [.num 7] (decon [fix "x", fix "y"] (args R))) (.atom 1) == 0
-- Read: the spread ran once, for the targets, `count` and the invocation together.
#guard valueIs (run spreadPair [name "x", name "y", dot (args R) "count", invoke R] (decon [fix "x", fix "y"] (args R)))
  (seq [1, 2, 2, 3])
#guard readyCellsOf (heap spreadPair [name "x", name "y", dot (args R) "count", invoke R]
    (decon [fix "x", fix "y"] (args R))) (.atom 1) == 1
-- A failing spread fails the first target read, exactly as it fails `count`; unused, nothing fails.
#guard isDivByZero (run boomed [name "x"] (decon [fix "x", fix "y"] (args R)))
#guard isDivByZero (run boomed [dot (args R) "count"])
#guard valueIs (run boomed [.num 7] (decon [fix "x", fix "y"] (args R))) (.atom 7)

/-! ## A target is a value; the other uses of a view are unchanged -/

def apInc : Expr := callF "Ap" [.resolve "Inc", .num 5]
-- The argument spread still transports the original cells: `Inc` stays callable there.
#guard valueIs (run apInc [callF "Ap" [.sequenceSpread V], name "x"] (storedV ++ decon [fix "f", fix "x"] V)) (seq [6, 5])
-- The target holds the argument's VALUE, as `V[0]` does: `Inc`'s zero-argument demand.
#guard isArity (run apInc [name "f"] (decon [fix "f", fix "x"] (args R))) 1 0
#guard isArity (run apInc [at' (args R) 0]) 1 0
-- A value-position spread on the right-hand side is still refused.
#guard isTypeMismatch (run add1020 [name "a"] (storedV ++ decon [fix "a", fix "b"] (.sequenceSpread V)))
  argumentViewSpreadMessage
-- A plain definition retains the view; a list or a sequence holding it is opened as itself.
#guard valueIs (run add1020 [.compare .eq (name "saved") V, dot (name "saved") "count"]
    (storedV ++ [("saved", alg [] [] [] [V])])) (.sequenceValue [.bool true, .atom 2])
#guard valueIs (run add1020 [.compare .eq (name "x") V, callF "count" [name "rest"]]
    (storedV ++ decon [fix "x", col "rest"] (.listLiteral [V]))) (.sequenceValue [.bool true, .atom 0])
#guard valueIs (run add1020 [.compare .eq (name "x") V, name "y"]
    (storedV ++ decon [fix "x", fix "y"] (.capture [V, .num 5]))) (.sequenceValue [.bool true, .atom 5])
#guard isArity (run add1020 [name "x"] (storedV ++ decon [fix "x", fix "y"] (.listLiteral [V]))) 2 1
-- A call reference itself is still one item.
#guard isArity (run add1020 [name "x"] (decon [fix "x", fix "y"] R)) 2 1

/-! ## Ordinary deconstruction is unchanged -/

#guard valueIs (run add1020 [name "x", name "y", name "z"]
    (decon [fix "x", col "y", fix "z"] (.listLiteral [.num 1, .capture [.num 2, .num 3], .num 4])))
  (.sequenceValue [.atom 1, .listValue [seq [2, 3]], .atom 4])
#guard valueIs (run add1020 [name "a", name "b"] (decon [fix "a", col "b"] (.num 7))) (.sequenceValue [.atom 7, atoms []])
-- A list source must complete even to read a fixed target.
#guard isDivByZero (run add1020 [at' (name "rest") 1]
    (decon [fix "a", col "rest"] (.listLiteral [.num 1, div0, .num 5])))
#guard isDivByZero (run add1020 [name "a"] (decon [fix "a", col "rest"] (.listLiteral [.num 1, div0, .num 5])))

/-! ## Host-built heads: the ordinary call, the loop step, and where the receiver is not the whole head -/

/-- `H`: a host-built algorithm whose head is `patterns` and whose rows are `rows`. -/
def hostH (patterns : List ParameterPattern) (rows : List Expr) : List (Ident × Algorithm) :=
  [("H", algWithParameterPatterns patterns [] [] rows)]

-- A head that is exactly the receiver unpacks through the ORDINARY call of a named algorithm.
#guard valueIs (run issueCall [callF "H" [args R]] (hostH [.unpacking [fix "p", fix "q"]] [.param "p"])) (.atom 10)
#guard isDivByZero (run issueCall [callF "H" [args R]] (hostH [.unpacking [fix "p", fix "q"]] [.param "q"]))
#guard isArity (run issueCall [callF "H" [args R]] (hostH [.unpacking [fix "p", fix "q", fix "r"]] [.param "p"])) 3 2
-- …and through the LOOP STEP, whose first state is the one cell holding the view.
#guard valueIs (run add1020 [.dotCall (callF "H" [args R]) "repeat" (some [.num 1])]
    (hostH [.unpacking [fix "p", fix "q"]] [.param "q", .param "p"])) (seq [20, 10])
-- Beside another parameter the receiver is not the whole head: the view stays ONE item, as before.
#guard isArity (run add1020 [callF "H" [args R, .num 1]]
    (hostH [.unpacking [fix "p", fix "q"], fix "r"] [.param "r"])) 2 1
#guard valueIs (run add1020 [callF "H" [args R, .num 1]]
    (hostH [.unpacking [col "p"], fix "r"] [callF "count" [.param "p"]])) (.atom 1)

end KatLang.ArgumentViewUnpackingGuards
