import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (alg algWithParameters algWithParameterPatterns algPrivate runResult Algorithm Error Result EvalOutcome)


namespace LazyCollections

private def tick : KatLang.Expr := .call (.resolve "tick") []
/-- `1 / 0`. -/
private def bad : KatLang.Expr := .binary .div (.num 1) (.num 0)
private def lst (xs : List KatLang.Expr) : KatLang.Expr := .listLiteral xs
private def dot (target : KatLang.Expr) (name : String) (args : Option (List KatLang.Expr) := none) : KatLang.Expr :=
  .dotCall target name args
/-- `{param => body}`: the block `{body}` over its one implicit parameter. -/
private def block (param : String) (body : KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (alg [param] [] [] [body])
private def n : KatLang.Expr := .param "n"
private def gt (a b : KatLang.Expr) : KatLang.Expr := .comparison a [{ op := .gt, operand := b }]
private def lt (a b : KatLang.Expr) : KatLang.Expr := .comparison a [{ op := .lt, operand := b }]
private def eq (a b : KatLang.Expr) : KatLang.Expr := .comparison a [{ op := .eq, operand := b }]
private def call (name : String) (args : List KatLang.Expr) : KatLang.Expr := .call (.resolve name) args

/-- A program: private properties, then its output rows. -/
private def program (props : List (String × Algorithm)) (rows : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] props rows)

private def value (rows : List KatLang.Expr) (props : List (String × Algorithm) := []) :
    EvalOutcome Result := runResult (program props rows)

private def gives (r : EvalOutcome Result) (expected : Result) : Bool :=
  match r with
  | .ok v => v == expected
  | _ => false

private def failsWith (check : Error → Bool) (r : EvalOutcome Result) : Bool :=
  match r with
  | .error e => check e
  | _ => false

private def atoms (xs : List Int) : Result := .listValue (xs.map Result.atom)

/-! ## Receivers complete before consumption -/

#guard failsWith innermostIsDivByZero (value [.index (lst [.num 10, bad]) [.num 0]])

#guard failsWith innermostIsDivByZero
  (value [dot (dot (lst [.num 1, .num 2]) "map" (some [block "n" (call "if" [eq n (.num 1), .num 10, bad])])) "first"])

#guard failsWith innermostIsDivByZero
  (value [dot (dot (lst [.num 1, .num 0]) "filter" (some [block "n" (gt (.binary .div (.num 1) n) (.num 0))]))
    "take" (some [.num 1])])

/-! ## Sharing and demand order -/

/-- `L = [tick(), tick(), tick()]`. -/
private def threeTicks : Algorithm := alg [] [] [] [lst [tick, tick, tick]]

#guard gives
  (value [.index (.resolve "L") [.num 2, .num 0, .num 2], .index (.resolve "L") [.num 0], tick] [("L", threeTicks)])
  (.sequenceValue [.sequenceValue [.atom 3, .atom 1, .atom 3], .atom 1, .atom 4])

#guard gives (value [.resolve "L", tick] [("L", alg [] [] [] [lst [tick]])])
  (.sequenceValue [atoms [1], .atom 2])

#guard gives
  (value [call "Head" [.resolve "L"], dot (.resolve "L") "first", .index (.resolve "L") [.num 0], tick]
    [("L", threeTicks), ("Head", alg ["xs"] [] [] [.index (.param "xs") [.num 0]])])
  (.sequenceValue [.atom 1, .atom 1, .atom 1, .atom 4])

#guard gives (value [.index (call "Make" []) [.num 0], .index (call "Make" []) [.num 0]]
    [("Make", alg [] [] [] [lst [tick]])])
  (.sequenceValue [.atom 1, .atom 2])

/-! ## List literals -/

#guard failsWith innermostIsDivByZero (value [dot (lst [.sequenceSpread (.capture [bad])]) "count"])
#guard failsWith innermostIsDivByZero (value [dot (lst [bad]) "count"])

#guard failsWith innermostIsDivByZero (value [dot (lst [.emptySequence, lst [], lst [bad]]) "count"])
#guard failsWith innermostIsDivByZero (value [.index (.index (lst [lst [.num 1, bad], .num 2]) [.num 0]) [.num 0]])

#guard failsWith innermostIsDivByZero (value [dot (lst [bad, .num 7]) "last"])

/-! ## map -/

#guard failsWith (innermostIsNotAnAlgorithm "map transform") (value [call "count" [call "map" [lst [.num 1, .num 2], .num 7]]])

#guard failsWith innermostIsDivByZero (value [call "first" [call "map" [lst [bad], .num 7]]])
#guard failsWith (innermostIsNotAnAlgorithm "map transform") (value [call "first" [call "map" [lst [.num 1], .num 7]]])

#guard gives (value [call "map" [lst [], .num 7]]) (atoms [])

#guard gives
  (value [.index (.resolve "M") [.num 2], .index (.resolve "M") [.num 2], .index (.resolve "M") [.num 0], tick]
    [("M", alg [] [] [] [dot (lst [.num 1, .num 2, .num 3]) "map" (some [block "n" (.binary .mul n tick)])])])
  (.sequenceValue [.atom 9, .atom 9, .atom 1, .atom 4])

/-! ## filter -/

/-- `Big(n) = tick() > 0 and n > 2`: every invocation is one `tick`. -/
private def bigAlg : Algorithm :=
  alg ["n"] [] [] [.binary .and (gt tick (.num 0)) (gt n (.num 2))]

/-- `F = [1, 2, 3, 4].filter(Big)`. -/
private def filteredAlg : Algorithm :=
  alg [] [] [] [dot (lst [.num 1, .num 2, .num 3, .num 4]) "filter" (some [.resolve "Big"])]

private def filterProps : List (String × Algorithm) := [("Big", bigAlg), ("F", filteredAlg)]

#guard gives (value [dot (.resolve "F") "first", dot (.resolve "F") "first", tick] filterProps)
  (.sequenceValue [.atom 3, .atom 3, .atom 5])

#guard gives (value [.index (.resolve "F") [.num 0], .index (.resolve "F") [.num 1], tick] filterProps)
  (.sequenceValue [.atom 3, .atom 4, .atom 5])

#guard gives
  (value [dot (.resolve "F") "count", dot (.resolve "F") "first", dot (.resolve "F") "last", tick] filterProps)
  (.sequenceValue [.atom 2, .atom 3, .atom 4, .atom 5])

#guard failsWith innermostIsBadIndex (value [.index (.resolve "F") [.num 2]] filterProps)

private def failing : KatLang.Expr :=
  dot (lst [.num 1, .num 0, .num 5]) "filter" (some [block "n" (gt (.binary .div (.num 1) n) (.num 0))])
#guard failsWith innermostIsDivByZero (value [.index failing [.num 0]])
#guard failsWith innermostIsDivByZero (value [dot failing "count"])

#guard failsWith (innermostIsBooleanRequired "filter predicate result" "numeric value 1")
  (value [dot (dot (lst [.num 1]) "filter" (some [block "n" n])) "count"])

#guard gives (value [dot (lst []) "filter" (some [.num 7])]) (atoms [])
#guard failsWith (innermostIsNotAnAlgorithm "filter predicate") (value [dot (dot (lst [.num 1]) "filter" (some [.num 7])) "take" (some [.num 0])])
#guard failsWith (innermostIsNotAnAlgorithm "filter predicate")
  (value [dot (dot (lst [.num 1]) "filter" (some [.num 7])) "count"])

#guard gives
  (value [dot (.resolve "K") "count", .resolve "K", tick]
    [("K", alg [] [] [] [dot (lst [tick, tick]) "filter" (some [block "n" (gt n (.num 0))])])])
  (.sequenceValue [.atom 2, atoms [1, 2], .atom 3])

/-! ## Pipelines -/

#guard failsWith innermostIsDivByZero
  (value [dot
    (dot (dot (dot (lst [.num 1, .num 2, .num 3, .num 4, bad]) "filter" (some [block "n" (gt n (.num 1))]))
      "map" (some [block "n" (.binary .mul n (.num 10))]))
      "filter" (some [block "n" (lt n (.num 40))]))
    "take" (some [.num 2])])

#guard failsWith innermostIsDivByZero
  (value [.index (call "Evens" [lst [.num 1, .num 2, .num 3, .num 4, bad]]) [.num 1]]
    [("Evens", alg ["xs"] [] [] [dot
      (dot (.param "xs") "filter" (some [block "n" (eq (.binary .mod n (.num 2)) (.num 0))]))
      "map" (some [block "n" (.binary .mul n n)])])])

#guard failsWith (innermostIsNotAnAlgorithm "map transform")
  (value [dot (dot (dot (lst [.num 1, .num 2, .num 3]) "filter" (some [block "n" (gt n (.num 1))])) "map"
    (some [.num 7])) "count"])

/-! ## take -/

#guard failsWith innermostIsDivByZero (value [dot (lst [bad]) "take" (some [.boolLiteral true])])

#guard failsWith innermostIsDivByZero (value [dot (dot (lst [bad, .num 2]) "take" (some [.num 1])) "count"])
#guard gives (value [dot (lst [tick, tick]) "take" (some [.num 5])]) (atoms [1, 2])

#guard gives (value [dot (.resolve "F") "take" (some [.num 0]), tick] filterProps)
  (.sequenceValue [atoms [], .atom 5])

#guard gives (value [dot (dot (.resolve "F") "take" (some [.num 100])) "first", tick] filterProps)
  (.sequenceValue [.atom 3, .atom 5])

#guard gives (value [dot (dot (.resolve "F") "take" (some [.num 1])) "count", tick] filterProps)
  (.sequenceValue [.atom 1, .atom 5])

/-! ## Postfix selection -/

#guard failsWith innermostIsDivByZero (value [.index (lst [bad, .num 2]) [.num 5]])
#guard failsWith innermostIsDivByZero
  (value [.index (lst [bad, .num 2]) [.boolLiteral true]])

#guard failsWith innermostIsDivByZero (value [.index (lst [tick, bad, tick]) [.num 2, .num 1, .num 0]])
#guard failsWith innermostIsDivByZero (value [.index (lst [.num 7, bad]) [.num 0, .num 0]])

/-! ## Structural patterns -/

/-- `Fst([x, y]) = x`. -/
private def fstAlg : Algorithm :=
  algWithParameterPatterns [.listValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"]
/-- `Snd([x, y]) = y`. -/
private def sndAlg : Algorithm :=
  algWithParameterPatterns [.listValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"]
/-- `Rest([x, *rest]) = rest.count`. -/
private def restAlg : Algorithm :=
  algWithParameterPatterns
    [.listValue [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] []
    [dot (.param "rest") "count"]
/-- `Pair((x, y)) = x`. -/
private def pairAlg : Algorithm :=
  algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"]

#guard failsWith innermostIsDivByZero (value [call "Fst" [lst [.num 1, bad]]] [("Fst", fstAlg)])
#guard failsWith innermostIsDivByZero (value [call "Snd" [lst [.num 1, bad]]] [("Snd", sndAlg)])

#guard failsWith innermostIsDivByZero (value [call "Fst" [lst [bad]]] [("Fst", fstAlg)])

#guard failsWith innermostIsDivByZero (value [call "Rest" [lst [.num 1, bad, bad]]] [("Rest", restAlg)])

#guard failsWith innermostIsDivByZero (value [call "Pair" [lst [bad, .num 2]]] [("Pair", pairAlg)])

#guard gives
  (value [call "Twice" [.resolve "L"], .index (.resolve "L") [.num 0], tick]
    [("L", threeTicks),
     ("Twice", algWithParameterPatterns
        [.listValue [.capture { name := "x" }, .capture { name := "y" }, .capture { name := "z" }]] [] []
        [.binary .add (.param "x") (.param "x")])])
  (.sequenceValue [.atom 2, .atom 1, .atom 4])

/-- `Kind(0) = 100` / `Kind(xs) = 7`: a scalar literal clause, then a plain binder. -/
private def kindFamily : Algorithm :=
  .conditional none [] [
    ⟨.litInt 0, alg [] [] [] [.num 100]⟩,
    ⟨.bind "xs", alg [] [] [] [.num 7]⟩]

#guard failsWith innermostIsDivByZero
  (value [call "Kind" [dot (lst [.num 1, .num 2]) "filter" (some [block "n" (gt bad (.num 0))])]]
    [("Kind", kindFamily)])

/-- `Shape([]) = 0` / `Shape([a, r]) = a`. -/
private def shapeFamily : Algorithm :=
  .conditional none [] [
    ⟨.listValue [], alg [] [] [] [.num 0]⟩,
    ⟨.listValue [.bind "a", .bind "r"], alg [] [] [] [.param "a"]⟩]

#guard gives
  (value [call "Shape" [dot (lst [.num 1, .num 2, .num 3]) "filter" (some [.resolve "Big2"])], tick]
    [("Big2", alg ["n"] [] [] [.binary .and (gt tick (.num 0)) (gt n (.num 1))]), ("Shape", shapeFamily)])
  (.sequenceValue [.atom 2, .atom 4])

/-- `Same(x, x) = 1`. -/
private def sameAlg : Algorithm := alg ["x", "x"] [] [] [.num 1]

#guard gives (value [call "Same" [lst [.num 1, .binary .add (.num 1) (.num 1)], lst [.num 1, .num 2]]]
    [("Same", sameAlg)]) (.atom 1)
#guard failsWith innermostIsDivByZero (value [call "Same" [lst [.num 1], lst [bad]]] [("Same", sameAlg)])

/-! ## Explicit spread and the strict builtins -/

/-- `Count(*xs) = xs.count`. -/
private def countAlg : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] [] [dot (.param "xs") "count"]

#guard failsWith innermostIsDivByZero
  (value [call "Count" [.sequenceSpread (lst [bad, .num 2])]] [("Count", countAlg)])
#guard failsWith innermostIsDivByZero (value [call "Count" [.sequenceSpread (lst [lst [bad], .num 2])]] [("Count", countAlg)])

#guard gives (value [call "Count" [.sequenceSpread (.resolve "F")]] (("Count", countAlg) :: filterProps))
  (.atom 2)

#guard gives (value [call "sum" [lst [.num 1, .binary .mul (.num 2) (.num 3)]]]) (.atom 7)
#guard failsWith innermostIsDivByZero (value [call "skip" [lst [bad, .num 2], .num 1]])

#guard failsWith innermostIsDivByZero
  (value [call "reduce" [lst [.num 1, bad], .resolve "Pick", .num 0]]
    [("Pick", alg ["item", "acc"] [] [] [.num 5])])

/-! ## Evaluator equality -/

#guard gives (value [eq (lst [.num 1, .binary .add (.num 1) (.num 1)]) (lst [.num 1, .num 2])]) (.bool true)
#guard gives
  (value [.comparison (lst [lst [.binary .add (.num 1) (.num 1)]]) [{ op := .ne, operand := lst [lst [.num 3]] }]])
  (.bool true)

#guard gives (value [eq (lst [tick]) (lst [tick])]) (.bool false)
#guard failsWith innermostIsDivByZero (value [eq (lst [.num 1]) (lst [bad])])

#guard gives (value [dot (lst [lst [.num 1, .binary .add (.num 1) (.num 1)]]) "contains" (some [lst [.num 1, .num 2]])])
  (.bool true)
#guard gives
  (value [dot (dot (lst [lst [.binary .add (.num 0) (.num 1)], lst [.num 1]]) "distinct") "count"]) (.atom 1)

/-! ## The run result -/

#guard gives (value [lst [lst [tick, tick], tick], lst [tick]])
  (.sequenceValue [.listValue [atoms [1, 2], .atom 3], atoms [4]])

#guard gives (value [dot (lst [tick, tick]) "filter" (some [block "n" (gt tick (.num 0))])]) (atoms [1, 2])

#guard failsWith innermostIsDivByZero (value [lst [.num 1, bad]])

/-! ## A failing suffix precedes every downstream stage and consumer -/

/-- `S(k) = 0 * tick() + k`: one tick per source read. -/
private def readAlg : Algorithm :=
  alg ["k"] [] [] [.binary .add (.binary .mul (.num 0) tick) (.param "k")]
/-- `Keep(n) = tick() > 0 and n mod 2 == 0`: one tick per predicate call. -/
private def keepAlg : Algorithm :=
  alg ["n"] [] [] [.binary .and (gt tick (.num 0)) (eq (.binary .mod n (.num 2)) (.num 0))]
/-- `Project(n) = 100 * tick() + n`. -/
private def projectAlg : Algorithm :=
  alg ["n"] [] [] [.binary .add (.binary .mul (.num 100) tick) n]
/-- `[S(1), S(2), S(3), S(4), 1 / 0].filter(Keep)`. -/
private def keptReads : KatLang.Expr :=
  dot (lst [call "S" [.num 1], call "S" [.num 2], call "S" [.num 3], call "S" [.num 4], bad]) "filter"
    (some [.resolve "Keep"])
private def stepProps : List (String × Algorithm) := [("S", readAlg), ("Keep", keepAlg), ("Project", projectAlg)]
/-- `F = [S(1), S(2), S(3), S(4), 1 / 0].filter(Keep)`, `M = F.map(Project)` and `P = M.take(1)`. -/
private def pipelineProps : List (String × Algorithm) :=
  stepProps ++ [
    ("F", alg [] [] [] [keptReads]),
    ("M", alg [] [] [] [dot (.resolve "F") "map" (some [.resolve "Project"])]),
    ("P", alg [] [] [] [dot (.resolve "M") "take" (some [.num 1])])]

#guard failsWith innermostIsDivByZero
  (value [dot (.resolve "P") "count", tick, .index (.resolve "M") [.num 1], tick,
    dot (.resolve "P") "first", tick, .index (.resolve "M") [.num 0], tick] pipelineProps)

#guard failsWith innermostIsDivByZero
  (value [dot (.resolve "P") "first", tick, dot (.resolve "P") "count", tick,
    .index (.resolve "M") [.num 1], tick, .index (.resolve "M") [.num 0], tick] pipelineProps)

/-- One target of `a, b = M.take(2)` as the front end elaborates it: the target's property calls the shared
    unpacking receiver over the hoisted right-hand side. -/
private def pairTarget (name : String) : Algorithm :=
  alg [] [] [] [.call
    (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] []
      [.param name]))
    [.resolve "sharedRhs"]]

#guard failsWith innermostIsDivByZero
  (value [.resolve "b", tick, .index (.resolve "M") [.num 0], tick, .resolve "a", tick]
    (pipelineProps ++ [
      ("sharedRhs", alg [] [] [] [dot (.resolve "M") "take" (some [.num 2])]),
      ("a", pairTarget "a"), ("b", pairTarget "b")]))

#guard failsWith innermostIsDivByZero
  (value [dot (call "Make" []) "first", tick, dot (call "Make" []) "first", tick]
    (stepProps ++ [("Make", alg [] [] [] [dot keptReads "map" (some [.resolve "Project"])])]))

/-! ## The callback owns its error frame -/
#guard match value [call "count" [call "filter" [lst [.num 1, .num 2], block "x" (.param "x")]]] with
  | .error (.withContext "while evaluating call to count" (.withContext "while evaluating call to filter"
      (.typeMismatch "filter predicate result must be a Boolean value (true or false), but was numeric value 1"))) =>
    true
  | _ => false
#guard match value [dot (dot (lst [.num 1, .num 2]) "map" (some [block "x" (.binary .div (.param "x") (.num 0))])) "first"] with
  | .error (.withContext _ (.withContext _ (.withContext step .divByZero))) => step.startsWith "while evaluating map transform"
  | _ => false

#guard gives (value [dot (lst [.num 1, .num 2, .num 3]) "count"]) (.atom 3)
#guard failsWith innermostIsDivByZero (value [dot (dot (lst [.num 1, .num 2, .num 3]) "map" (some [block "x" (.binary .div (.param "x") (.num 0))]))
  "count"])
#guard gives (value [dot (dot (lst [.num 1, .num 2, .num 3]) "filter" (some [block "x" (gt (.param "x") (.num 1))]))
  "count"]) (.atom 2)

private def mappedScan : KatLang.Expr :=
  dot (dot (lst [.num 1, .num 2, .num 3]) "filter" (some [block "x" (gt (.param "x") (.num 1))]))
    "map" (some [block "x" (.binary .add (.param "x") (.num 1))])
#guard gives (value [dot mappedScan "count"]) (.atom 2)
#guard gives (value [mappedScan]) (atoms [3, 4])

private def nestAlg : Algorithm :=
  alg ["n"] [] [] [call "if" [eq n (.num 0), lst [.num 7], lst [call "Nest" [.binary .sub n (.num 1)]]]]
#guard gives (value [call "atoms" [call "Nest" [.num 100]]] [("Nest", nestAlg)]) (atoms [7])
#guard gives (value [call "atoms" [call "Nest" [.num 200]]] [("Nest", nestAlg)]) (atoms [7])

/-- The run's core VALUE read at a fixed fuel. Exhaustion describes this approximation. -/
private def fuelValue (fuel : Nat) (rows : List KatLang.Expr) (props : List (String × Algorithm)) :
    EvalOutcome Result :=
  let e := (KatLang.identifyPropertyExpr (program props rows)).run' 0
  match (KatLang.evalFuel fuel (.evalRunValue e { callStack := [KatLang.preludeAlg] } [])).runState
      KatLang.EvalState.empty with
  | (r, _) => r

private def fAlg : Algorithm := alg ["x"] [] [] [dot (lst [.param "x"]) "map" (some [.resolve "F"])]

/-- An unbounded recursive mapper never finishes its first stage. -/
def recursiveMapWholeReadAt (fuel : Nat) : EvalOutcome Result :=
  fuelValue fuel [call "F" [.num 1]] [("F", fAlg)]

#guard [50, 200, 1000].all fun fuel =>
  match recursiveMapWholeReadAt fuel with
  | .incomplete => true
  | _ => false
private def doesNotFinish (rows : List KatLang.Expr) (props : List (String × Algorithm)) : Bool :=
  [50, 200, 1000].all fun fuel =>
    match fuelValue fuel rows props with
    | .incomplete => true
    | _ => false

#guard doesNotFinish [dot (call "F" [.num 1]) "count"] [("F", fAlg)]
#guard doesNotFinish [dot (.resolve "L") "count"] [("L", alg [] [] [] [lst [.resolve "L"]])]
#guard doesNotFinish [.index (.resolve "L") [.num 0]] [("L", alg [] [] [] [lst [.num 1, .resolve "L"]])]
#guard doesNotFinish [.index (.resolve "L") [.num 0]]
  [("L", alg [] [] [] [lst [.index (.resolve "L") [.num 0]]])]
#guard doesNotFinish [dot (.resolve "S") "count"]
  [("S", alg [] [] [] [dot (lst [.num 1]) "filter" (some [block "n" (gt (dot (.resolve "S") "count") (.num 0))])])]


end LazyCollections

end KatLangTests
