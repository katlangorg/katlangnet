import KatLang
import CoreTests.HostParentDifferential

/-!
# An exported calculation inherits nothing from its reader (owner decision of 2026-12-12, option B with B1 (ii))

Exposure is static: it decides who may read a member and how long its value lives. An exported calculation — a
property-style read's calculation, a re-entrant calculation, a qualifying zero-supply invocation and the row of an
exported runtime alias's binding cell — inherits no need cell, no value and no binding context from its reader
(`EvalCtx.enterExportedCalculation`), and no retained binding's reuse is judged. These guards are the decision's new
pins in Lean; the C# routes give the same observations:

- D2 (`NestedLocalProperty` of the owner-establishment witnesses) is `(2, 2)` in both row orders;
- the Option K case and its two probes (`P` read from outside every call, and demanded inside the other invocation
  `F(2)`) give the same value, `1`;
- the run-scoped reader with `F.P` forced exported is `UnknownName(y)` in both row orders: `F.P`'s calculation starts
  in no call of `F`;
- an exported host property `P = x` that reads a name no level binds, read by `G(7)` and `G(9)`, is `UnknownName(x)`
  in both row orders: its calculation has no tiers of its reader;
- a host tree with a false `Exported` flag, `F(y) = { P = y * 10 ⏎ P }` with `P` flagged exported, gives `(10, 20)`
  inside its owner's calls and `UnknownName(y)` read from outside every call.

Every program below is `LeanAstEncoder`'s encoding of the tree the C# routes run, pinned with its observation by
`DetachedExportedEvaluationTests.LeanWitness_IsTheSameTree_WithTheSameObservation`
(dotnet/tests/KatLang.Tests/DetachedExportedEvaluationTests.cs).
-/

namespace ExportedCalculationGuards
open KatLang
open HostParentDifferential (obs errorObs)

/-! ## D2 (`NestedLocalProperty`): `(2, 2)` in both row orders -/
def d2MemberFirst : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "X" (alg [] [] [] [(.call (.resolve "B") [.num 0])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.dotCall (.resolve "X") "Algorithm" (some [.num 0]))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 1))])) with requiredOwnerDepths := some [("y", some 1)] }, { (privateLocalProp "Get" (.localCapturedAncestorParams ["y"]) (alg ["j"] [] [] [(.binary .add (.resolve "Q") (.param "j"))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Get") [.num 0])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", .num 7])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.dotCall (.resolve "X") "Algorithm" (some [.num 0])), (.call (.resolve "B") [.num 1])]))
#guard obs d2MemberFirst == "ok raw=S[2, 2] n=2"

def d2CallFirst : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "X" (alg [] [] [] [(.call (.resolve "B") [.num 0])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.dotCall (.resolve "X") "Algorithm" (some [.num 0]))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 1))])) with requiredOwnerDepths := some [("y", some 1)] }, { (privateLocalProp "Get" (.localCapturedAncestorParams ["y"]) (alg ["j"] [] [] [(.binary .add (.resolve "Q") (.param "j"))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Get") [.num 0])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", .num 7])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 1]), (.dotCall (.resolve "X") "Algorithm" (some [.num 0]))]))
#guard obs d2CallFirst == "ok raw=S[2, 2] n=2"

/-! ## The Option K case and its two probes: `1` each -/
def optionKCase : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 0]) (.num 0))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), .param "y", .resolve "P"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 1])]))
#guard obs optionKCase == "ok raw=1 n=1"

def optionKOutside : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 0]) (.num 0))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), .param "y", .resolve "P"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.dotCall (.resolve "F") "P" none)]))
#guard obs optionKOutside == "ok raw=1 n=1"

def optionKOtherInvocation : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "C" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 2]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 0]) (.num 0))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), .param "y", .resolve "P"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "C") [.num 1])]))
#guard obs optionKOtherInvocation == "ok raw=1 n=1"

/-! ## The run-scoped reader with `F.P` forced exported: `UnknownName(y)` in both row orders -/
def runScopedReaderOneTwo : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (alg [] [] [] [(.binary .add (.dotCall (.resolve "F") "P" none) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "B"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs runScopedReaderOneTwo == "err unknownName"
#guard errorObs runScopedReaderOneTwo == .matched (some { kind := "unknownName", names := ["y"], counts := [] })

def runScopedReaderTwoOne : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (alg [] [] [] [(.binary .add (.dotCall (.resolve "F") "P" none) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "B"])] [(.call (.resolve "F") [.num 2]), (.call (.resolve "F") [.num 1])]))
#guard obs runScopedReaderTwoOne == "err unknownName"
#guard errorObs runScopedReaderTwoOne == .matched (some { kind := "unknownName", names := ["y"], counts := [] })

/-! ## An exported host property reading a name no level binds: `UnknownName(x)` in both row orders -/
def freeNameSevenNine : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.param "x"]), publicProp "G" (alg ["x"] [] [] [.resolve "P"]), publicProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), publicProp "Ignore" (alg ["z"] [] [] [.num 42])] [(.call (.resolve "G") [.num 7]), (.call (.resolve "G") [.num 9])]))
#guard obs freeNameSevenNine == "err unknownName"
#guard errorObs freeNameSevenNine == .matched (some { kind := "unknownName", names := ["x"], counts := [] })

def freeNameNineSeven : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.param "x"]), publicProp "G" (alg ["x"] [] [] [.resolve "P"]), publicProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), publicProp "Ignore" (alg ["z"] [] [] [.num 42])] [(.call (.resolve "G") [.num 9]), (.call (.resolve "G") [.num 7])]))
#guard obs freeNameNineSeven == "err unknownName"
#guard errorObs freeNameNineSeven == .matched (some { kind := "unknownName", names := ["x"], counts := [] })

/-! ## A host tree with a false `Exported` flag: its value inside the owner, a refusal outside -/
def falseFlagInside : Expr :=
  (.algorithmExpr (alg [] [] [publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] [.resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs falseFlagInside == "ok raw=S[10, 20] n=2"

def falseFlagOutside : Expr :=
  (.algorithmExpr (alg [] [] [publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] [.resolve "P"])] [(.dotCall (.resolve "F") "P" none)]))
#guard obs falseFlagOutside == "err unknownName"
#guard errorObs falseFlagOutside == .matched (some { kind := "unknownName", names := ["y"], counts := [] })

end ExportedCalculationGuards
