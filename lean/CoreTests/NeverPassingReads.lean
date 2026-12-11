import KatLang
import CoreTests.Common
import CoreTests.ExposureJudgment

/-!
# Reads that can never pass (owner decision of 2026-12-09, Option B)

`KatLang.neverPassingReads` (`lean/KatLang.lean`, § Reads that can never pass) finds every read of
elaborated source that can never pass its owner's access check where it is written: a member that a
written static path selects (from a declaration reached directly, through transparent references or
through the member an `open` provides) and that requires a parameter or clause binder of an owner whose
activation can never be on the lexical chain of the read. A program with such a read is refused before it
runs, with `LocalOnlyProperty` at the read (C#: `NeverPassingReadValidator`). These guards state, for the
decision's examples and the further check sites, the reads EXPLICITLY — each as the selected member, the
owner of its requirement, the parameter, and the kind of site — and for the controls, none. Laziness still
decides when evaluation happens; where the evaluator alone would let a refused program succeed (the read is
never evaluated), the guard runs it, which is what the decision reverses. The evaluator keeps its own
refusal for the reads it reaches: a run-time receiver is judged there only.

Every program below is the encoded elaborated tree of its source, its classification included, pinned by
`NeverPassingReadTests.LeanWitness_IsTheElaboratedSource`
(dotnet/tests/KatLang.Tests/NeverPassingReadTests.cs), which also checks that C# refuses each refused source
with the same reads, at the written spans, before any evaluation, and runs each control. Every guarded tree
carries the classification Lean derives (`exposureAgrees`), so both judgments read the same requirements.
-/

namespace NeverPassingReadGuards
open KatLang
open KatLang.NavigationSourceDomain (NeverPassingSite)
open ExposureJudgmentGuards (csharpPrelude atomOf)

/-- A program's never-passing reads as (member, owner, parameter, site), judged over the C# prelude;
    `none` when the exposure derivation is incomplete. -/
def reads (program : Expr) : Option (List (Ident × Option Ident × Ident × NeverPassingSite)) :=
  (neverPassingReads program csharpPrelude).map (·.map fun r => (r.member, r.owner, r.parameter, r.site))

/-- The member a run's innermost `LocalOnlyProperty` refusal names, whatever its receiver's display. -/
def innermostLocalOnlyMember : Error → Option Ident
  | .withContext _ inner => innermostLocalOnlyMember inner
  | .localOnlyProperty _ name _ _ => some name
  | _ => none

/-- The member a run's `LocalOnlyProperty` refusal names; `none` for a success or another error. -/
def refusedMember : Except Error Result → Option Ident
  | .error e => innermostLocalOnlyMember e
  | .ok _ => none

/-! ## The decision's examples

`G(x) = { public F(z) = z + x ⏎ 0 }`: `F` requires `G`'s `x`, and every read below is written outside
`G`'s body, so no call of `G` can be active where it is made. Each is refused, naming `F`, `G` and `x`:
a row, an untaken branch, an alias row and an unused property (all of which the evaluator alone would let
succeed: the read is never evaluated), a read through a transparent reference (`R = G`), a loop setup and
an `.Algorithm` member step. -/

def staticReceiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [(.dotCall (.resolve "G") "F" (some [.num 1]))])
def untakenBranch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [(.call (.resolve "if") [(.comparison (.num 1) [{ op := .eq, operand := (.num 0) }]), (.dotCall (.resolve "G") "F" (some [.num 1])), .num 7])])
def aliasRow : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "F" none))), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.num 7])
def unusedProperty : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Unused" (alg [] [] [] [(.dotCall (.resolve "G") "F" (some [.num 1]))]), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.num 7])
def throughReference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (.alias none [] [] (.resolve "G")), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [(.dotCall (.resolve "R") "F" (some [.num 1]))])
def loopSetup : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [(.dotCall (.dotCall (.resolve "G") "F" (some [.num 1])) "repeat" (some [.num 0]))])
def algorithmMemberStep : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [(.dotCall (.dotCall (.resolve "G") "Algorithm" (some [.num 1])) "repeat" (some [.num 0]))])

#guard reads staticReceiver == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads untakenBranch == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads aliasRow == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads unusedProperty == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads throughReference == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads loopSetup == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads algorithmMemberStep == some [("Algorithm", some "G", "x", NeverPassingSite.path)]
-- The evaluator alone: the reads it reaches fail, the others never run.
#guard refusedMember (runResult staticReceiver) == some "F"
#guard refusedMember (runResult throughReference) == some "F"
#guard atomOf (runResult untakenBranch) == some 7
#guard atomOf (runResult aliasRow) == some 7
#guard atomOf (runResult unusedProperty) == some 7

/-! ## A property body (RES-08 option C)

`F(y) = { A = y + 1 ⏎ public H(k) = Box.R + k ⏎ H(1) }`, `Box = { public R = if(false, F.A, 0) }`,
`F.H(1)`: the body of `Box.R` reads `F.A`, which requires `F`'s `y`, and `Box` is outside `F`. The body is
checked where it is written, so the program is refused although the evaluator alone gives `1` (the branch
holding the read never runs). -/

def memberBody : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "R" (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "F") "A" none), .num 0])])] []), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 1))])) with requiredOwnerDepths := some [("y", some 0)] }, publicProp "H" (alg ["k"] [] [] [(.binary .add (.dotCall (.resolve "Box") "R" none) (.param "k"))])] [(.call (.resolve "H") [.num 1])])] [(.dotCall (.resolve "F") "H" (some [.num 1]))])

#guard reads memberBody == some [("A", some "F", "y", NeverPassingSite.path)]
#guard atomOf (runResult memberBody) == some 1

/-! ## Further sites

An argument (`H(G.F)`), a hoisted deconstruction source (`a, b = G.F(1), 2`), a chain of transparent
references (`R = G ⏎ S = R ⏎ … S.F(1) …`), an `open` target's step (`open G.Sub` written outside `G`,
RES-08 (b), checked at the level that writes the `open`) and a name an `open` provides (`open F.Box`, then
`R` written alone outside `F`, RES-08 (c), checked where the name is written). In `shadowedOwner` the
owner of `X` is `Mid`, whose `n` shadows `Outer`'s: `P` is written inside `Outer`, so `Outer`'s `n` is on
its chain, but `Mid`'s never is; the judgment follows owner positions, not names. -/

def argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "H" (alg ["f"] [] [] [.num 3])] [(.call (.resolve "H") [(.dotCall (.resolve "G") "F" none)])])
def deconstructionSource : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "G") "F" (some [.num 1])), .num 2]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.num 7])
def referenceChain : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (.alias none [] [] (.resolve "G")), privateProp "S" (.alias none [] [] (.resolve "R")), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "S") "F" (some [.num 1])), .num 3])])
def openTargetStep : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (alg [] [(.dotCall (.resolve "G") "Sub" none)] [] [.num 5]), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.resolve "B"])
def openedName : Expr :=
  .algorithmExpr (alg [] [(.dotCall (.resolve "F") "Box" none)] [privateProp "F" (alg ["y"] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0])] [.num 0])] [(.call (.resolve "if") [.boolLiteral false, .resolve "R", .num 3])])
def shadowedOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["n"] [] [privateProp "P" (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "Mid") "X" none), .num 10])]), privateProp "Read" (.alias none [] [] ((.dotCall (.resolve "Outer") "P" none))), privateProp "Mid" (alg ["n"] [] [{ (publicLocalProp "X" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 0)] }] [.num 0])] [.resolve "Read"])] [(.call (.resolve "Outer") [.num 5])])

#guard reads argument == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads deconstructionSource == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads referenceChain == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads openTargetStep == some [("Sub", some "G", "x", NeverPassingSite.openTarget)]
#guard reads openedName == some [("R", some "F", "y", NeverPassingSite.openedName)]
#guard reads shadowedOwner == some [("X", some "Mid", "n", NeverPassingSite.path)]
#guard atomOf (runResult shadowedOwner) == some 10

/-! ## Alias rows, judged where they are written (owner decision of 2026-12-10)

A transparent reference's own row is a written path like any other: `A = G.F` written where no call of `G`
can be active is refused at the row, whatever reads `A` — here an `open A` written inside `G`, in a block of
its body (`openCrossedReference`) or at `G`'s own level, opening a private member (`openAtOwnerLevel`) —,
which passes its own check there. The walk of an `open` through a reference is judged
where the `open` is written, independently, and neither judgment rescues the other; the evaluator's check
sites do not change: run on the tree, each `open` checks the reference's target inside `G` and passes. A
verdict depends only on the read and its lexical chain: in `siblingClauseAlias` the row `A = G.F` of
`H(0)`'s body is refused although `H(n)`'s body declares and opens another `A` (`B` in
`siblingClauseAliasRenamed`, with the same read), and in `siblingClauseReads` the same read written in both
sibling bodies is two reads. Sibling clause bodies share the key `readsBranches` gives them
(`key ++ ["#"]`, as `collectBranches` keys them); no read is compared or merged by it. In
`openThroughValidReference` an `open R.Sub` written outside `G`, through a reference whose own row `R = G`
is valid, is refused at the `open` (RES-08 (b)). -/

def openCrossedReference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "F" none))), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "B" (.localCapturedAncestorParams ["x"]) (.alias none [.resolve "A"] [] (.resolve "Q") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "B"])] [(.call (.resolve "G") [.num 5])])
def openAtOwnerLevel : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "F" none))), privateProp "G" (alg ["x"] [.resolve "A"] [{ (privateLocalProp "F" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "Q"])] [(.call (.resolve "G") [.num 5])])
def siblingClauseAlias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] []), privateProp "G" (alg ["x"] [] [{ (privateLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "H" (.conditional none [] [⟨.litInt 0, (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "F" none)))] [.num 0])⟩, ⟨.bind "n", (alg [] [.resolve "A"] [privateProp "A" (.alias none [] [] (.resolve "L"))] [.resolve "Q"])⟩])] [(.call (.resolve "H") [.num 1])])
def siblingClauseAliasRenamed : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] []), privateProp "G" (alg ["x"] [] [{ (privateLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "H" (.conditional none [] [⟨.litInt 0, (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "F" none)))] [.num 0])⟩, ⟨.bind "n", (alg [] [.resolve "B"] [privateProp "B" (.alias none [] [] (.resolve "L"))] [.resolve "Q"])⟩])] [(.call (.resolve "H") [.num 1])])
def siblingClauseReads : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "H" (.conditional none [] [⟨.litInt 0, (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "F" none)))] [.num 0])⟩, ⟨.bind "n", (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "F" none)))] [.param "n"])⟩])] [(.call (.resolve "H") [.num 1])])
def openThroughValidReference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (.alias none [] [] (.resolve "G")), privateProp "B" (alg [] [(.dotCall (.resolve "R") "Sub" none)] [] [.num 5]), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.resolve "B"])

#guard reads openCrossedReference == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads openAtOwnerLevel == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads siblingClauseAlias == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads siblingClauseAliasRenamed == some [("F", some "G", "x", NeverPassingSite.path)]
#guard reads siblingClauseReads ==
  some [("F", some "G", "x", NeverPassingSite.path), ("F", some "G", "x", NeverPassingSite.path)]
#guard reads openThroughValidReference == some [("Sub", some "G", "x", NeverPassingSite.openTarget)]
-- The evaluator alone: each `open` written inside `G` passes its own check, and no refused row's read runs.
#guard atomOf (runResult openCrossedReference) == some 1
#guard atomOf (runResult openAtOwnerLevel) == some 1
#guard atomOf (runResult siblingClauseAlias) == some 1
#guard atomOf (runResult siblingClauseAliasRenamed) == some 1
#guard atomOf (runResult siblingClauseReads) == some 1

/-! ## Controls: nothing to refuse

A member that requires nothing (`H.K(3)` gives `6`); the same reads written inside their owners (`G.F(1)`
in `G`'s body, `open G.Sub` in a block inside `G`, the opened name `R` in `F`'s body); a run-time receiver
(`Use(y) = y.F(1)`, `Use(G)`), which the evaluator refuses when the read runs; a member that requires a
clause binder, read inside the clause; a branch-only member read from outside (`F.Box.K`, where `Box` is
declared only by a clause of the family `F`: static selection does not enter clauses, and the read is the
evaluator's); and an alias row written inside its owner and opened there (`A = G.F` and `open A`, both in
`G`'s body), each judged where it is written, inside `G`. -/

def memberWithoutParameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "H" (alg ["x"] [] [publicProp "K" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 2))])] [.num 0])] [(.dotCall (.resolve "H") "K" (some [.num 3]))])
def readInsideOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.dotCall (.resolve "G") "F" (some [.num 1]))])] [(.call (.resolve "G") [.num 5])])
def openTargetStepInsideOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "B" (.localCapturedAncestorParams ["x"]) (.alias none [(.dotCall (.resolve "G") "Sub" none)] [] (.resolve "Q") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "B"])] [(.call (.resolve "G") [.num 5])])
def openedNameInsideOwner : Expr :=
  .algorithmExpr (alg [] [(.dotCall (.resolve "F") "Box" none)] [privateProp "F" (alg ["y"] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0])] [(.binary .add (.resolve "R") (.num 1))])] [(.call (.resolve "F") [.num 4])])
def runtimeReceiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.dotCall (.param "y") "F" (some [.num 1]))])] [(.call (.resolve "Use") [.resolve "G"])])
def clauseBinderInsideBranch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [(.call (.resolve "F") [.num 2])])
def branchMemberOutside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.resolve "F") "Box" none) "K" none), .num 3])])
def aliasRowInsideOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["x"]) (.alias none [] [] ((.dotCall (.resolve "G") "F" none)))) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "B" (.localCapturedAncestorParams ["x"]) (.alias none [.resolve "A"] [] (.resolve "Q") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "B"])] [(.call (.resolve "G") [.num 5])])

#guard reads memberWithoutParameter == some []
#guard reads readInsideOwner == some []
#guard reads openTargetStepInsideOwner == some []
#guard reads openedNameInsideOwner == some []
#guard reads runtimeReceiver == some []
#guard reads clauseBinderInsideBranch == some []
#guard reads branchMemberOutside == some []
#guard reads aliasRowInsideOwner == some []
#guard atomOf (runResult memberWithoutParameter) == some 6
#guard atomOf (runResult readInsideOwner) == some 6
#guard atomOf (runResult openTargetStepInsideOwner) == some 1
#guard atomOf (runResult openedNameInsideOwner) == some 5
#guard refusedMember (runResult runtimeReceiver) == some "F"
#guard atomOf (runResult clauseBinderInsideBranch) == some 2
#guard atomOf (runResult branchMemberOutside) == some 3
#guard atomOf (runResult aliasRowInsideOwner) == some 1

/-! ## Every tree carries the derived classification -/

#guard [staticReceiver, untakenBranch, aliasRow, unusedProperty, throughReference, loopSetup,
    algorithmMemberStep, memberBody, argument, deconstructionSource, referenceChain, openTargetStep,
    openedName, shadowedOwner, memberWithoutParameter, readInsideOwner, openTargetStepInsideOwner,
    openedNameInsideOwner, runtimeReceiver, clauseBinderInsideBranch, branchMemberOutside,
    aliasRowInsideOwner, openCrossedReference, openAtOwnerLevel, siblingClauseAlias,
    siblingClauseAliasRenamed, siblingClauseReads, openThroughValidReference].all (exposureAgrees · csharpPrelude)

end NeverPassingReadGuards
