import KatLang
import CoreTests.Common
import CoreTests.ExposureJudgment

/-!
# Reads that can never pass (owner decision of 2026-12-09, Option B)

`KatLang.neverPassingReads` (`lean/KatLang.lean`, § Reads that can never pass) finds every read of
elaborated source that can never pass its owner's access check where it is written: a member that a
written static path selects (from a declaration reached directly, through transparent references or
through the member an `open` provides) and that requires a parameter or clause binder of an owner whose
activation can never be on the lexical chain of the read; and, since the owner decision of 2026-12-11
(question 1 (a)), a step whose receiver, a clause family, declares the member only inside its branches
(`NeverPassingReason.branchOnly`). A program with such a read is refused before it runs, with
`LocalOnlyProperty` at the read (C#: `NeverPassingReadValidator`). These guards state, for the
decision's examples and the further check sites, the reads EXPLICITLY — each as the selected member, why it
can never pass (the owner of its requirement and the parameter, or the branch-only step), and the kind of
site — and for the controls, none. Laziness still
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
open KatLang.NavigationSourceDomain (NeverPassingSite NeverPassingReason)
open ExposureJudgmentGuards (csharpPrelude atomOf)

/-- A program's never-passing reads as (member, reason, site), judged over the C# prelude; `none` when the exposure
    derivation is incomplete. -/
def reads (program : Expr) : Option (List (Ident × NeverPassingReason × NeverPassingSite)) :=
  (neverPassingReads program csharpPrelude).map (·.map fun r => (r.member, r.reason, r.site))

/-- A read refused on a requirement: the member, the requirement's owner and parameter, and the site. -/
def needs (member : Ident) (owner : Option Ident) (parameter : Ident) (site : NeverPassingSite) :
    Ident × NeverPassingReason × NeverPassingSite :=
  (member, .requirement owner parameter, site)

/-- A branch-only step: the member a clause family declares only inside its branches, read at a path. -/
def branchOnly (member : Ident) : Ident × NeverPassingReason × NeverPassingSite :=
  (member, .branchOnly, .path)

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

#guard reads staticReceiver == some [needs "F" (some "G") "x" .path]
#guard reads untakenBranch == some [needs "F" (some "G") "x" .path]
#guard reads aliasRow == some [needs "F" (some "G") "x" .path]
#guard reads unusedProperty == some [needs "F" (some "G") "x" .path]
#guard reads throughReference == some [needs "F" (some "G") "x" .path]
#guard reads loopSetup == some [needs "F" (some "G") "x" .path]
#guard reads algorithmMemberStep == some [needs "Algorithm" (some "G") "x" .path]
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

#guard reads memberBody == some [needs "A" (some "F") "y" .path]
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

#guard reads argument == some [needs "F" (some "G") "x" .path]
#guard reads deconstructionSource == some [needs "F" (some "G") "x" .path]
#guard reads referenceChain == some [needs "F" (some "G") "x" .path]
#guard reads openTargetStep == some [needs "Sub" (some "G") "x" .openTarget]
#guard reads openedName == some [needs "R" (some "F") "y" .openedName]
#guard reads shadowedOwner == some [needs "X" (some "Mid") "n" .path]
#guard atomOf (runResult shadowedOwner) == some 10

/-! ## Owners past a nearer binder

A requirement names its owner by its POSITION, the number of levels from the member's declaring level, never by
its name. In `ownerPastNearerBinder` the member `K` of `Mid(n)` reads `A`, and `A` reads `Outer`'s `n`: `K`
requires `Outer`'s `n` at depth 1, although `Mid`'s own `n`, nearer, has the same name. `Outer.Mid.K` written at
the root is refused naming `Outer`. The same shape under a clause body, where the clause's binder `n` is on the
read's chain (`ownerPastNearerBinderInClause`), and in a hoisted deconstruction source, whose storage level is a
level of its own between a block written there and the source's owner (`ownerPastNearerBinderInHoistedSource`,
the owner `Box`), is refused the same way. Each is a program the evaluator alone runs: the read is never taken.
The controls read the same member where the owner its position names is on the chain: inside `Outer`
(`ownerPastNearerBinderInsideOwner`); inside the clause whose binder `A` reads, which `K` requires at depth 2,
past the clause body's level to its binder level (`ownerPastNearerBinderIsClauseBinder`); and in a hoisted source
of the owner `A` reads, which `K` requires at depth 3, past the block and the source's storage level
(`ownerPastNearerBinderIsHoistedOwner`). -/

def ownerPastNearerBinder : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["n"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 0)] }, privateProp "Mid" (alg ["n"] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.resolve "A"))) with requiredOwnerDepths := some [("n", some 1)] }] [.num 0])] [.num 0])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.resolve "Outer") "Mid" none) "K" none), .num 1])])
def ownerPastNearerBinderInClause : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [privateProp "Outer" (alg ["n"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 0)] }, privateProp "Mid" (alg ["n"] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.resolve "A"))) with requiredOwnerDepths := some [("n", some 1)] }] [.num 0])] [.num 0])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.resolve "Outer") "Mid" none) "K" none), .num 1])])⟩])] [(.call (.resolve "F") [.num 1])])
def ownerPastNearerBinderInHoistedSource : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.dotCall (.algorithmExpr (alg [] [] [privateProp "Box" (alg ["n"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 0)] }, privateProp "Mid" (alg ["n"] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.resolve "A"))) with requiredOwnerDepths := some [("n", some 1)] }] [.num 0])] [.num 0])] [.num 0])) "Box" none) "Mid" none) "K" none), .num 1]), .num 2]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])] [.resolve "a"])
def ownerPastNearerBinderInsideOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["n"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "Mid") "K" none), .num 1])])) with requiredOwnerDepths := some [("n", some 0)] }, privateProp "Mid" (alg ["n"] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.resolve "A"))) with requiredOwnerDepths := some [("n", some 1)] }] [.num 0])] [.resolve "P"])] [(.call (.resolve "Outer") [.num 5])])
def ownerPastNearerBinderIsClauseBinder : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 1)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "Mid") "K" none), .num 1])])) with requiredOwnerDepths := some [("n", some 1)] }, privateProp "Mid" (alg ["n"] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.resolve "A"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [.resolve "P"])⟩])] [(.call (.resolve "F") [.num 1])])
def ownerPastNearerBinderIsHoistedOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["n"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.dotCall (.dotCall (.algorithmExpr (alg [] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }, privateProp "Mid" (alg ["n"] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.resolve "A"))) with requiredOwnerDepths := some [("n", some 3)] }] [.num 0])] [.num 0])) "Mid" none) "K" none), .num 2])) with requiredOwnerDepths := some [("n", some 0)] }, { (privateLocalProp "a" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("n", some 0)] }, { (privateLocalProp "b" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("n", some 0)] }] [.resolve "a"])] [(.call (.resolve "Outer") [.num 5])])

#guard reads ownerPastNearerBinder == some [needs "K" (some "Outer") "n" .path]
#guard reads ownerPastNearerBinderInClause == some [needs "K" (some "Outer") "n" .path]
#guard reads ownerPastNearerBinderInHoistedSource == some [needs "K" (some "Box") "n" .path]
#guard reads ownerPastNearerBinderInsideOwner == some []
#guard reads ownerPastNearerBinderIsClauseBinder == some []
#guard reads ownerPastNearerBinderIsHoistedOwner == some []
-- The evaluator alone: no refused read runs, and each control's read passes where it is made.
#guard atomOf (runResult ownerPastNearerBinder) == some 1
#guard atomOf (runResult ownerPastNearerBinderInClause) == some 1
#guard atomOf (runResult ownerPastNearerBinderInHoistedSource) == some 1
#guard atomOf (runResult ownerPastNearerBinderInsideOwner) == some 1
#guard atomOf (runResult ownerPastNearerBinderIsClauseBinder) == some 1
#guard atomOf (runResult ownerPastNearerBinderIsHoistedOwner) == some 5

/-! The two shadowing sites in isolation. Each read is taken. In the clause, the active binder belongs to `F`; in the hoisted source, the active parameter belongs to `F`. Both reads need a call of `M`. -/

def shadowInClause : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [privateProp "M" (alg ["n"] [] [{ (privateLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 0)] }] [.num 0])] [(.dotCall (.resolve "M") "K" none)])⟩])] [(.call (.resolve "F") [.num 1])])
#guard reads shadowInClause == some [needs "K" (some "M") "n" .path]
#guard refusedMember (runResult shadowInClause) == some "K"

def shadowInHoistedSource : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["n"] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.dotCall (.algorithmExpr (alg [] [] [privateProp "M" (alg ["n"] [] [{ (privateLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 0)] }] [.num 0])] [.num 0])) "M" none) "K" none), .num 2]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])] [.resolve "a"])] [(.call (.resolve "F") [.num 1])])
#guard reads shadowInHoistedSource == some [needs "K" (some "M") "n" .path]
#guard refusedMember (runResult shadowInHoistedSource) == some "K"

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

#guard reads openCrossedReference == some [needs "F" (some "G") "x" .path]
#guard reads openAtOwnerLevel == some [needs "F" (some "G") "x" .path]
#guard reads siblingClauseAlias == some [needs "F" (some "G") "x" .path]
#guard reads siblingClauseAliasRenamed == some [needs "F" (some "G") "x" .path]
#guard reads siblingClauseReads ==
  some [needs "F" (some "G") "x" .path, needs "F" (some "G") "x" .path]
#guard reads openThroughValidReference == some [needs "Sub" (some "G") "x" .openTarget]
-- The evaluator alone: each `open` written inside `G` passes its own check, and no refused row's read runs.
#guard atomOf (runResult openCrossedReference) == some 1
#guard atomOf (runResult openAtOwnerLevel) == some 1
#guard atomOf (runResult siblingClauseAlias) == some 1
#guard atomOf (runResult siblingClauseAliasRenamed) == some 1
#guard atomOf (runResult siblingClauseReads) == some 1

/-! ## Members declared only inside clause branches (owner decision of 2026-12-11, question 1 (a))

`F(0) = 0`, `F(n) = { public Box = { public K = n ⏎ 0 } ⏎ Box.K }`: `Box` is declared only by a clause of the family
`F`, and a family exposes no member, so a step that selects `Box` through `F` selects nothing wherever it is written —
the evaluator's selection refuses it (`selectDotEdge`: `localOnlyProperty … .localConditional`) before any miss route.
Each read below is refused at its step (`NeverPassingReason.branchOnly`), at the sites a requirement is judged at: an
untaken branch, a taken row (the evaluator alone refuses it with the same member when it runs), a read through a
transparent reference, an alias row, a property body, an argument, a loop setup, an `.Algorithm` member step, a
member a block declares, the member an `open` provides for the head, a hoisted deconstruction source, and a read
written inside the family's own branch, through the family. The evaluator alone gives each untaken read's value.
`clauseBinderInsideBranch` (a control below) reads `Box.K` in the body that declares `Box`, never through the family. -/

def branchMemberOutside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.resolve "F") "Box" none) "K" none), .num 3])])
def branchMemberTaken : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [(.dotCall (.dotCall (.resolve "F") "Box" none) "K" none)])
def branchMemberThroughReference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (.alias none [] [] (.resolve "F")), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.resolve "R") "Box" none) "K" none), .num 3])])
def branchMemberAliasRow : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.dotCall (.resolve "F") "Box" none)]), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [.num 7])
def branchMemberPropertyBody : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Q" (alg [] [] [publicProp "H" (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.resolve "F") "Box" none) "K" none), .param "k"])])] []), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [(.dotCall (.resolve "Q") "H" (some [.num 1]))])
def branchMemberArgument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩]), privateProp "H" (alg ["f"] [] [] [.num 3])] [(.call (.resolve "H") [(.dotCall (.resolve "F") "Box" none)])])
def branchMemberLoopSetup : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [(.dotCall (.dotCall (.resolve "F") "Box" none) "repeat" (some [.num 0]))])
def branchMemberAlgorithmStep : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 1)] }] [.num 0])⟩])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "F") "Algorithm" none), .num 3])])
def branchMemberOfABlock : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg [] [] [publicProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [{ (publicLocalProp "Box" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 1)] }] [.num 0])⟩])] [])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.dotCall (.resolve "Outer") "F" none) "Box" none), .num 3])])
def branchMemberOpenedHead : Expr :=
  .algorithmExpr (alg [] [.resolve "L"] [privateProp "L" (alg [] [] [publicProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [{ (publicLocalProp "Box" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 1)] }] [.num 0])⟩])] [])] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "F") "Box" none), .num 3])])
def branchMemberDeconstructionSource : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.dotCall (.resolve "F") "Box" none) "K" none), .num 2]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩])] [.num 7])
def branchMemberInsideItsBranch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.resolve "Box") "K" none), (.dotCall (.dotCall (.resolve "F") "Box" none) "K" none)])])⟩])] [(.call (.resolve "F") [.num 1])])

#guard reads branchMemberOutside == some [branchOnly "Box"]
#guard reads branchMemberTaken == some [branchOnly "Box"]
#guard reads branchMemberThroughReference == some [branchOnly "Box"]
#guard reads branchMemberAliasRow == some [branchOnly "Box"]
#guard reads branchMemberPropertyBody == some [branchOnly "Box"]
#guard reads branchMemberArgument == some [branchOnly "Box"]
#guard reads branchMemberLoopSetup == some [branchOnly "Box"]
#guard reads branchMemberAlgorithmStep == some [branchOnly "Algorithm"]
#guard reads branchMemberOfABlock == some [branchOnly "Box"]
#guard reads branchMemberOpenedHead == some [branchOnly "Box"]
#guard reads branchMemberDeconstructionSource == some [branchOnly "Box"]
#guard reads branchMemberInsideItsBranch == some [branchOnly "Box"]
-- The evaluator alone: a taken read fails at the same member when it runs; every other read never runs.
#guard atomOf (runResult branchMemberOutside) == some 3
#guard refusedMember (runResult branchMemberTaken) == some "Box"
#guard refusedMember (runResult branchMemberLoopSetup) == some "Box"
#guard atomOf (runResult branchMemberThroughReference) == some 3
#guard atomOf (runResult branchMemberAliasRow) == some 7
#guard atomOf (runResult branchMemberPropertyBody) == some 1
#guard atomOf (runResult branchMemberArgument) == some 3
#guard atomOf (runResult branchMemberAlgorithmStep) == some 3
#guard atomOf (runResult branchMemberOfABlock) == some 3
#guard atomOf (runResult branchMemberOpenedHead) == some 3
#guard atomOf (runResult branchMemberDeconstructionSource) == some 7
#guard atomOf (runResult branchMemberInsideItsBranch) == some 1

/-! ## Controls: nothing to refuse

A member that requires nothing (`H.K(3)` gives `6`); the same reads written inside their owners (`G.F(1)`
in `G`'s body, `open G.Sub` in a block inside `G`, the opened name `R` in `F`'s body); a run-time receiver
(`Use(y) = y.F(1)`, `Use(G)`, and `Use(f) = f.Box.K`, `Use(F)` for a member declared only inside clause branches),
which the evaluator refuses when the read runs; a member that requires a clause binder, read inside the clause
(`Box.K` in the body that declares `Box`, not through the family); and an alias row written inside its owner and
opened there (`A = G.F` and `open A`, both in `G`'s body), each judged where it is written, inside `G`. -/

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
def aliasRowInsideOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["x"]) (.alias none [] [] ((.dotCall (.resolve "G") "F" none)))) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "B" (.localCapturedAncestorParams ["x"]) (.alias none [.resolve "A"] [] (.resolve "Q") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "B"])] [(.call (.resolve "G") [.num 5])])
def branchMemberRuntimeReceiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "K" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 2)] }] [.num 0])] [(.dotCall (.resolve "Box") "K" none)])⟩]), privateProp "Use" (alg ["f"] [] [] [(.dotCall (.dotCall (.param "f") "Box" none) "K" none)])] [(.call (.resolve "Use") [.resolve "F"])])

#guard reads memberWithoutParameter == some []
#guard reads readInsideOwner == some []
#guard reads openTargetStepInsideOwner == some []
#guard reads openedNameInsideOwner == some []
#guard reads runtimeReceiver == some []
#guard reads clauseBinderInsideBranch == some []
#guard reads aliasRowInsideOwner == some []
#guard reads branchMemberRuntimeReceiver == some []
#guard atomOf (runResult memberWithoutParameter) == some 6
#guard atomOf (runResult readInsideOwner) == some 6
#guard atomOf (runResult openTargetStepInsideOwner) == some 1
#guard atomOf (runResult openedNameInsideOwner) == some 5
#guard refusedMember (runResult runtimeReceiver) == some "F"
#guard atomOf (runResult clauseBinderInsideBranch) == some 2
#guard atomOf (runResult aliasRowInsideOwner) == some 1
#guard refusedMember (runResult branchMemberRuntimeReceiver) == some "Box"

/-! ## Every tree carries the derived classification -/

#guard [staticReceiver, untakenBranch, aliasRow, unusedProperty, throughReference, loopSetup,
    algorithmMemberStep, memberBody, argument, deconstructionSource, referenceChain, openTargetStep,
    openedName, shadowedOwner, memberWithoutParameter, readInsideOwner, openTargetStepInsideOwner,
    openedNameInsideOwner, runtimeReceiver, clauseBinderInsideBranch, branchMemberOutside,
    aliasRowInsideOwner, openCrossedReference, openAtOwnerLevel, siblingClauseAlias,
    siblingClauseAliasRenamed, siblingClauseReads, openThroughValidReference, ownerPastNearerBinder,
    ownerPastNearerBinderInClause, ownerPastNearerBinderInHoistedSource, ownerPastNearerBinderInsideOwner,
    ownerPastNearerBinderIsClauseBinder, ownerPastNearerBinderIsHoistedOwner, shadowInClause,
    shadowInHoistedSource, branchMemberTaken, branchMemberThroughReference, branchMemberAliasRow,
    branchMemberPropertyBody, branchMemberArgument, branchMemberLoopSetup, branchMemberAlgorithmStep,
    branchMemberOfABlock, branchMemberOpenedHead, branchMemberDeconstructionSource,
    branchMemberInsideItsBranch, branchMemberRuntimeReceiver].all (exposureAgrees · csharpPrelude)

end NeverPassingReadGuards
