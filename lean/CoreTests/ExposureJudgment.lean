import KatLang
import CoreTests.Common

/-!
# The exposure judgment (Q-59)

`KatLang.deriveExposure` (`lean/KatLang.lean`, § The exposure judgment) derives, for elaborated
source, exactly which enclosing parameter or clause-binder bindings each declared member requires,
each by name and owner depth (owner decision Q-59, 2026-12-01). These guards state the derived
classification of the decision's acceptance examples, of a shadowing witness, of a clause binder, of
the eager own-open charge and of dot edges that can and cannot reach their stored fallback
EXPLICITLY; require that the classification each tree carries — the one
the C# front end published — is the derived one (`exposureAgrees`); run each program; and check the
comparison's controls: the derivation reads none of the metadata a tree carries, erased or changed,
and the comparison detects a missing capture, a spurious capture and a right name paired with the
wrong owner, which a comparison by names alone would pass. Declaration order and an unrelated reader
change no derived classification.

Every program below is the encoded elaborated tree of its source, pinned by
`ExposureJudgmentTests.LeanWitness_IsTheActualElaboratedSource`
(dotnet/tests/KatLang.Tests/ExposureJudgmentTests.cs), which also checks C#'s classification and
public outcome of each source; the deliberately changed trees are written here by hand, each next to
the tree it changes. Members are compared in traversal order. The display path uses property names and `#` for
anonymous levels and clauses, so different occurrences can have the same display path.

Since the never-passing read (owner decision of 2026-12-09, Option B) a program whose written read can never pass its
owner's check is refused before it runs (`neverPassingReads`). The witnesses read OUTSIDE their owners are such
programs: their guards below state the refusal, while `runResult` still evaluates their trees — the evaluation a
host-built tree keeps, with its run-time check — and every classification guard is unchanged.
-/

namespace ExposureJudgmentGuards
open KatLang
open KatLangTests (innermostIsLocalOnlyProperty)

/-- An exported member. -/
def exported (path : List String) : MemberExposure :=
  { path := path, exposure := .exported, owners := none }

/-- A local-only member that requires exactly `owners`, each a name and the depth of the level that
    binds it, counted from the member's declaring level. -/
def requires (path : List String) (owners : List (Ident × Nat)) : MemberExposure :=
  { path := path
    exposure := .localCapturedAncestorParams (NavigationSourceDomain.normalizeIdents (owners.map (·.1)))
    owners := some (owners.map fun owner => (owner.1, some owner.2)) }

/-- What a comparison by names alone would see of a member: its path and its exposure verdict with
    the required NAMES, without the owners. -/
def namesOnly (members : List MemberExposure) : List (List String × PropExposure) :=
  members.map fun member => (member.path, member.exposure)

/-- A run's atom, if it produced exactly one. -/
def atomOf : EvalOutcome Result → Option Int
  | .ok (.atom n) => some n
  | _ => none

/-- Whether a run fails with `LocalOnlyProperty` naming `member` of `owner`, which requires `names`. -/
def refuses (owner member : String) (names : List String) : EvalOutcome Result → Bool
  | .error e => innermostIsLocalOnlyProperty owner member (.localCapturedAncestorParams names) e
  | _ => false

/-! ## A genuine capture in an unchosen branch

`Outer(p) = { public B = if(false, p + 1, 5) ⏎ B }`: `B` requires exactly `Outer`'s `p`. The literal
`false` decides which branch runs, not what `B` requires. The structural read `Outer.B` selects `B`
and is refused naming it; inside the owning call the branch that runs gives `5`. -/

def untakenBranchOutside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.binary .add (.param "p") (.num 1)), .num 5])])) with requiredOwnerDepths := some [("p", some 0)] }] [.resolve "B"])] [(.dotCall (.resolve "Outer") "B" none)])
def untakenBranchInside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.binary .add (.param "p") (.num 1)), .num 5])])) with requiredOwnerDepths := some [("p", some 0)] }] [.resolve "B"])] [(.call (.resolve "Outer") [.num 10])])

#guard derivedExposures untakenBranchOutside == some [requires ["#", "Outer", "B"] [("p", 0)], exported ["#", "Outer"]]
#guard exposureAgrees untakenBranchOutside
#guard exposureAgrees untakenBranchInside
#guard refuses "Outer" "B" ["p"] (runResult untakenBranchOutside)
#guard atomOf (runResult untakenBranchInside) == some 5
#guard (neverPassingReads untakenBranchOutside).map (·.map (·.member)) == some ["B"]
#guard neverPassingFree untakenBranchInside

/-! ## A dependency inherited through a sibling

`Quote(amount)` with `Fee = 2`, `Net = amount + Fee` and `Gross = Net + Fee`: `Fee` is exported, and
`Net` and `Gross` each require exactly `Quote`'s `amount`, although `Gross` names only siblings.
`Quote.Fee` is `2` and `Quote(10)` is `14`; `Quote.Gross` is refused naming `Gross`. Visibility and
exposure are separate decisions: all three members are public or private alike to the judgment. -/

def siblingRows : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Quote" (alg ["amount"] [] [privateProp "Fee" (alg [] [] [] [.num 2]), { (publicLocalProp "Net" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.param "amount") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }, { (publicLocalProp "Gross" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.resolve "Net") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }] [.resolve "Gross"])] [(.dotCall (.resolve "Quote") "Fee" none), (.call (.resolve "Quote") [.num 10])])
def siblingOutside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Quote" (alg ["amount"] [] [privateProp "Fee" (alg [] [] [] [.num 2]), { (publicLocalProp "Net" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.param "amount") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }, { (publicLocalProp "Gross" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.resolve "Net") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }] [.resolve "Gross"])] [(.dotCall (.resolve "Quote") "Gross" none)])

#guard derivedExposures siblingRows == some
  [exported ["#", "Quote", "Fee"], requires ["#", "Quote", "Net"] [("amount", 0)],
   requires ["#", "Quote", "Gross"] [("amount", 0)], exported ["#", "Quote"]]
#guard exposureAgrees siblingRows
#guard exposureAgrees siblingOutside
#guard (match runResult siblingRows with
  | .ok (.sequenceValue [.atom 2, .atom 14]) => true
  | _ => false)
#guard refuses "Quote" "Gross" ["amount"] (runResult siblingOutside)
#guard (neverPassingReads siblingOutside).map (·.map (·.member)) == some ["Gross"]
#guard neverPassingFree siblingRows

/-! ## An access that can never succeed where it is written

`Outer(p) = { public A = p + 1 ⏎ A }` with `Box = { public Read(take) = if(take, Outer.A, 5) }`: `A`
requires exactly `Outer`'s `p`. `Read` is exported: its own parameter is supplied at its call, and
`Outer.A` written inside `Box.Read` is checked there, where no activation of `Outer` can exist — a
check that can never pass is no requirement. `Box.Read(false)` is `5`; `Box.Read(true)` is refused at
the inner access, naming `A`. -/

def neverHereFalse : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Read" (alg ["take"] [] [] [(.call (.resolve "if") [.param "take", (.dotCall (.resolve "Outer") "A" none), .num 5])])] []), privateProp "Outer" (alg ["p"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 0)] }] [.resolve "A"])] [(.dotCall (.resolve "Box") "Read" (some [.boolLiteral false]))])
def neverHereTrue : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Read" (alg ["take"] [] [] [(.call (.resolve "if") [.param "take", (.dotCall (.resolve "Outer") "A" none), .num 5])])] []), privateProp "Outer" (alg ["p"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 0)] }] [.resolve "A"])] [(.dotCall (.resolve "Box") "Read" (some [.boolLiteral true]))])

#guard derivedExposures neverHereFalse == some
  [exported ["#", "Box", "Read"], exported ["#", "Box"], requires ["#", "Outer", "A"] [("p", 0)],
   exported ["#", "Outer"]]
#guard exposureAgrees neverHereFalse
#guard exposureAgrees neverHereTrue
#guard atomOf (runResult neverHereFalse) == some 5
#guard refuses "Outer" "A" ["p"] (runResult neverHereTrue)
-- `Outer.A` is written inside `Box.Read`, where no call of `Outer` can be active: both programs are refused before
-- they run, whichever branch the call would take (formerly `Box.Read(false)` was `5`).
#guard (neverPassingReads neverHereFalse).map (·.map (·.member)) == some ["A"]
#guard (neverPassingReads neverHereTrue).map (·.map (·.member)) == some ["A"]

/-! ## Same-named parameters of different owners

`Outer(x) = { public A = x + 1 ⏎ Mid(x) = { public B = A + x ⏎ public C = A + 1 ⏎ B + C } ⏎ Mid(2) }`:
`B` requires `Mid`'s `x` (depth 0) and, through `A`, `Outer`'s `x` (depth 1); `C` requires only
`Outer`'s `x`; `Mid` requires `Outer`'s `x`. `Outer(10)` is `13 + 12`, and `Outer.Mid(2)` is refused
naming `Mid`. -/

def shadowedOwners : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["x"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "Mid" (.localCapturedAncestorParams ["x"]) (alg ["x"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0), ("x", some 1)] }, { (publicLocalProp "C" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 1))])) with requiredOwnerDepths := some [("x", some 1)] }] [(.binary .add (.resolve "B") (.resolve "C"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Mid") [.num 2])])] [(.call (.resolve "Outer") [.num 10])])
def shadowedOutside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["x"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "Mid" (.localCapturedAncestorParams ["x"]) (alg ["x"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0), ("x", some 1)] }, { (publicLocalProp "C" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 1))])) with requiredOwnerDepths := some [("x", some 1)] }] [(.binary .add (.resolve "B") (.resolve "C"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Mid") [.num 2])])] [(.dotCall (.resolve "Outer") "Mid" (some [.num 2]))])

#guard derivedExposures shadowedOwners == some
  [requires ["#", "Outer", "A"] [("x", 0)], requires ["#", "Outer", "Mid", "B"] [("x", 0), ("x", 1)],
   requires ["#", "Outer", "Mid", "C"] [("x", 1)], requires ["#", "Outer", "Mid"] [("x", 0)],
   exported ["#", "Outer"]]
#guard exposureAgrees shadowedOwners
#guard exposureAgrees shadowedOutside
#guard atomOf (runResult shadowedOwners) == some 25
#guard refuses "Outer" "Mid" ["x"] (runResult shadowedOutside)
#guard (neverPassingReads shadowedOutside).map (·.map (·.member)) == some ["Mid"]
#guard neverPassingFree shadowedOwners

/-! ### The comparison's controls on the same tree

Each tree below is `shadowedOwners` with ONE member's metadata changed by hand. The derivation is
the same for every one of them (it reads no metadata), and each disagrees with it. -/

/-- `C` claims `Mid`'s `x` (depth 0) instead of `Outer`'s (depth 1): the right name paired with the
    wrong owner, which a comparison by names alone cannot see. -/
def shadowedWrongOwner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["x"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "Mid" (.localCapturedAncestorParams ["x"]) (alg ["x"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0), ("x", some 1)] }, { (publicLocalProp "C" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.resolve "B") (.resolve "C"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Mid") [.num 2])])] [(.call (.resolve "Outer") [.num 10])])

/-- `B` loses `Outer`'s `x`: a missing capture (the names are still `[x]`). -/
def shadowedMissing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["x"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "Mid" (.localCapturedAncestorParams ["x"]) (alg ["x"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }, { (publicLocalProp "C" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 1))])) with requiredOwnerDepths := some [("x", some 1)] }] [(.binary .add (.resolve "B") (.resolve "C"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Mid") [.num 2])])] [(.call (.resolve "Outer") [.num 10])])

/-- `C` gains `Mid`'s `x`, which it never reads: a spurious capture (the names are still `[x]`). -/
def shadowedSpurious : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["x"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "Mid" (.localCapturedAncestorParams ["x"]) (alg ["x"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0), ("x", some 1)] }, { (publicLocalProp "C" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 1))])) with requiredOwnerDepths := some [("x", some 0), ("x", some 1)] }] [(.binary .add (.resolve "B") (.resolve "C"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Mid") [.num 2])])] [(.call (.resolve "Outer") [.num 10])])

/-- `A` claims `Outer`'s `x` while marked exported: a spurious capture on an exported member. -/
def shadowedExportedClaim : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["x"] [] [publicProp "A" (alg [] [] [] [(.binary .add (.param "x") (.num 1))]), { (privateLocalProp "Mid" (.localCapturedAncestorParams ["x"]) (alg ["x"] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0), ("x", some 1)] }, { (publicLocalProp "C" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 1))])) with requiredOwnerDepths := some [("x", some 1)] }] [(.binary .add (.resolve "B") (.resolve "C"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Mid") [.num 2])])] [(.call (.resolve "Outer") [.num 10])])

-- The derivation reads no metadata: erased or changed, the same answer.
#guard derivedExposures (eraseExposure shadowedOwners) == derivedExposures shadowedOwners
#guard derivedExposures shadowedWrongOwner == derivedExposures shadowedOwners
#guard derivedExposures shadowedMissing == derivedExposures shadowedOwners
#guard derivedExposures shadowedSpurious == derivedExposures shadowedOwners
#guard derivedExposures shadowedExportedClaim == derivedExposures shadowedOwners
-- The comparison detects every change, the erased tree included.
#guard !exposureAgrees (eraseExposure shadowedOwners)
#guard !exposureAgrees shadowedWrongOwner
#guard !exposureAgrees shadowedMissing
#guard !exposureAgrees shadowedSpurious
#guard !exposureAgrees shadowedExportedClaim
-- A comparison by names alone would pass the wrong owner, the missing capture and the spurious one.
#guard namesOnly (memberExposures shadowedWrongOwner) == namesOnly (memberExposures shadowedOwners)
#guard namesOnly (memberExposures shadowedMissing) == namesOnly (memberExposures shadowedOwners)
#guard namesOnly (memberExposures shadowedSpurious) == namesOnly (memberExposures shadowedOwners)

/-! ## A clause binder

`F(n) = { G(0) = 0 ⏎ G(k) = { public H = k + n ⏎ H } ⏎ G(1) }`: `H`, declared in the body of the
clause `G(k)`, requires the binder `k` of that clause (the family scope, depth 1) and `F`'s `n`
(depth 2); the family `G` requires `n`. -/

def clauseBinder : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["n"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["n"]) (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "k", (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["k", "n"]) (alg [] [] [] [(.binary .add (.param "k") (.param "n"))])) with requiredOwnerDepths := some [("k", some 1), ("n", some 2)] }] [.resolve "H"])⟩])) with requiredOwnerDepths := some [("n", some 0)] }] [(.call (.resolve "G") [.num 1])])] [(.call (.resolve "F") [.num 5])])

#guard derivedExposures clauseBinder == some
  [requires ["#", "F", "G", "#", "H"] [("k", 1), ("n", 2)], requires ["#", "F", "G"] [("n", 0)],
   exported ["#", "F"]]
#guard exposureAgrees clauseBinder
#guard atomOf (runResult clauseBinder) == some 6

/-! ## The eager own-open charge (E-18 I25)

`F(y)` with `A = { open Lib.Sub ⏎ 1 }` and `Lib.Sub` local-only on `y`: no lookup of `A` reaches its
open, yet the walk of its dotted target is charged (the documented exception the current rule keeps),
so `A` requires `F`'s `y`, `F(5)` is `1` and `F.A` is refused naming `A`. -/

def eagerOwnOpen : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Lib") "Sub" none)] [] [.num 1])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0])] [.resolve "A"])] [(.call (.resolve "F") [.num 5])])
def eagerOwnOpenOutside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Lib") "Sub" none)] [] [.num 1])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0])] [.resolve "A"])] [(.dotCall (.resolve "F") "A" none)])

#guard derivedExposures eagerOwnOpen == some
  [requires ["#", "F", "A"] [("y", 0)], exported ["#", "F", "Lib", "Sub", "Q"],
   requires ["#", "F", "Lib", "Sub"] [("y", 1)], exported ["#", "F", "Lib"], exported ["#", "F"]]
#guard exposureAgrees eagerOwnOpen
#guard exposureAgrees eagerOwnOpenOutside
#guard atomOf (runResult eagerOwnOpen) == some 1
#guard refuses "F" "A" ["y"] (runResult eagerOwnOpenOutside)
#guard (neverPassingReads eagerOwnOpenOutside).map (·.map (·.member)) == some ["A"]
#guard neverPassingFree eagerOwnOpen

/-! ## Declaration order and an unrelated reader change nothing

The same `Quote` with its declarations in the reverse order, and with an unrelated root declaration
`R = Quote.Net`, whose read of `Net` is checked at the root, where no activation of `Quote` exists:
each member keeps its derived classification (and, since Option B, that read refuses the program before it runs). -/

def siblingRowsReordered : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Quote" (alg ["amount"] [] [{ (publicLocalProp "Gross" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.resolve "Net") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }, { (publicLocalProp "Net" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.param "amount") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }, privateProp "Fee" (alg [] [] [] [.num 2])] [.resolve "Gross"])] [(.dotCall (.resolve "Quote") "Fee" none), (.call (.resolve "Quote") [.num 10])])
def siblingRowsUnrelatedReader : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (.alias none [] [] ((.dotCall (.resolve "Quote") "Net" none))), privateProp "Quote" (alg ["amount"] [] [privateProp "Fee" (alg [] [] [] [.num 2]), { (publicLocalProp "Net" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.param "amount") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }, { (publicLocalProp "Gross" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [(.binary .add (.resolve "Net") (.resolve "Fee"))])) with requiredOwnerDepths := some [("amount", some 0)] }] [.resolve "Gross"])] [(.dotCall (.resolve "Quote") "Fee" none), (.call (.resolve "Quote") [.num 10])])

/-- A derived classification keyed by path, in path order: what declaration order cannot change. -/
def byPath (members : Option (List MemberExposure)) : Option (List (String × MemberExposure)) :=
  members.map fun list =>
    (list.map fun member => (String.intercalate "." member.path, member)).foldl
      (fun acc entry =>
        let rec insert : List (String × MemberExposure) → List (String × MemberExposure)
          | [] => [entry]
          | x :: rest => if decide (entry.1 < x.1) then entry :: x :: rest else x :: insert rest
        insert acc)
      []

#guard byPath (derivedExposures siblingRowsReordered) == byPath (derivedExposures siblingRows)
#guard exposureAgrees siblingRowsReordered
#guard derivedExposures siblingRowsUnrelatedReader == some
  [exported ["#", "R"], exported ["#", "Quote", "Fee"], requires ["#", "Quote", "Net"] [("amount", 0)],
   requires ["#", "Quote", "Gross"] [("amount", 0)], exported ["#", "Quote"]]
#guard exposureAgrees siblingRowsUnrelatedReader
-- The unrelated reader's read can never pass where it is written: the program is refused before it runs, and its
-- classification is unchanged.
#guard (neverPassingReads siblingRowsUnrelatedReader).map (·.map (·.member)) == some ["Net"]
#guard neverPassingFree siblingRowsReordered

/-! ## Source contexts

These fixtures are pinned to C#'s parse, signature-only prelude, and successful branch publication
by `ExposureJudgmentTests`. The builtins belong to the Lean prelude. The C# namespace, aliases and
host wrapper extend that prelude for the static comparison.
-/

def csharpPrelude : List PropDef :=
  [publicProp "load" (alg ["url"] [] [] []), publicProp "Math" (alg [] [] [publicProp "Pi" (alg [] [] [] []), publicProp "Exp" (alg ["x"] [] [] []), publicProp "Abs" (alg ["x"] [] [] []), publicProp "Ceil" (alg ["x"] [] [] []), publicProp "Floor" (alg ["x"] [] [] []), publicProp "Round" (alg ["value", "digits"] [] [] []), publicProp "Sign" (alg ["x"] [] [] []), publicProp "Sqrt" (alg ["x"] [] [] []), publicProp "Ln" (alg ["x"] [] [] []), publicProp "Lg" (alg ["x"] [] [] []), publicProp "Sin" (alg ["radians"] [] [] []), publicProp "Asin" (alg ["x"] [] [] []), publicProp "Cos" (alg ["radians"] [] [] []), publicProp "Acos" (alg ["x"] [] [] []), publicProp "Tan" (alg ["radians"] [] [] []), publicProp "Atan" (alg ["x"] [] [] []), publicProp "Atan2" (alg ["y", "x"] [] [] []), publicProp "Pow" (alg ["x", "y"] [] [] []), publicProp "Log" (alg ["value", "base"] [] [] []), publicProp "Random" (alg ["start", "end"] [] [] []), publicProp "RandomInt" (alg ["start", "end"] [] [] [])] []), publicProp "pi" (alg [] [] [] []), publicProp "exp" (alg ["x"] [] [] []), publicProp "abs" (alg ["x"] [] [] []), publicProp "ceil" (alg ["x"] [] [] []), publicProp "floor" (alg ["x"] [] [] []), publicProp "round" (alg ["value", "digits"] [] [] []), publicProp "sign" (alg ["x"] [] [] []), publicProp "sqrt" (alg ["x"] [] [] []), publicProp "ln" (alg ["x"] [] [] []), publicProp "lg" (alg ["x"] [] [] []), publicProp "sin" (alg ["radians"] [] [] []), publicProp "asin" (alg ["x"] [] [] []), publicProp "cos" (alg ["radians"] [] [] []), publicProp "acos" (alg ["x"] [] [] []), publicProp "tan" (alg ["radians"] [] [] []), publicProp "atan" (alg ["x"] [] [] []), publicProp "atan2" (alg ["y", "x"] [] [] []), publicProp "pow" (alg ["x", "y"] [] [] []), publicProp "log" (alg ["value", "base"] [] [] []), publicProp "random" (alg ["start", "end"] [] [] []), publicProp "randomInt" (alg ["start", "end"] [] [] [])]

def inlineOpen : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [] [{ (privateLocalProp "count" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 0)] }, publicProp "B" (.alias none [(.algorithmExpr (alg [] [] [publicProp "N" (alg [] [] [] [(.call (.resolve "count") [(.listLiteral [.num 0])])])] []))] [] (.resolve "N") none false)] [.resolve "B"])] [(.dotCall (.resolve "Outer") "B" none)])
def preludeMath : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [] [{ (privateLocalProp "Abs" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 7))])) with requiredOwnerDepths := some [("p", some 0)] }, publicProp "B" (alg [] [] [] [(.dotCall (.resolve "Math") "Abs" (some [.num 7]))])] [.resolve "B"])] [(.dotCall (.resolve "Outer") "B" none)])

-- The inline target sees the builtin count. Its opener shadows count with a capturing member.
#guard exposureAgrees inlineOpen csharpPrelude
#guard !NavigationSourceDomain.exposureFull inlineOpen
#guard atomOf (runResult inlineOpen) == some 1
-- The structural hit on Math.Abs costs no capture of the like-named fallback.
#guard exposureAgrees preludeMath csharpPrelude
#guard !exposureAgrees preludeMath

def hostShadow : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["p"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "HostValue" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 1)] }] []), publicProp "R" (alg [] [.resolve "Lib"] [] [(.binary .add (.resolve "HostValue") (.num 0))])] [.resolve "R"])] [(.dotCall (.resolve "F") "R" none)])

def hostPrelude := (publicProp "HostValue" (alg [] [] [] [])) :: csharpPrelude

#guard exposureAgrees hostShadow hostPrelude
#guard !exposureAgrees hostShadow csharpPrelude

def materializedBranch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [privateProp "M" (Algorithm.withDeclarationId (some (.module 0)) (alg [] [] [publicProp "V" (alg [] [] [] [.num 4])] [])), { (publicLocalProp "H" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.binary .add (.dotCall (.resolve "M") "V" none) (.param "n"))])) with requiredOwnerDepths := some [("n", some 1)] }] [.resolve "H"])⟩])] [(.call (.resolve "F") [.num 3])])

#guard exposureAgrees materializedBranch csharpPrelude
#guard atomOf (runResult materializedBranch) == some 7

-- Only exposure observes this literal-payload encoding. The guard keeps the literal clause
-- and all binder positions, including the capture in the other branch.
#guard exposureAgrees (.algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 64124866202905121212351629665868185605, (alg [] [] [] [.num 64135250796622190867608690658526625799])⟩, ⟨.bind "x", (alg [] [] [{ (privateLocalProp "H" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 64114481609188051557094568673209745533))])) with requiredOwnerDepths := some [("x", some 1)] }] [.resolve "H"])⟩])] [(.call (.resolve "F") [.num 64124866202905121212351629665868185620])])) csharpPrelude

-- The module shadows X only after publication. The family F and its reader R keep the charge
-- from the enclosing open provider. The new H reads R and therefore needs y even though its
-- own use of R is in an unchosen branch. A fresh classification of the expanded whole program
-- would lose that dependency cycle's original input.
def stagedRoot : ExposureUnit :=
  ExposureUnit.program (.algorithmExpr (alg [] [] [privateProp "G" (alg ["y"] [.resolve "L"] [privateProp "L" (alg [] [] [{ (publicLocalProp "X" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 64135250796622190867608690658526625799))])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "F") [.num 64135250796622190867608690658526625793]) (.num 64135250796622190867608690658526625792))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "F" (.localCapturedAncestorParams ["y"]) (.conditional none [] [⟨.litInt 64135250796622190867608690658526625792, (alg [] [] [] [.num 64135250796622190867608690658526625792])⟩, ⟨.bind "n", (alg [] [(pendingExposureModule "00680074007400700073003A002F002F006D006F00640075006C00650073002E006500780061006D0070006C0065002F00760061006C00750065002E006B00610074")] [publicProp "H" (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, .resolve "R", .num 64135250796622190867608690658526625792])])] [(.binary .add (.resolve "X") (.resolve "H"))])⟩])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "R"])] [(.call (.resolve "G") [.num 64135250796622190867608690658526625794])]))

def stagedBody : Algorithm :=
  (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.module 0)) (alg [] [] [publicProp "X" (alg [] [] [] [.num 3])] [])))] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, .resolve "R", .num 0])])) with requiredOwnerDepths := some [("y", some 2)] }] [(.binary .add (.resolve "X") (.resolve "H"))])

def stagedPublication := ExposureUnit.materialized stagedRoot [.member "G", .member "F"] 1 stagedBody

-- No declaration in the deferred body has been published at root elaboration. Compare every
-- published declaration there; compare H and the loaded module separately at their publication.
def eagerMembersOnly (entries : List MemberExposure) :=
  entries.filter (fun m => m.path != ["#", "G", "F", "#", "H"])

#guard match stagedRoot, deriveUnitExposure stagedRoot csharpPrelude with
  | .program tree, .ok entries => eagerMembersOnly entries == eagerMembersOnly (memberExposures tree)
  | _, _ => false
#guard unitExposureAgrees stagedPublication csharpPrelude
#guard match deriveUnitExposure stagedPublication csharpPrelude with
  | .ok entries => entries.contains (requires ["#", "H"] [("y", 2)])
  | _ => false
#guard match deriveUnitExposure (.materialized stagedRoot [.member "absent"] 1 stagedBody) csharpPrelude with
  | .error _ => true
  | _ => false

/-! ## A stored dot fallback counts exactly when its edge can dispatch to it

RES-08, owner decision of 2026-12-24, extended to branch-only members and failed receivers on 2026-12-26. Every dot
edge keeps the lexical fallback elaboration stored on it. The fallback adds to the static classification only where the
edge can call it (`NavigationSourceDomain.dotRequirements`, the routes of `selectDotEdge`). `rows` reads the stored
binding from the tree, so a guard below that finds a fallback uncounted also shows that it is still written. The
classifications are stated by hand. `ExposureJudgmentTests` checks C#'s side of the same trees, with source positions. -/

/-- The rows written by the member at `path` of a program's root (a reference's row is its target). -/
def rows (program : Expr) (path : List Ident) : List Expr :=
  let rec go : List Ident → Algorithm → List Expr
    | [], .alias _ _ _ target _ _ => [target]
    | [], a => a.output
    | name :: rest, a => match Algorithm.lookupPropDefAny? a name with
      | some p => go rest p.alg
      | none => []
  match program with
  | .algorithmExpr root => go path root
  | _ => []

/-- A program's never-passing reads as (member, reason, site). -/
def refusals (program : Expr) :
    Option (List (Ident × NavigationSourceDomain.NeverPassingReason × NavigationSourceDomain.NeverPassingSite)) :=
  (neverPassingReads program).map (·.map fun r => (r.member, r.reason, r.site))

/-! ### A miss that an intrinsic handles

`F(string) = { public V = 1.string ⏎ 0 }` and the same shape for `Invoke`, `Arguments` and `Algorithm` over `R`, a
retained call `Id(7)`. The outer parameter is the stored fallback, but `V` requires nothing: `F.V` is accepted outside
any call of `F` and runs. The last result is the written argument `9`, not the retained `7`. -/

def intrinsicString : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["string"] [] [publicProp "V" (alg [] [] [] [(.dotMember (.num 1) "string" (.param "string") none)])] [.num 0])] [(.dotCall (.resolve "F") "V" none)])
def intrinsicInvoke : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Id") [.num 7])])]), privateProp "Id" (alg ["x"] [] [] [.param "x"]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["Invoke"] [] [publicProp "V" (alg [] [] [] [(.dotMember (.resolve "R") "Invoke" (.param "Invoke") (some []))])] [.num 0])] [(.dotCall (.resolve "F") "V" none)])
def intrinsicArguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Id") [.num 7])])]), privateProp "Id" (alg ["x"] [] [] [.param "x"]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["Arguments"] [] [publicProp "V" (alg [] [] [] [(.index (.dotMember (.resolve "R") "Arguments" (.param "Arguments") none) [.num 0])])] [.num 0])] [(.dotCall (.resolve "F") "V" none)])
def intrinsicAlgorithm : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Id") [.num 7])])]), privateProp "Id" (alg ["x"] [] [] [.param "x"]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["Algorithm"] [] [publicProp "V" (alg [] [] [] [(.dotMember (.resolve "R") "Algorithm" (.param "Algorithm") (some [.num 9]))])] [.num 0])] [(.dotCall (.resolve "F") "V" none)])

#guard match rows intrinsicString ["F", "V"] with
  | [.dotMember (.num 1) "string" (.param "string") none] => true | _ => false
#guard match rows intrinsicInvoke ["F", "V"] with
  | [.dotMember (.resolve "R") "Invoke" (.param "Invoke") (some [])] => true | _ => false
#guard match rows intrinsicArguments ["F", "V"] with
  | [.index (.dotMember (.resolve "R") "Arguments" (.param "Arguments") none) [.num 0]] => true | _ => false
#guard match rows intrinsicAlgorithm ["F", "V"] with
  | [.dotMember (.resolve "R") "Algorithm" (.param "Algorithm") (some [.num 9])] => true | _ => false

#guard derivedExposures intrinsicString == some [exported ["#", "F", "V"], exported ["#", "F"]]
#guard [intrinsicInvoke, intrinsicArguments, intrinsicAlgorithm].all fun program =>
  derivedExposures program == some
    [exported ["#", "R"], exported ["#", "Id"], exported ["#", "Capture"], exported ["#", "F", "V"], exported ["#", "F"]]
#guard [intrinsicString, intrinsicInvoke, intrinsicArguments, intrinsicAlgorithm].all fun program =>
  exposureAgrees program && refusals program == some []
#guard match runResult intrinsicString with | .ok (.str "1") => true | _ => false
#guard atomOf (runResult intrinsicInvoke) == some 7
#guard atomOf (runResult intrinsicArguments) == some 7
#guard atomOf (runResult intrinsicAlgorithm) == some 9

/-- `intrinsicString` with the classification that counted the unreachable fallback, changed by hand: `V` claims `F`'s
    `string`. The judgment refuses it. `exposureFull` admits it, since extra requirements satisfy that predicate, and the
    evaluator enforces it, so neither of them establishes a classification. -/
def intrinsicStringCharged : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["string"] [] [{ (publicLocalProp "V" (.localCapturedAncestorParams ["string"]) (alg [] [] [] [(.dotMember (.num 1) "string" (.param "string") none)])) with requiredOwnerDepths := some [("string", some 0)] }] [.num 0])] [(.dotCall (.resolve "F") "V" none)])

#guard derivedExposures intrinsicStringCharged == derivedExposures intrinsicString
#guard !exposureAgrees intrinsicStringCharged
#guard NavigationSourceDomain.exposureFull intrinsicStringCharged
#guard refuses "F" "V" ["string"] (runResult intrinsicStringCharged)

/-! ### A step that stops the path, and an extension that is reached

`G(x)` declares `Q = x + 1` beside a family `Fam`. `Fam.Q` names a member only a clause of `Fam` declares, and in
`Fam.Hidden.Q` the inner step fails the same way: production refuses the path there, so no edge reaches the outer `Q`.
`P` requires nothing and the refused read is the only one. `1.Q` calls that `Q`: `P` requires `x`, and the refused read
is `G.P`. -/

def branchOnlyMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, publicProp "P" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Fam") "Q" none) (.num 0))]), privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Q" (alg [] [] [] [.num 1])] [.num 0])⟩])] [.num 0])] [(.dotCall (.resolve "G") "P" none)])
def failedReceiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, publicProp "P" (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Fam") "Hidden" none) "Q" none) (.num 0))]), privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Hidden" (alg [] [] [] [.num 1])] [.num 0])⟩])] [.num 0])] [(.dotCall (.resolve "G") "P" none)])
def genuineExtension : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (publicLocalProp "P" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.dotCall (.num 1) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }, privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Hidden" (alg [] [] [] [.num 1])] [.num 0])⟩])] [.num 0])] [(.dotCall (.resolve "G") "P" none)])

#guard match rows branchOnlyMember ["G", "P"] with
  | [.binary .add (.dotMember (.resolve "Fam") "Q" (.resolve "Q") none) (.num 0)] => true | _ => false
#guard match rows failedReceiver ["G", "P"] with
  | [.binary .add (.dotMember (.dotMember (.resolve "Fam") "Hidden" (.resolve "Hidden") none) "Q" (.resolve "Q") none)
      (.num 0)] => true
  | _ => false
#guard match rows genuineExtension ["G", "P"] with
  | [.binary .add (.dotMember (.num 1) "Q" (.resolve "Q") none) (.num 0)] => true | _ => false

#guard derivedExposures branchOnlyMember == some
  [requires ["#", "G", "Q"] [("x", 0)], exported ["#", "G", "P"], exported ["#", "G", "Fam", "#", "Q"],
   exported ["#", "G", "Fam"], exported ["#", "G"]]
#guard derivedExposures failedReceiver == some
  [requires ["#", "G", "Q"] [("x", 0)], exported ["#", "G", "P"], exported ["#", "G", "Fam", "#", "Hidden"],
   exported ["#", "G", "Fam"], exported ["#", "G"]]
#guard derivedExposures genuineExtension == some
  [requires ["#", "G", "Q"] [("x", 0)], requires ["#", "G", "P"] [("x", 0)], exported ["#", "G", "Fam", "#", "Hidden"],
   exported ["#", "G", "Fam"], exported ["#", "G"]]
#guard exposureAgrees branchOnlyMember
#guard exposureAgrees failedReceiver
#guard exposureAgrees genuineExtension
#guard refusals branchOnlyMember == some [("Q", .branchOnly, .path)]
#guard refusals failedReceiver == some [("Hidden", .branchOnly, .path)]
#guard refusals genuineExtension == some [("P", .requirement (some "G") "x", .path)]

/-- `genuineExtension` with `P` marked exported, changed by hand: the reachable fallback's requirement is missing. -/
def genuineExtensionUncharged : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, publicProp "P" (alg [] [] [] [(.binary .add (.dotCall (.num 1) "Q" none) (.num 0))]), privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Hidden" (alg [] [] [] [.num 1])] [.num 0])⟩])] [.num 0])] [(.dotCall (.resolve "G") "P" none)])

#guard derivedExposures genuineExtensionUncharged == derivedExposures genuineExtension
#guard !exposureAgrees genuineExtensionUncharged
#guard !NavigationSourceDomain.exposureFull genuineExtensionUncharged

/-! ### One numeric receiver, five names

A number misses every member. Directly and inside a list only the ordinary name `ext` can reach its stored parameter.
Whether the number can execute the intrinsic is a different question: `5.Algorithm` fails when it runs and still
requires nothing. The builtin `count` and the supplied namespace `Math` declare neither `Q` nor `string`, so their
edges miss like the number's. -/

def numericReceivers : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["string", "Invoke", "Arguments", "Algorithm", "ext"] [] [publicProp "OnString" (alg [] [] [] [(.dotMember (.num 1) "string" (.param "string") none)]), publicProp "OnInvoke" (alg [] [] [] [(.dotMember (.num 1) "Invoke" (.param "Invoke") none)]), publicProp "OnArguments" (alg [] [] [] [(.dotMember (.num 1) "Arguments" (.param "Arguments") none)]), publicProp "OnAlgorithm" (.alias none [] [] ((.dotMember (.num 1) "Algorithm" (.param "Algorithm") none))), { (publicLocalProp "OnExt" (.localCapturedAncestorParams ["ext"]) (alg [] [] [] [(.dotMember (.num 1) "ext" (.param "ext") none)])) with requiredOwnerDepths := some [("ext", some 0)] }, publicProp "InString" (alg [] [] [] [(.listLiteral [(.dotMember (.num 1) "string" (.param "string") none)])]), publicProp "InInvoke" (alg [] [] [] [(.listLiteral [(.dotMember (.num 1) "Invoke" (.param "Invoke") none)])]), publicProp "InArguments" (alg [] [] [] [(.listLiteral [(.dotMember (.num 1) "Arguments" (.param "Arguments") none)])]), publicProp "InAlgorithm" (alg [] [] [] [(.listLiteral [(.dotMember (.num 1) "Algorithm" (.param "Algorithm") none)])]), { (publicLocalProp "InExt" (.localCapturedAncestorParams ["ext"]) (alg [] [] [] [(.listLiteral [(.dotMember (.num 1) "ext" (.param "ext") none)])])) with requiredOwnerDepths := some [("ext", some 0)] }] [.num 0])] [(.call (.resolve "F") [.num 1, .num 2, .num 3, .num 4, .num 5])])
def intrinsicTypeError : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["Algorithm"] [] [publicProp "V" (.alias none [] [] ((.dotMember (.num 5) "Algorithm" (.param "Algorithm") none)))] [.num 0])] [(.dotCall (.resolve "F") "V" none)])
def preludeReceivers : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["Q", "string"] [] [{ (publicLocalProp "Extension" (.localCapturedAncestorParams ["Q"]) (alg [] [] [] [(.dotMember (.resolve "count") "Q" (.param "Q") none)])) with requiredOwnerDepths := some [("Q", some 0)] }, publicProp "Intrinsic" (alg ["collection"] [] [] [(.dotMember (.call (.resolve "count") [.param "collection"]) "string" (.param "string") none)]), { (publicLocalProp "Missing" (.localCapturedAncestorParams ["Q"]) (alg [] [] [] [(.dotMember (.resolve "Math") "Q" (.param "Q") none)])) with requiredOwnerDepths := some [("Q", some 0)] }, publicProp "Text" (alg [] [] [] [(.dotMember (.resolve "Math") "string" (.param "string") none)])] [.num 0])] [(.call (.resolve "F") [.num 1, .num 2])])

#guard derivedExposures numericReceivers == some
  [exported ["#", "F", "OnString"], exported ["#", "F", "OnInvoke"], exported ["#", "F", "OnArguments"],
   exported ["#", "F", "OnAlgorithm"], requires ["#", "F", "OnExt"] [("ext", 0)],
   exported ["#", "F", "InString"], exported ["#", "F", "InInvoke"], exported ["#", "F", "InArguments"],
   exported ["#", "F", "InAlgorithm"], requires ["#", "F", "InExt"] [("ext", 0)], exported ["#", "F"]]
#guard exposureAgrees numericReceivers
#guard neverPassingFree numericReceivers
#guard atomOf (runResult numericReceivers) == some 0
#guard derivedExposures intrinsicTypeError == some [exported ["#", "F", "V"], exported ["#", "F"]]
#guard exposureAgrees intrinsicTypeError
#guard neverPassingFree intrinsicTypeError
#guard match runResult intrinsicTypeError with
  | .error e => KatLangTests.innermostIsTypeMismatch "`Algorithm` requires a call reference, got numeric value 5" e
  | _ => false
#guard derivedExposures preludeReceivers csharpPrelude == some
  [requires ["#", "F", "Extension"] [("Q", 0)], exported ["#", "F", "Intrinsic"], requires ["#", "F", "Missing"] [("Q", 0)],
   exported ["#", "F", "Text"], exported ["#", "F"]]
#guard exposureAgrees preludeReceivers csharpPrelude

/-! ### The receiver and the written arguments always count

`string.string` reads its receiver, the parameter `string`, and `R.Algorithm(y)` requires its argument `y` alone. On a
stopped path a written argument still counts. An absent and an empty argument list add nothing. -/

def receiverAndArgument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Id") [.num 7])])]), privateProp "Id" (alg ["x"] [] [] [.param "x"]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["string", "Algorithm", "y"] [] [{ (publicLocalProp "Receiver" (.localCapturedAncestorParams ["string"]) (.alias none [] [] ((.dotMember (.param "string") "string" (.param "string") none)))) with requiredOwnerDepths := some [("string", some 0)] }, { (publicLocalProp "Argument" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.dotMember (.resolve "R") "Algorithm" (.param "Algorithm") (some [.param "y"]))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "Receiver", .resolve "Argument"])] [(.call (.resolve "F") [.num 3, .num 8, .num 9])])
def stoppedPathArguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x", "y"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, publicProp "Absent" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Fam") "Q" none) (.num 0))]), publicProp "Empty" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Fam") "Q" (some [])) (.num 0))]), { (publicLocalProp "Written" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.resolve "Fam") "Q" (some [.param "y"])) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, publicProp "Above" (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Fam") "Hidden" none) "Q" none) (.num 0))]), publicProp "AboveEmpty" (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Fam") "Hidden" none) "Q" (some [])) (.num 0))]), { (publicLocalProp "AboveWritten" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Fam") "Hidden" none) "Q" (some [.param "y"])) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Q" (alg [] [] [] [.num 1]), privateProp "Hidden" (alg [] [] [] [.num 2])] [.num 0])⟩])] [.num 0])] [(.dotCall (.resolve "G") "Absent" none), (.dotCall (.resolve "G") "Written" none)])

#guard derivedExposures receiverAndArgument == some
  [exported ["#", "R"], exported ["#", "Id"], exported ["#", "Capture"], requires ["#", "F", "Receiver"] [("string", 0)],
   requires ["#", "F", "Argument"] [("y", 0)], exported ["#", "F"]]
#guard exposureAgrees receiverAndArgument
#guard match runResult receiverAndArgument with | .ok (.sequenceValue [.str "3", .atom 9]) => true | _ => false
#guard derivedExposures stoppedPathArguments == some
  [requires ["#", "G", "Q"] [("x", 0)], exported ["#", "G", "Absent"], exported ["#", "G", "Empty"],
   requires ["#", "G", "Written"] [("y", 0)], exported ["#", "G", "Above"], exported ["#", "G", "AboveEmpty"],
   requires ["#", "G", "AboveWritten"] [("y", 0)], exported ["#", "G", "Fam", "#", "Q"],
   exported ["#", "G", "Fam", "#", "Hidden"], exported ["#", "G", "Fam"], exported ["#", "G"]]
#guard exposureAgrees stoppedPathArguments
#guard refusals stoppedPathArguments == some
  [("Q", .branchOnly, .path), ("Q", .branchOnly, .path), ("Q", .branchOnly, .path), ("Hidden", .branchOnly, .path),
   ("Hidden", .branchOnly, .path), ("Hidden", .branchOnly, .path), ("Written", .requirement (some "G") "y", .path)]

/-! ### Certain and possible extensions, declared members

`1.g` certainly misses and `obj.g` may: both count `g`. The undecided `obj.string` counts its receiver only. The written
call `string(1)` and the fluent `[1]*.string` (DOT-07) are no dot edges. A declared member wins whatever its name, and
`Outer.A`, whose access check can never pass from `F`, is refused without trying the parameter `A`. That check is made
after selection and changes no route (K1-08): in `impossibleCheck` the path `Outer.A.Q` is refused at `Outer.A`, and
`P` still requires what the outer `Q` requires, in C# as here. -/

def extensionReceivers : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["a"] [] [] [(.binary .add (.param "a") (.num 10))]), privateProp "F" (alg ["g", "string", "obj"] [] [{ (publicLocalProp "Certain" (.localCapturedAncestorParams ["g"]) (alg [] [] [] [(.dotMember (.num 1) "g" (.param "g") none)])) with requiredOwnerDepths := some [("g", some 0)] }, { (publicLocalProp "Possible" (.localCapturedAncestorParams ["g", "obj"]) (.alias none [] [] ((.dotMember (.param "obj") "g" (.param "g") none)))) with requiredOwnerDepths := some [("g", some 0), ("obj", some 0)] }, { (publicLocalProp "Text" (.localCapturedAncestorParams ["obj"]) (.alias none [] [] ((.dotMember (.param "obj") "string" (.param "string") none)))) with requiredOwnerDepths := some [("obj", some 0)] }] [.resolve "Certain", .resolve "Possible", .resolve "Text"])] [(.call (.resolve "F") [.resolve "Inc", .resolve "Inc", .num 5])])
def lexicalRoutes : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["a"] [] [] [(.binary .add (.param "a") (.num 10))]), privateProp "F" (alg ["string"] [] [{ (publicLocalProp "Call" (.localCapturedAncestorParams ["string"]) (alg [] [] [] [(.call (.param "string") [.num 1])])) with requiredOwnerDepths := some [("string", some 0)] }, { (publicLocalProp "Fluent" (.localCapturedAncestorParams ["string"]) (alg [] [] [] [(.call (.param "string") [(.sequenceSpread (.listLiteral [.num 1]))])])) with requiredOwnerDepths := some [("string", some 0)] }] [.resolve "Call", .resolve "Fluent"])] [(.call (.resolve "F") [.resolve "Inc"])])
def declaredIntrinsicNames : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "string" (alg [] [] [] [.num 5]), publicProp "Invoke" (alg [] [] [] [.num 6]), publicProp "Arguments" (alg [] [] [] [.num 7]), publicProp "Algorithm" (alg [] [] [] [.num 8])] [.num 0]), privateProp "F" (alg ["string", "Invoke", "Arguments", "Algorithm"] [] [publicProp "S" (alg [] [] [] [(.binary .add (.dotMember (.resolve "Box") "string" (.param "string") none) (.num 0))]), publicProp "I" (alg [] [] [] [(.binary .add (.dotMember (.resolve "Box") "Invoke" (.param "Invoke") none) (.num 0))]), publicProp "R" (alg [] [] [] [(.binary .add (.dotMember (.resolve "Box") "Arguments" (.param "Arguments") none) (.num 0))]), publicProp "L" (alg [] [] [] [(.binary .add (.dotMember (.resolve "Box") "Algorithm" (.param "Algorithm") none) (.num 0))])] [.num 0])] [(.dotCall (.resolve "F") "S" none), (.dotCall (.resolve "F") "I" none), (.dotCall (.resolve "F") "R" none), (.dotCall (.resolve "F") "L" none)])
def inaccessibleMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 0)] }] [.num 0]), privateProp "F" (alg ["A"] [] [publicProp "V" (alg [] [] [] [(.binary .add (.dotMember (.resolve "Outer") "A" (.param "A") none) (.num 0))])] [.num 0])] [(.dotCall (.resolve "F") "V" none)])
def impossibleCheck : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 0)] }] [.num 0]), privateProp "G" (alg ["x"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (publicLocalProp "P" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Outer") "A" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [(.dotCall (.resolve "G") "P" none)])

#guard derivedExposures extensionReceivers == some
  [exported ["#", "Inc"], requires ["#", "F", "Certain"] [("g", 0)], requires ["#", "F", "Possible"] [("g", 0), ("obj", 0)],
   requires ["#", "F", "Text"] [("obj", 0)], exported ["#", "F"]]
#guard exposureAgrees extensionReceivers
#guard match runResult extensionReceivers with
  | .ok (.sequenceValue [.atom 11, .atom 15, .str "5"]) => true | _ => false
#guard derivedExposures lexicalRoutes == some
  [exported ["#", "Inc"], requires ["#", "F", "Call"] [("string", 0)], requires ["#", "F", "Fluent"] [("string", 0)],
   exported ["#", "F"]]
#guard exposureAgrees lexicalRoutes
#guard match runResult lexicalRoutes with | .ok (.sequenceValue [.atom 11, .atom 11]) => true | _ => false
#guard (derivedExposures declaredIntrinsicNames).any fun members => members.all (·.exposure == .exported)
#guard exposureAgrees declaredIntrinsicNames
#guard match runResult declaredIntrinsicNames with
  | .ok (.sequenceValue [.atom 5, .atom 6, .atom 7, .atom 8]) => true | _ => false
#guard derivedExposures inaccessibleMember == some
  [requires ["#", "Outer", "A"] [("p", 0)], exported ["#", "Outer"], exported ["#", "F", "V"], exported ["#", "F"]]
#guard exposureAgrees inaccessibleMember
#guard refusals inaccessibleMember == some [("A", .requirement (some "Outer") "p", .path)]
#guard refuses "Outer" "A" ["p"] (runResult inaccessibleMember)
#guard derivedExposures impossibleCheck == some
  [requires ["#", "Outer", "A"] [("p", 0)], exported ["#", "Outer"], requires ["#", "G", "Q"] [("x", 0)],
   requires ["#", "G", "P"] [("x", 0)], exported ["#", "G"]]
#guard exposureAgrees impossibleCheck
#guard refusals impossibleCheck == some
  [("A", .requirement (some "Outer") "p", .path), ("P", .requirement (some "G") "x", .path)]

/-! ### Readers, earlier checks and references

`Blocked = Fam.Q + 0` and `Reached = 1.Q + 0` name one outer `Q`: through a sibling and through a member of `Box` only
the readers of `Reached` require `x`. In `chargedPrefixes` the path and the consulted open both check `Lib.Sub`, which
requires `y`, before the path stops: that check stays. A reachable fallback counts in a branch no run takes. A reference
to the family (`T = Fam`) keeps the stop, while a property whose value is the stopped read (`R`, `L`) is an ordinary
receiver, and the edge above it reaches its extension. -/

def propagatedRoutes : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, privateProp "Box" (alg [] [] [publicProp "Stopped" (alg [] [] [] [(.binary .add (.resolve "Blocked") (.num 2))]), { (publicLocalProp "Taken" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "Reached") (.num 2))])) with requiredOwnerDepths := some [("x", some 1)] }] [.num 0]), publicProp "Blocked" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Fam") "Q" none) (.num 0))]), { (publicLocalProp "Reached" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.dotCall (.num 1) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }, publicProp "BlockedSibling" (alg [] [] [] [(.binary .add (.resolve "Blocked") (.num 1))]), { (publicLocalProp "ReachedSibling" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "Reached") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, publicProp "BlockedFar" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Box") "Stopped" none) (.num 3))]), { (publicLocalProp "ReachedFar" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.dotCall (.resolve "Box") "Taken" none) (.num 3))])) with requiredOwnerDepths := some [("x", some 0)] }, privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Q" (alg [] [] [] [.num 1])] [.num 0])⟩])] [.num 0])] [(.dotCall (.resolve "G") "BlockedFar" none), (.dotCall (.resolve "G") "ReachedFar" none)])
def chargedPrefixes : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x", "y"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Q" (alg [] [] [] [.num 1]), privateProp "Hidden" (alg [] [] [] [.num 2])] [.num 0])⟩])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (publicLocalProp "Path" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.dotCall (.resolve "Lib") "Sub" none) "Fam" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (publicLocalProp "PathAbove" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.dotCall (.dotCall (.resolve "Lib") "Sub" none) "Fam" none) "Hidden" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (publicLocalProp "Opened" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Lib") "Sub" none)] [] [(.binary .add (.dotCall (.resolve "Fam") "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (publicLocalProp "OpenedAbove" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Lib") "Sub" none)] [] [(.binary .add (.dotCall (.dotCall (.resolve "Fam") "Hidden" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.num 0])] [(.call (.resolve "G") [.num 1, .num 2])])
def untakenRoutes : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x", "string", "ext"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, { (publicLocalProp "Extension" (.localCapturedAncestorParams ["ext"]) (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotMember (.num 1) "ext" (.param "ext") none), .num 5])])) with requiredOwnerDepths := some [("ext", some 0)] }, publicProp "Intrinsic" (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotMember (.num 1) "string" (.param "string") none), .num 5])]), publicProp "BranchOnly" (alg [] [] [] [(.call (.resolve "if") [.boolLiteral false, (.dotCall (.resolve "Fam") "Q" none), .num 5])]), privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Q" (alg [] [] [] [.num 1])] [.num 0])⟩])] [.num 0])] [(.call (.resolve "F") [.num 1, .num 2, .num 3])])
def referenceBoundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }, privateProp "T" (.alias none [] [] (.resolve "Fam")), privateProp "R" (alg [] [] [] [(.dotCall (.resolve "Fam") "Hidden" none)]), privateProp "L" (alg [] [] [] [(.dotCall (.dotCall (.resolve "Fam") "Hidden" none) "Algorithm" none)]), publicProp "Through" (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "T") "Hidden" none) "Q" none) (.num 0))]), { (publicLocalProp "Boundary" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.dotCall (.resolve "R") "Q" none) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }, { (publicLocalProp "Link" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.dotCall (.resolve "L") "Q" none) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }, privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Hidden" (alg [] [] [] [.num 1])] [.num 0])⟩])] [.num 0])] [(.call (.resolve "G") [.num 1])])

#guard derivedExposures propagatedRoutes == some
  [requires ["#", "G", "Q"] [("x", 0)], exported ["#", "G", "Box", "Stopped"], requires ["#", "G", "Box", "Taken"] [("x", 1)],
   exported ["#", "G", "Box"], exported ["#", "G", "Blocked"], requires ["#", "G", "Reached"] [("x", 0)],
   exported ["#", "G", "BlockedSibling"], requires ["#", "G", "ReachedSibling"] [("x", 0)],
   exported ["#", "G", "BlockedFar"], requires ["#", "G", "ReachedFar"] [("x", 0)],
   exported ["#", "G", "Fam", "#", "Q"], exported ["#", "G", "Fam"], exported ["#", "G"]]
#guard derivedExposures chargedPrefixes == some
  [exported ["#", "G", "Lib", "Sub", "Fam", "#", "Q"], exported ["#", "G", "Lib", "Sub", "Fam", "#", "Hidden"],
   exported ["#", "G", "Lib", "Sub", "Fam"], requires ["#", "G", "Lib", "Sub"] [("y", 1)], exported ["#", "G", "Lib"],
   requires ["#", "G", "Q"] [("x", 0)], requires ["#", "G", "Path"] [("y", 0)], requires ["#", "G", "PathAbove"] [("y", 0)],
   requires ["#", "G", "Opened"] [("y", 0)], requires ["#", "G", "OpenedAbove"] [("y", 0)], exported ["#", "G"]]
#guard derivedExposures untakenRoutes == some
  [requires ["#", "F", "Q"] [("x", 0)], requires ["#", "F", "Extension"] [("ext", 0)], exported ["#", "F", "Intrinsic"],
   exported ["#", "F", "BranchOnly"], exported ["#", "F", "Fam", "#", "Q"], exported ["#", "F", "Fam"], exported ["#", "F"]]
#guard derivedExposures referenceBoundary == some
  [requires ["#", "G", "Q"] [("x", 0)], exported ["#", "G", "T"], exported ["#", "G", "R"], exported ["#", "G", "L"],
   exported ["#", "G", "Through"], requires ["#", "G", "Boundary"] [("x", 0)], requires ["#", "G", "Link"] [("x", 0)],
   exported ["#", "G", "Fam", "#", "Hidden"], exported ["#", "G", "Fam"], exported ["#", "G"]]
#guard [propagatedRoutes, chargedPrefixes, untakenRoutes, referenceBoundary].all (exposureAgrees ·)
#guard refusals propagatedRoutes == some [("Q", .branchOnly, .path), ("ReachedFar", .requirement (some "G") "x", .path)]
#guard refusals chargedPrefixes == some
  [("Q", .branchOnly, .path), ("Hidden", .branchOnly, .path), ("Q", .branchOnly, .path), ("Hidden", .branchOnly, .path)]
#guard refusals untakenRoutes == some [("Q", .branchOnly, .path)]
#guard refusals referenceBoundary ==
  some [("Hidden", .branchOnly, .path), ("Hidden", .branchOnly, .path), ("Hidden", .branchOnly, .path)]

/-! ### An ambiguous opened head, and a host-built reference to a stopped path

Two providers of one open level offer `X`, so production refuses each path at its head and no edge above it counts a
fallback. The front end refuses this source (`AmbiguousOpen`), and `ExposureJudgmentTests` pins its tree apart from the
witnesses. The front end writes `R = Fam.Hidden` as an ordinary property (`referenceBoundary`). A host can build the
transparent reference instead: the evaluator's chase of `R` is refused at `Fam.Hidden`, and so is every path through it. -/

def ambiguousHead : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "B" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2])] [.num 0]), privateProp "G" (alg ["Q", "string", "y"] [.resolve "A", .resolve "B"] [publicProp "Above" (alg [] [] [] [(.binary .add (.dotMember (.resolve "X") "Q" (.param "Q") none) (.num 0))]), publicProp "Text" (alg [] [] [] [(.dotMember (.resolve "X") "string" (.param "string") none)]), { (publicLocalProp "Argument" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotMember (.resolve "X") "Q" (.param "Q") (some [.param "y"])) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.num 0])] [(.call (.resolve "G") [.num 1, .num 2, .num 3])])

#guard derivedExposures ambiguousHead == some
  [exported ["#", "A", "X"], exported ["#", "A"], exported ["#", "B", "X"], exported ["#", "B"],
   exported ["#", "G", "Above"], exported ["#", "G", "Text"], requires ["#", "G", "Argument"] [("y", 0)], exported ["#", "G"]]
#guard exposureAgrees ambiguousHead

/-- `G(x) = { Ext(a) = x + 1 ⏎ R = <row> ⏎ public P = R.Ext + 0 ⏎ Fam(1) = { Hidden = 1 ⏎ 0 } ⏎ P }`, called as `G(1)`, with
    `R` built by the host as a transparent reference to `row`. `P` is marked exported. `Ext` never reads its argument, so
    it would answer `2` if the edge reached it. -/
def hostReference (row : Expr) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] []
    [{ (privateLocalProp "Ext" (.localCapturedAncestorParams ["x"]) (alg ["a"] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] },
     privateProp "R" (.alias none [] [] row),
     publicProp "P" (alg [] [] [] [(.binary .add (.dotCall (.resolve "R") "Ext" none) (.num 0))]),
     privateProp "Fam" (.conditional none [] [⟨.litInt 1, (alg [] [] [privateProp "Hidden" (alg [] [] [] [.num 1])] [.num 0])⟩])]
    [.resolve "P"])] [(.call (.resolve "G") [.num 1])])

def stoppedRow : Expr := .dotCall (.resolve "Fam") "Hidden" none

-- The reference to the stopped path, and to that path's `.Algorithm` link: no edge above either counts `Ext`.
#guard [stoppedRow, .dotCall stoppedRow "Algorithm" none].all fun row =>
  exposureAgrees (hostReference row) && refusals (hostReference row) == some [("Hidden", .branchOnly, .path)] &&
    (match runResult (hostReference row) with
      | .error e => innermostIsLocalOnlyProperty "Fam" "Hidden" .localConditional e
      | _ => false)
-- The control, a reference to the parameter: its member is decided at run time, `Ext` is reached and `P` requires `x`.
#guard (derivedExposures (hostReference (.param "x"))).any (·.contains (requires ["#", "G", "P"] [("x", 0)]))
#guard !exposureAgrees (hostReference (.param "x"))
#guard atomOf (runResult (hostReference (.param "x"))) == some 2

/-! ### A loaded clause

`F(n) = { M = load(…) ⏎ public H = M.V.string ⏎ public E = M.V.ext ⏎ H }` inside `G(string, ext)`. While the module is
pending, `M.V` misses, and once it is published `M.V` is the module's member. The intrinsic edge above it counts nothing
at either publication. The extension counts `G`'s `ext`, two levels out. -/

def loadedRoutesRoot : ExposureUnit :=
  ExposureUnit.program (.algorithmExpr (alg [] [] [privateProp "G" (alg ["string", "ext"] [] [privateProp "F" (.conditional none [] [⟨.litInt 64135250796622190867608690658526625792, (alg [] [] [] [.num 64135250796622190867608690658526625792])⟩, ⟨.bind "n", (alg [] [] [privateProp "M" (alg [] [] [] [(pendingExposureModule "00680074007400700073003A002F002F006D006F00640075006C00650073002E006500780061006D0070006C0065002F00760061006C00750065002E006B00610074")]), publicProp "H" (alg ["V"] [] [] [(.dotMember (.dotMember (.resolve "M") "V" (.param "V") none) "string" (.param "string") none)]), publicProp "E" (alg ["V"] [] [] [(.dotMember (.dotMember (.resolve "M") "V" (.param "V") none) "ext" (.param "ext") none)])] [.resolve "H"])⟩])] [(.call (.resolve "F") [.num 64135250796622190867608690658526625793])])] [(.call (.resolve "G") [.num 64135250796622190867608690658526625794, .num 64135250796622190867608690658526625795])]))
def loadedRoutesBody : Algorithm :=
  (alg [] [] [privateProp "M" (Algorithm.withDeclarationId (some (.module 0)) (alg [] [] [publicProp "V" (alg [] [] [] [.num 4])] [])), publicProp "H" (alg [] [] [] [(.dotMember (.dotCall (.resolve "M") "V" none) "string" (.param "string") none)]), { (publicLocalProp "E" (.localCapturedAncestorParams ["ext"]) (alg [] [] [] [(.dotMember (.dotCall (.resolve "M") "V" none) "ext" (.param "ext") none)])) with requiredOwnerDepths := some [("ext", some 2)] }] [.resolve "H"])

def loadedRoutes := ExposureUnit.materialized loadedRoutesRoot [.member "G", .member "F"] 1 loadedRoutesBody

-- The clause's own members are published with its body, so the root's classification is compared outside it.
#guard match loadedRoutesRoot, deriveUnitExposure loadedRoutesRoot csharpPrelude with
  | .program tree, .ok entries =>
      let outside := fun (members : List MemberExposure) => members.filter fun m => !["#", "G", "F", "#"].isPrefixOf m.path
      outside entries == outside (memberExposures tree) && outside entries == [exported ["#", "G", "F"], exported ["#", "G"]]
  | _, _ => false
#guard unitExposureAgrees loadedRoutes csharpPrelude
#guard match deriveUnitExposure loadedRoutes csharpPrelude with
  | .ok entries => entries.contains (exported ["#", "H"]) && entries.contains (requires ["#", "E"] [("ext", 2)])
  | _ => false

end ExposureJudgmentGuards
