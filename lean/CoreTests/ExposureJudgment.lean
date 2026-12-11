import KatLang
import CoreTests.Common

/-!
# The exposure judgment (Q-59)

`KatLang.deriveExposure` (`lean/KatLang.lean`, § The exposure judgment) derives, for elaborated
source, exactly which enclosing parameter or clause-binder bindings each declared member requires,
each by name and owner depth (owner decision Q-59, 2026-12-01). These guards state the derived
classification of the decision's acceptance examples, of a shadowing witness, of a clause binder and
of the eager own-open charge EXPLICITLY; require that the classification each tree carries — the one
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
def atomOf : Except Error Result → Option Int
  | .ok (.atom n) => some n
  | _ => none

/-- Whether a run fails with `LocalOnlyProperty` naming `member` of `owner`, which requires `names`. -/
def refuses (owner member : String) (names : List String) : Except Error Result → Bool
  | .error e => innermostIsLocalOnlyProperty owner member (.localCapturedAncestorParams names) e
  | .ok _ => false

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

end ExposureJudgmentGuards
