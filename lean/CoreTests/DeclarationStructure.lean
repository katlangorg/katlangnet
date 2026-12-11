import KatLang
import CoreTests.Common

/-!
One declaration, one list of own `open` targets and one body (the one declaration rule, owner decision
of 2026-12-10, option B-2): the public admission check (`checkProgramAdmission`, after the host token
check, with the internal operation rule between a declaration's own declarations and its own `open`
targets, and before the duplicate name rule and the walk) refuses a program in which two occurrences
of one declaration identity differ as written declarations, before evaluation or publication
(`declarationViolation?`). This module covers the parts of every variant beyond an alias's own.

1. `DeclarationField.opens`: every occurrence of one declaration presents one ordered list of written
   `open` targets. A view token separates nothing: there are no views of a declaration.
2. `DeclarationField.kind`, `parameters`, `output` and `branches`: one declaration identifies one
   written body: its variant, then its parameter patterns and output rows, or its branches. The
   parent is no part of a written declaration.

All compare written data; nothing is evaluated. A different list of own declarations is reported
before a held internal operation, that before a different list of own `open` targets, and that before
a body part (`DeclarationField.rank`). The fixtures are the
encoder's output for the C# host graphs HP-42a and HP-42b (`CoreTests/HostParentDifferential.lean`)
with their identities as parameters; `AlgorithmBodyAdmissionTests` checks that each fixture, given the
encoder's identities, is that generated text. The frozen layer and the former outcomes are
`KatLangArityLaws/DeclarationStructureAdmission.lean`.
-/

namespace KatLangTests.DeclarationStructure
open KatLang

/-- The neutral value of a result. -/
partial def neutral : Result → String
  | .atom n => toString n
  | .str s => "'" ++ s ++ "'"
  | .bool b => Result.boolText b
  | .sequenceValue rs => "S[" ++ String.intercalate ", " (rs.map neutral) ++ "]"
  | .listValue rs => "L[" ++ String.intercalate ", " (rs.map neutral) ++ "]"
  | .callRef _ => "CallReference"
  | .argView _ => "CallReference"
  | .deferred _ => "Deferred"
  | .pendingList _ => "Deferred"

/-- One public run from the empty state: its neutral value, or the refusal message. -/
def observe (e : Expr) : String :=
  match (runResultM e []).runState EvalState.empty with
  | (.ok value, _) => neutral value
  | (.error (.illegalInEval message), _) => "refused: " ++ message
  | (.error err, _) => "err " ++ reprStr err

/-- Whether the public run refuses `e` with the admission violation `v` and returns the entry state:
    nothing was looked up, evaluated or published. -/
def refusedWith (e : Expr) (v : AdmissionViolation) : Bool :=
  match (runResultM e []).runState EvalState.empty with
  | (.error err, state) => reprStr err == reprStr v.toError && reprStr state == reprStr EvalState.empty
  | _ => false

/-- The admission verdict of a program, without a run. -/
def verdict (e : Expr) : Option AdmissionViolation :=
  match checkProgramAdmission e with
  | .error v => some v
  | .ok _ => none

/-! ## 1. One list of own `open` targets -/

/-- HP-42a as the encoder writes it, with the identities of `G` and `H` as parameters: `L` and `R`
    declare `X` as 10 and 20, `G` opens `L` and its copy `H`, which keeps `G`'s declaration, opens `R`,
    and the rows read `G` and `H`. The encoder's identities are `.sharedView 4 3` and `.sharedView 4 4`:
    it gives the two different lists two view tokens. -/
def opensWitness (g h : PropertyIdentity) : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 5)) (alg [] [] [privateProp "L" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 10]))] [])), privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 3 2)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 20]))] [])), privateProp "G" (Algorithm.withDeclarationId (some g) (alg [] [.resolve "L"] [] [.resolve "X"])), privateProp "H" (Algorithm.withDeclarationId (some h) (alg [] [.resolve "R"] [] [.resolve "X"]))] [.resolve "G", .resolve "H"])))

-- The encoder's two tokens: one declaration with two open lists, refused before any lookup (formerly
-- `(10, 20)`: distinct view tokens separated the lists).
#guard refusedWith (opensWitness (.sharedView 4 3) (.sharedView 4 4)) (.declarationConflict .opens)
#guard observe (opensWitness (.sharedView 4 3) (.sharedView 4 4)) ==
  "refused: algorithms that share one declaration identity differ in their open targets; one algorithm declaration must " ++
    "denote one written body: give the changed copy a fresh declaration identity (construct a new algorithm " ++
    "instead of copying one and changing its open targets)"
-- The same under one token, under none, and under one token and none, in either order.
#guard refusedWith (opensWitness (.sharedView 4 3) (.sharedView 4 3)) (.declarationConflict .opens)
#guard refusedWith (opensWitness (.shared 4) (.shared 4)) (.declarationConflict .opens)
#guard refusedWith (opensWitness (.sharedView 4 3) (.shared 4)) (.declarationConflict .opens)
#guard refusedWith (opensWitness (.shared 4) (.sharedView 4 4)) (.declarationConflict .opens)
-- Two declarations may open what they like.
#guard observe (opensWitness (.shared 4) (.shared 6)) == "S[10, 20]"
-- One declaration repeated with the same open list is legitimate sharing.
def sameOpens (g h : PropertyIdentity) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "X" (alg [] [] [] [.num 10])] []),
    privateProp "G" (Algorithm.withDeclarationId (some g) (alg [] [.resolve "L"] [] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some h) (alg [] [.resolve "L"] [] [.resolve "X"]))]
    [.resolve "G", .resolve "H"])
#guard observe (sameOpens (.sharedView 4 3) (.sharedView 4 3)) == "S[10, 10]"
#guard observe (sameOpens (.shared 4) (.shared 4)) == "S[10, 10]"
-- With the same open list under two view tokens it is the same: every view of a declaration is that
-- declaration (Lean-only; the encoder numbers the equal lists of one declaration alike).
#guard observe (sameOpens (.sharedView 4 3) (.sharedView 4 4)) == "S[10, 10]"
/-- A literal block `{ public X = value }` of the declaration `id`, used as an open target; its member
    is marked, as the encoder marks everything under a repeated object. -/
def openedBlock (id : PropertyIdentity) (value : Int) : Expr :=
  .algorithmExpr (Algorithm.withDeclarationId (some id) (alg [] []
    [{ publicProp "X" ((alg [] [] [] [.num value]).withDeclarationId (some (.shared (100 + value.toNat)))) with
      identity := some (.shared (100 + value.toNat)) }] []))
def opensBlocks (first second : Expr) (g h : PropertyIdentity) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (Algorithm.withDeclarationId (some g) (alg [] [first] [] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some h) (alg [] [second] [] [.resolve "X"]))]
    [.resolve "G", .resolve "H"])
#guard observe (opensBlocks (openedBlock (.shared 8) 10) (openedBlock (.shared 8) 10) (.shared 4) (.shared 4)) ==
  "S[10, 10]"
#guard refusedWith (opensBlocks (openedBlock (.shared 8) 10) (openedBlock (.shared 9) 20) (.shared 4) (.shared 4))
  (.declarationConflict .opens)
-- A block written in an open target is compared by its declaration identity, and is itself held to the
-- rule: two blocks of one declaration with different members are refused for their own declarations,
-- whatever view tokens they and their openers carry (the first formerly `(10, 20)`).
#guard refusedWith (opensBlocks (openedBlock (.sharedView 8 1) 10) (openedBlock (.sharedView 8 2) 20)
  (.sharedView 4 3) (.sharedView 4 4)) (.declarationConflict .declarations)
#guard refusedWith (opensBlocks (openedBlock (.sharedView 8 1) 10) (openedBlock (.sharedView 8 2) 20)
  (.sharedView 4 3) (.sharedView 4 3)) (.declarationConflict .declarations)

/-! ## 2. One body -/

/-- HP-42b as the encoder writes it, with the declaration identities of `A` (returning 10) and `B`
    (returning 20) as parameters. The encoder's identities are `.shared 0` for both: `B` is a record
    copy of `A`. HP-42e, a newly constructed `B`, is the same program with no identities. -/
def bodyWitness (a b : PropertyIdentity) : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some a) (alg [] [] [] [.num 10])), privateProp "B" (Algorithm.withDeclarationId (some b) (alg [] [] [] [.num 20]))] [.resolve "A", .resolve "B"]))

-- The copy that keeps A's declaration is refused before evaluation, with the C# message.
#guard refusedWith (bodyWitness (.shared 0) (.shared 0)) (.declarationConflict .output)
#guard observe (bodyWitness (.shared 0) (.shared 0)) ==
  "refused: algorithms that share one declaration identity differ in their output rows; one algorithm declaration must " ++
    "denote one written body: give the changed copy a fresh declaration identity (construct a new algorithm " ++
    "instead of copying one and changing its output rows)"
-- A fresh declaration gives `(10, 20)`.
#guard observe (bodyWitness (.shared 0) (.shared 1)) == "S[10, 20]"
-- View tokens do not separate bodies.
#guard refusedWith (bodyWitness (.sharedView 0 1) (.sharedView 0 2)) (.declarationConflict .output)
-- A repeated body under one declaration is admitted, `(10, 10)`.
def repeatedBody : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10]))] [.resolve "A", .resolve "B"])
#guard observe repeatedBody == "S[10, 10]"

-- The parameters (HP-42c) and the branches (HP-42d), the first differing part named.
def parameterCopy : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.param "x"])),
    privateProp "G" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["y"] [] [] [.param "x"]))]
    [.call (.resolve "F") [.num 1], .call (.resolve "G") [.num 1]])
#guard refusedWith parameterCopy (.declarationConflict .parameters)
def branchCopy : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (Algorithm.withDeclarationId (some (.shared 0))
      (.conditional none [] [⟨.litInt 0, alg [] [] [] [.num 10]⟩, ⟨.bind "x", alg [] [] [] [.num 20]⟩])),
    privateProp "G" (Algorithm.withDeclarationId (some (.shared 0)) (.conditional none [] [⟨.bind "x", alg [] [] [] [.num 30]⟩]))]
    [.call (.resolve "F") [.num 0], .call (.resolve "G") [.num 0]])
#guard refusedWith branchCopy (.declarationConflict .branches)

-- One body with two lists of own declarations (HP-42h): the own declarations are part of the written
-- declaration, under two view tokens too (formerly `(1, 2)`).
def ownDeclarations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 1 1))
      (alg [] [] [privateProp "P" (alg [] [] [] [.num 1])] [.resolve "P"])),
    privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 1 2))
      (alg [] [] [privateProp "P" (alg [] [] [] [.num 2])] [.resolve "P"]))] [.resolve "A", .resolve "B"])
#guard refusedWith ownDeclarations (.declarationConflict .declarations)
-- One declaration under two parents (HP-42g): the parent is no part of the written declaration, so the
-- two occurrences return two values.
def twoOwners : Expr :=
  .algorithmExpr (alg [] [] [
    privateProp "A" (alg [] [] [privateProp "V" (alg [] [] [] [.num 10]),
      privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))] [.resolve "S"]),
    privateProp "B" (alg [] [] [privateProp "V" (alg [] [] [] [.num 20]),
      privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))] [.resolve "S"])]
    [.resolve "A", .resolve "B"])
#guard observe twoOwners == "S[10, 20]"

/-! ## 3. Precedence -/

-- The open list before a body part: `H` opens R and reads Y.
def bothRules : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "X" (alg [] [] [] [.num 10])] []),
    privateProp "R" (alg [] [] [publicProp "Y" (alg [] [] [] [.num 20])] []),
    privateProp "G" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "L"] [] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "R"] [] [.resolve "Y"]))]
    [.resolve "G", .resolve "H"])
#guard verdict bothRules == some (.declarationConflict .opens)
-- The own declarations before the open list: G and H also present different own declarations.
def ownerViewAndOpens : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "X" (alg [] [] [] [.num 10])] []),
    privateProp "R" (alg [] [] [publicProp "X" (alg [] [] [] [.num 20])] []),
    privateProp "G" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "L"] [privateProp "P" (alg [] [] [] [.num 1])] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "R"] [privateProp "Q" (alg [] [] [] [.num 1])] [.resolve "X"]))]
    [.resolve "G", .resolve "H"])
#guard verdict ownerViewAndOpens == some (.declarationConflict .declarations)
-- An alias's target first: two aliases of one declaration with different targets beside the body
-- conflict.
def aliasAndBody : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2]),
    privateProp "P" (.alias none [] [] (.resolve "C") (some (.shared 3))),
    privateProp "Q" (.alias none [] [] (.resolve "D") (some (.shared 3))),
    privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 20]))]
    [.resolve "A", .resolve "B"])
#guard verdict aliasAndBody == some (.declarationConflict (.aliasTarget "C" "D"))
-- The internal operation rule before a body part: a held internal step beside the body conflict.
def internalStepAndBody : Expr :=
  .algorithmExpr (alg [] [] [{ name := "S", alg := .builtin .mappedBuiltin, isPublic := false },
    privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 20]))]
    [.resolve "A", .resolve "B"])
#guard verdict internalStepAndBody == some (.internalOperation .mapElement)
-- The own declarations before the internal operation rule: the held step beside two lists of own
-- declarations (`P` and `Q`, which differ on the tree as written; identification would also give two
-- unmarked `P` blocks two declarations).
def internalStepAndDeclarations : Expr :=
  .algorithmExpr (alg [] [] [{ name := "S", alg := .builtin .mappedBuiltin, isPublic := false },
    privateProp "A" (Algorithm.withDeclarationId (some (.shared 1))
      (alg [] [] [privateProp "P" (alg [] [] [] [.num 1])] [.resolve "P"])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 1))
      (alg [] [] [privateProp "Q" (alg [] [] [] [.num 1])] [.resolve "P"]))]
    [.resolve "A", .resolve "B"])
#guard verdict internalStepAndDeclarations == some (.declarationConflict .declarations)
#guard refusedWith internalStepAndDeclarations (.declarationConflict .declarations)
-- The walk after: an explicit parameter list without output beside the body conflict.
def bodyAndWalk : Expr :=
  .algorithmExpr (alg [] [] [privateProp "W" (.mk none [ParameterPattern.sequenceValue []] [] [] []),
    privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 20]))]
    [.resolve "A", .resolve "B"])
#guard verdict bodyAndWalk == some (.declarationConflict .output)
#guard (verdict (.algorithmExpr (alg [] [] [privateProp "W" (.mk none [ParameterPattern.sequenceValue []] [] [] [])] [.num 0]))).isSome

/-! ## 4. Lean-only malformed inputs -/

-- A C# record copy cannot change an algorithm's kind, so one declaration holding an algorithm with
-- output rows and a clause family is Lean-only.
def kindPair (familyFirst : Bool) : Expr :=
  let rows := Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.num 10])
  let family := Algorithm.withDeclarationId (some (.shared 0)) (.conditional none [] [⟨.bind "x", alg [] [] [] [.num 10]⟩])
  .algorithmExpr (alg [] [] [privateProp "F" (if familyFirst then family else rows),
    privateProp "G" (if familyFirst then rows else family)] [.call (.resolve "F") [.num 0]])
#guard refusedWith (kindPair false) (.declarationConflict (.kind .algorithm .family))
#guard refusedWith (kindPair true) (.declarationConflict (.kind .family .algorithm))
-- The rule judges the identified tree, where an unmarked block has a fresh identity at every position.
-- An explicit declaration repeated with an UNMARKED block in its row is two written bodies; the encoder
-- marks every algorithm under a repeated object, so it writes the marked form, which is one body.
def repeatedHolder (nested : Algorithm) : Expr :=
  let holder := Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.call (.algorithmExpr nested) []])
  .algorithmExpr (alg [] [] [privateProp "A" holder, privateProp "B" holder] [.resolve "A", .resolve "B"])
#guard refusedWith (repeatedHolder (alg [] [] [] [.num 1])) (.declarationConflict .output)
#guard observe (repeatedHolder (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [.num 1]))) == "S[1, 1]"

end KatLangTests.DeclarationStructure
