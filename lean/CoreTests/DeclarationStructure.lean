import KatLang
import CoreTests.Common

/-!
The declaration structure rules (owner decision of 2026-12-08, option 4): the public admission check
(`checkProgramAdmission`, after the declaration identity rules and the internal step rule and before
the walk) refuses a program whose written declaration structure disagrees with its declaration
identities, before evaluation or publication (`declarationStructureViolation?`).

1. THE OWNER VIEW OPEN RULE (`ownerOpensViolation?`): an owner view identifies one ordered list of
   written `open` targets. Two occurrences of one owner declaration whose open lists differ must carry
   distinct view tokens; an unmarked occurrence is a view of every marked one. C# distinguishes the views
   of one declaration by their component lists, and the encoder writes one view token per distinct
   view, so every encoded C# graph satisfies it.
2. THE ALGORITHM BODY RULE (`algorithmBodyViolation?`): one standalone algorithm declaration identifies
   one written body: its kind, then its parameter patterns and output rows, or its branches. Opens,
   own declarations and the parent are no part of the body.

Both compare written data; nothing is evaluated. In a program that breaks both, the open list conflict
is reported. The fixtures are the encoder's output for the C# host graphs HP-42a and HP-42b
(`CoreTests/HostParentDifferential.lean`) with their identities as parameters;
`AlgorithmBodyAdmissionTests` checks that each fixture, given the encoder's identities, is that
generated text. The frozen layer and the former outcomes are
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

/-! ## 1. The owner view open rule -/

/-- HP-42a as the encoder writes it, with the view identities of `G` and `H` as parameters: `L` and `R`
    declare `X` as 10 and 20, the view `G` of one owner declaration opens `L` and its copy `H` opens `R`,
    and the rows read `G` and `H`. The encoder's identities are `.sharedView 4 3` and `.sharedView 4 4`. -/
def opensWitness (g h : PropertyIdentity) : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 5)) (alg [] [] [privateProp "L" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 10]))] [])), privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 3 2)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 20]))] [])), privateProp "G" (Algorithm.withDeclarationId (some g) (alg [] [.resolve "L"] [] [.resolve "X"])), privateProp "H" (Algorithm.withDeclarationId (some h) (alg [] [.resolve "R"] [] [.resolve "X"]))] [.resolve "G", .resolve "H"])))

-- The encoder's distinct views read X through L and through R.
#guard verdict (opensWitness (.sharedView 4 3) (.sharedView 4 4)) == none
#guard observe (opensWitness (.sharedView 4 3) (.sharedView 4 4)) == "S[10, 20]"
-- Only the second view token replaced by the first: one view claims two open lists. Refused before
-- any lookup, with the owner's view.
#guard refusedWith (opensWitness (.sharedView 4 3) (.sharedView 4 3)) (.ownerOpensConflict "sharedView 4 3")
#guard observe (opensWitness (.sharedView 4 3) (.sharedView 4 3)) ==
  "refused: owner declaration sharedView 4 3 presents two different open lists without distinct view tokens; " ++
    "give each distinct view of the owner its own view token, or present one open list"
-- The conflicting unmarked declaration: both occurrences without a view token are one view.
#guard refusedWith (opensWitness (.shared 4) (.shared 4)) (.ownerOpensConflict "shared 4")
-- An unmarked occurrence is a view of every marked one, in either order.
#guard refusedWith (opensWitness (.sharedView 4 3) (.shared 4)) (.ownerOpensConflict "shared 4")
#guard refusedWith (opensWitness (.shared 4) (.sharedView 4 4)) (.ownerOpensConflict "sharedView 4 4")
-- Two owner declarations may open what they like.
#guard observe (opensWitness (.shared 4) (.shared 6)) == "S[10, 20]"
-- One view repeated with the same open list is legitimate sharing.
def sameOpens (g h : PropertyIdentity) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "X" (alg [] [] [] [.num 10])] []),
    privateProp "G" (Algorithm.withDeclarationId (some g) (alg [] [.resolve "L"] [] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some h) (alg [] [.resolve "L"] [] [.resolve "X"]))]
    [.resolve "G", .resolve "H"])
#guard observe (sameOpens (.sharedView 4 3) (.sharedView 4 3)) == "S[10, 10]"
#guard observe (sameOpens (.shared 4) (.shared 4)) == "S[10, 10]"
-- A literal block used as an open target carries its declared view.
def openedBlock (view : PropertyIdentity) (value : Int) : Expr :=
  .algorithmExpr (Algorithm.withDeclarationId (some view) (alg [] [] [publicProp "X" (alg [] [] [] [.num value])] []))
def opensBlocks (first second : Expr) (g h : PropertyIdentity) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (Algorithm.withDeclarationId (some g) (alg [] [first] [] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some h) (alg [] [second] [] [.resolve "X"]))]
    [.resolve "G", .resolve "H"])
#guard observe (opensBlocks (openedBlock (.shared 8) 10) (openedBlock (.shared 8) 10) (.shared 4) (.shared 4)) ==
  "S[10, 10]"
#guard refusedWith (opensBlocks (openedBlock (.shared 8) 10) (openedBlock (.shared 9) 20) (.shared 4) (.shared 4))
  (.ownerOpensConflict "shared 4")
#guard observe (opensBlocks (openedBlock (.sharedView 8 1) 10) (openedBlock (.sharedView 8 2) 20)
  (.sharedView 4 3) (.sharedView 4 4)) == "S[10, 20]"
#guard refusedWith (opensBlocks (openedBlock (.sharedView 8 1) 10) (openedBlock (.sharedView 8 2) 20)
  (.sharedView 4 3) (.sharedView 4 3)) (.ownerOpensConflict "sharedView 4 3")

/-! ## 2. The algorithm body rule -/

/-- HP-42b as the encoder writes it, with the declaration identities of `A` (returning 10) and `B`
    (returning 20) as parameters. The encoder's identities are `.shared 0` for both: `B` is a record
    copy of `A`. HP-42e, a newly constructed `B`, is the same program with no identities. -/
def bodyWitness (a b : PropertyIdentity) : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some a) (alg [] [] [] [.num 10])), privateProp "B" (Algorithm.withDeclarationId (some b) (alg [] [] [] [.num 20]))] [.resolve "A", .resolve "B"]))

-- The copy that keeps A's declaration is refused before evaluation, with the C# message.
#guard refusedWith (bodyWitness (.shared 0) (.shared 0)) (.algorithmBodyConflict .output)
#guard observe (bodyWitness (.shared 0) (.shared 0)) ==
  "refused: algorithms that share one declaration identity differ in their output rows; one algorithm declaration must " ++
    "denote one written body: give the changed copy a fresh declaration identity (construct a new algorithm " ++
    "instead of copying one and changing its output rows)"
-- A fresh declaration gives `(10, 20)`.
#guard observe (bodyWitness (.shared 0) (.shared 1)) == "S[10, 20]"
-- View tokens do not separate bodies: the views of one declaration hold one body.
#guard refusedWith (bodyWitness (.sharedView 0 1) (.sharedView 0 2)) (.algorithmBodyConflict .output)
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
#guard refusedWith parameterCopy (.algorithmBodyConflict .parameters)
def branchCopy : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (Algorithm.withDeclarationId (some (.shared 0))
      (.conditional none [] [⟨.litInt 0, alg [] [] [] [.num 10]⟩, ⟨.bind "x", alg [] [] [] [.num 20]⟩])),
    privateProp "G" (Algorithm.withDeclarationId (some (.shared 0)) (.conditional none [] [⟨.bind "x", alg [] [] [] [.num 30]⟩]))]
    [.call (.resolve "F") [.num 0], .call (.resolve "G") [.num 0]])
#guard refusedWith branchCopy (.algorithmBodyConflict .branches)

-- One body under two parents and two views (HP-42g, HP-42h, HP-42i): the parent, the opens and the own
-- declarations are no part of the body.
def ownDeclarations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 1 1))
      (alg [] [] [privateProp "P" (alg [] [] [] [.num 1])] [.resolve "P"])),
    privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 1 2))
      (alg [] [] [privateProp "P" (alg [] [] [] [.num 2])] [.resolve "P"]))] [.resolve "A", .resolve "B"])
#guard observe ownDeclarations == "S[1, 2]"
def twoOwners : Expr :=
  .algorithmExpr (alg [] [] [
    privateProp "A" (alg [] [] [privateProp "V" (alg [] [] [] [.num 10]),
      privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))] [.resolve "S"]),
    privateProp "B" (alg [] [] [privateProp "V" (alg [] [] [] [.num 20]),
      privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))] [.resolve "S"])]
    [.resolve "A", .resolve "B"])
#guard observe twoOwners == "S[10, 20]"

/-! ## 3. Precedence -/

-- The open list conflict before the body conflict: `H` opens R and reads Y.
def bothRules : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "X" (alg [] [] [] [.num 10])] []),
    privateProp "R" (alg [] [] [publicProp "Y" (alg [] [] [] [.num 20])] []),
    privateProp "G" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "L"] [] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "R"] [] [.resolve "Y"]))]
    [.resolve "G", .resolve "H"])
#guard verdict bothRules == some (.ownerOpensConflict "shared 4")
-- The declaration identity rules first: G and H also present different own declarations.
def ownerViewAndOpens : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [publicProp "X" (alg [] [] [] [.num 10])] []),
    privateProp "R" (alg [] [] [publicProp "X" (alg [] [] [] [.num 20])] []),
    privateProp "G" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "L"] [privateProp "P" (alg [] [] [] [.num 1])] [.resolve "X"])),
    privateProp "H" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [.resolve "R"] [privateProp "Q" (alg [] [] [] [.num 1])] [.resolve "X"]))]
    [.resolve "G", .resolve "H"])
#guard verdict ownerViewAndOpens == some (.ownerViewConflict "shared 4")
-- The alias declaration rule (FWD-03) first: two aliases of one declaration with different targets
-- beside the body conflict.
def aliasAndBody : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2]),
    privateProp "P" (.alias none [] [] (.resolve "C") (some (.shared 3))),
    privateProp "Q" (.alias none [] [] (.resolve "D") (some (.shared 3))),
    privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 20]))]
    [.resolve "A", .resolve "B"])
#guard verdict aliasAndBody == some (.aliasDeclarationConflict "C" "D")
-- The internal step rule first: a held internal step beside the body conflict.
def internalStepAndBody : Expr :=
  .algorithmExpr (alg [] [] [{ name := "S", alg := .builtin .mappedBuiltin, isPublic := false },
    privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 20]))]
    [.resolve "A", .resolve "B"])
#guard verdict internalStepAndBody == some .internalMapElement
-- The walk after: an explicit parameter list without output beside the body conflict.
def bodyAndWalk : Expr :=
  .algorithmExpr (alg [] [] [privateProp "W" (.mk none [ParameterPattern.sequenceValue []] [] [] []),
    privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])),
    privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 20]))]
    [.resolve "A", .resolve "B"])
#guard verdict bodyAndWalk == some (.algorithmBodyConflict .output)
#guard (verdict (.algorithmExpr (alg [] [] [privateProp "W" (.mk none [ParameterPattern.sequenceValue []] [] [] [])] [.num 0]))).isSome

/-! ## 4. Lean-only malformed inputs -/

-- A view token claimed for two open lists (§ 1) is never written by the encoder, which gives each
-- distinct C# view its own token. A C# record copy cannot change an algorithm's kind, so one
-- declaration holding an algorithm with output rows and a clause family is Lean-only too.
def kindPair (familyFirst : Bool) : Expr :=
  let rows := Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.num 10])
  let family := Algorithm.withDeclarationId (some (.shared 0)) (.conditional none [] [⟨.bind "x", alg [] [] [] [.num 10]⟩])
  .algorithmExpr (alg [] [] [privateProp "F" (if familyFirst then family else rows),
    privateProp "G" (if familyFirst then rows else family)] [.call (.resolve "F") [.num 0]])
#guard refusedWith (kindPair false) (.algorithmBodyConflict (.kind false))
#guard refusedWith (kindPair true) (.algorithmBodyConflict (.kind true))
-- The rules judge the identified tree, where an unmarked block has a fresh identity at every position.
-- An explicit declaration repeated with an UNMARKED block in its row is two written bodies; the encoder
-- marks every algorithm under a repeated object, so it writes the marked form, which is one body.
def repeatedHolder (nested : Algorithm) : Expr :=
  let holder := Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.call (.algorithmExpr nested) []])
  .algorithmExpr (alg [] [] [privateProp "A" holder, privateProp "B" holder] [.resolve "A", .resolve "B"])
#guard refusedWith (repeatedHolder (alg [] [] [] [.num 1])) (.algorithmBodyConflict .output)
#guard observe (repeatedHolder (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [.num 1]))) == "S[1, 1]"

end KatLangTests.DeclarationStructure
