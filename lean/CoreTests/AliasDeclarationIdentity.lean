import KatLang
import CoreTests.Common

/-!
FWD-03 alias declaration identities (owner decision of 2026-12-04, option B): a host-built tree in
which one declaring level holds two aliases of ONE declaration identity with DIFFERENT written
targets is refused before evaluation (`aliasDeclarationViolation?`, the last part of
`hostProvenanceViolation?`). The fixtures are the encoder's view of C# host graphs: a record copy
(`with`) keeps its declaration, so the encoder gives both the original and the copy one `shared`
identity; a newly constructed alias gets its own.

The SYN witnesses: `A` points to `R.m`, and the host builds `R` by copying `A` and changing its
target to `C`. Before the rule, the bare read of `A` returned `5` in C# (the static-end memo took
`R`'s binding for `A`'s) and reported an alias cycle in Lean (the chase read `R` as a revisit of
`A`). Both engines now refuse every variant at admission; giving `R` a fresh identity (SYN_C1)
admits it. The executable C# correspondence is HP-34 and HP-36 in the generated
`CoreTests/HostParentDifferential.lean`; the C# tests are `AliasDeclarationConflictAdmissionTests`;
the laws are § 5 of `KatLangArityLaws/AdmittedSet.lean` and, for the converse,
`KatLangArityLaws/AliasDeclarationConverse.lean`. § 4 covers the declaration fields the owner decision
of 2026-12-07 (option 2) adds: kind, own `open` targets and own declarations. § 5 replays the
admitted views of one alias declaration HP-38 (owner decision of 2026-12-09 on list storage, option
A): the field rule compares written contents, and rebuilding a nonempty list creates another view.
-/

namespace KatLangTests.AliasDeclarationIdentity
open KatLang

/-- `tick()`, called as the builtin itself. -/
def tick : Expr := .call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) []

/-- `{ public q = 7 ⏎ 5 }`. -/
def five : Algorithm := alg [] [] [publicProp "q" (alg [] [] [] [num 7])] [num 5]
/-- `C = { public m = five ⏎ 0 }`. -/
def holder : Algorithm := alg [] [] [publicProp "m" five] [num 0]
/-- A member `m` that is a structural carrier `{ G }` of an outputless `G`. -/
def carrierHolder : Algorithm :=
  alg [] [] [publicProp "m" (.alias none [] [] (resolve "G") none false),
    publicProp "G" (alg [] [] [privateProp "X" (alg [] [] [] [num 1])] [])] [num 0]
/-- A member `m` whose value ticks. -/
def tickHolder : Algorithm := alg [] [] [publicProp "m" (alg [] [] [] [tick])] [num 0]

/-- `A = R.m`, declaration `shared 1`. -/
def aliasA : Algorithm := .alias none [] [] (.dotMember (resolve "R") "m" (resolve "m") none) (some (.shared 1))
/-- SYN_W's `R`: a copy of `A` with the target `C`, keeping `A`'s declaration. -/
def copiedR : Algorithm := .alias none [] [] (resolve "C") (some (.shared 1))
/-- SYN_C1's `R`: a newly constructed alias `C`, its own declaration. -/
def freshR : Algorithm := .alias none [] [] (resolve "C") (some (.shared 2))

/-- The root level holding `A`, `R` and `C`, with the rows `rows`. -/
def prog (r c : Algorithm) (rows : List Expr) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" aliasA, privateProp "R" r, privateProp "C" c] rows)

/-- The same level as the body of `F(y)`, called once, with a property `P = A` read detached. -/
def inF (r : Algorithm) (row : Expr) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" aliasA, privateProp "R" r,
    privateProp "C" holder, privateProp "P" (alg [] [] [] [resolve "A"])] [row])] [.call (resolve "F") [num 1]])

/-- The refusal SYN_W's level reports: `A`'s target first, `R`'s second. -/
def synMessage : String := aliasDeclarationConflictMessage "R.m" "C"

def refusedWith (e : Expr) (message : String) : Bool :=
  match runResult e with
  | .error (.illegalInEval m) => m == message
  | _ => false

def returns (e : Expr) (expected : Result) : Bool :=
  match runResult e with
  | .ok r => reprStr r == reprStr expected
  | .error _ => false

def fails (e : Expr) (check : Error → Bool) : Bool :=
  match runResult e with
  | .error err => check err
  | .ok _ => false

/-! ## 1. SYN_W and its variants are refused at admission; SYN_C1 and its variants run -/

-- SYN_W: the bare read (formerly 5 in C#, an alias cycle in Lean). SYN_C1: 5.
#guard refusedWith (prog copiedR holder [resolve "A"]) synMessage
#guard returns (prog freshR holder [resolve "A"]) (.atom 5)
-- Invocation, member read and arithmetic.
#guard refusedWith (prog copiedR holder [.call (resolve "A") []]) synMessage
#guard returns (prog freshR holder [.call (resolve "A") []]) (.atom 5)
#guard refusedWith (prog copiedR holder [.dotMember (resolve "A") "q" (resolve "q") none]) synMessage
#guard returns (prog freshR holder [.dotMember (resolve "A") "q" (resolve "q") none]) (.atom 7)
#guard refusedWith (prog copiedR holder [resolve "A" + num 1]) synMessage
#guard returns (prog freshR holder [resolve "A" + num 1]) (.atom 6)
-- A structural carrier at the end of the chase, read bare and spread: refused; fresh, the
-- carrier's own missing output.
#guard refusedWith (prog copiedR carrierHolder [resolve "A"]) synMessage
#guard fails (prog freshR carrierHolder [resolve "A"]) innermostIsMissingOutput
#guard refusedWith (prog copiedR carrierHolder [.listLiteral [.sequenceSpread (resolve "A")]]) synMessage
#guard fails (prog freshR carrierHolder [.listLiteral [.sequenceSpread (resolve "A")]]) innermostIsMissingOutput
-- Publication-sensitive: `A(), C.m` over a ticking member publishes one owner when admitted.
#guard refusedWith (prog copiedR tickHolder [.call (resolve "A") [], .dotMember (resolve "C") "m" (resolve "m") none])
  synMessage
#guard returns (prog freshR tickHolder [.call (resolve "A") [], .dotMember (resolve "C") "m" (resolve "m") none])
  (.sequenceValue [.atom 1, .atom 1])
-- Inside an activation, attached (a row reads `A`) and detached (the property `P = A`).
#guard refusedWith (inF copiedR (resolve "A")) synMessage
#guard refusedWith (inF copiedR (resolve "P")) synMessage
#guard returns (inF freshR (resolve "A")) (.atom 5)
#guard returns (inF freshR (resolve "P")) (.atom 5)
-- The refusal is the pure check's, before evaluation: the violation with both target names, which
-- the admission boundary translates to the message.
#guard (match checkProgramAdmission ((identifyPropertyExpr (prog copiedR holder [resolve "A"])).run' 0) with
  | .error v => v == .aliasDeclarationConflict "R.m" "C" &&
      (match v.toError with
       | .illegalInEval m => m == synMessage
       | _ => false)
  | _ => false)
#guard (match (runResultM (prog copiedR tickHolder [.call (resolve "A") []])).runState EvalState.empty with
  | (.error (.illegalInEval m), s) => m == synMessage && reprStr s == reprStr EvalState.empty
  | _ => false)

/-! ## 2. Positive controls: a repeated identity alone is no conflict -/

/-- `B = C`, one declaration (`shared 3`). -/
def aliasB : Algorithm := .alias none [] [] (resolve "C") (some (.shared 3))
-- Consistent reuse: one alias object twice, and an equal copy (`with` without a target change).
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" aliasB, privateProp "B" aliasB,
  privateProp "C" five] [resolve "A" + resolve "B"])) (.atom 10)
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" aliasB,
  privateProp "B" (.alias none [] [] (resolve "C") (some (.shared 3))), privateProp "C" five]
  [resolve "A" + resolve "B"])) (.atom 10)
-- Distinct declaring levels: one declaration with a different target in a nested level.
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" aliasB, privateProp "C" five,
  privateProp "D" (alg [] [] [] [num 9]),
  privateProp "L" (alg [] [] [privateProp "A" (.alias none [] [] (resolve "D") (some (.shared 3)))] [resolve "A"])]
  [resolve "A" + resolve "L"])) (.atom 14)
-- Distinct activations: one level evaluated in two calls, each activation its own binding (its
-- `C` ticks once and `A + A` reads it twice: 1 + 1, then 2 + 2).
#guard returns (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" aliasB,
  privateProp "C" (alg [] [] [] [tick])] [resolve "A" + resolve "A"])]
  [Expr.call (resolve "F") [num 1] + Expr.call (resolve "F") [num 2]])) (.atom 6)
-- Separate evaluations: each run holds one of the two aliases.
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" aliasA, privateProp "R" freshR,
  privateProp "C" holder] [resolve "A"])) (.atom 5)
#guard returns (.algorithmExpr (alg [] [] [privateProp "R" copiedR, privateProp "C" holder] [resolve "R"])) (.atom 0)
-- Same spelling and target, different declarations; aliases without identities (as the source
-- surface builds them: identification gives each its own).
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C") (some (.shared 5))),
  privateProp "B" (.alias none [] [] (resolve "D") (some (.shared 6))), privateProp "C" five,
  privateProp "D" (alg [] [] [] [num 9])] [resolve "A" + resolve "B"])) (.atom 14)
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C")),
  privateProp "B" (.alias none [] [] (resolve "D")), privateProp "C" five,
  privateProp "D" (alg [] [] [] [num 9])] [resolve "A" + resolve "B"])) (.atom 14)

/-! ## 3. What one declaration covers -/

-- The opens/property-list view is erased (`PropertyIdentity.callableDeclaration`): two views of
-- one declaration with different targets conflict; with one target they agree.
#guard refusedWith (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C") (some (.sharedView 7 1))),
  privateProp "B" (.alias none [] [] (resolve "D") (some (.sharedView 7 2))), privateProp "C" five,
  privateProp "D" (alg [] [] [] [num 9])] [resolve "A"])) (aliasDeclarationConflictMessage "C" "D")
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C") (some (.sharedView 7 1))),
  privateProp "B" (.alias none [] [] (resolve "C") (some (.sharedView 7 2))), privateProp "C" five]
  [resolve "A" + resolve "B"])) (.atom 10)
-- Inline aliases of one level's rows are that level's.
#guard refusedWith (.algorithmExpr (alg [] [] [privateProp "C" five, privateProp "D" (alg [] [] [] [num 9])]
  [.algorithmExpr (.alias none [] [] (resolve "C") (some (.shared 8))),
   .algorithmExpr (.alias none [] [] (resolve "D") (some (.shared 8)))])) (aliasDeclarationConflictMessage "C" "D")
-- A clause family's branch bodies are the family's.
#guard refusedWith (.algorithmExpr (alg [] [] [privateProp "C" five, privateProp "D" (alg [] [] [] [num 9]),
  privateProp "K" (.conditional none [] [
    ⟨ .litInt 0, .alias none [] [] (resolve "C") (some (.shared 9)) ⟩,
    ⟨ .litInt 1, .alias none [] [] (resolve "D") (some (.shared 9)) ⟩])] [num 0]))
  (aliasDeclarationConflictMessage "C" "D")
-- A host-built parent scope level's members are that level's.
#guard refusedWith (.algorithmExpr (.mk (some (.mk none [] []
    [privateProp "A" (.alias none [] [] (resolve "C") (some (.shared 10))),
     privateProp "B" (.alias none [] [] (resolve "D") (some (.shared 10)))] [] [] none none)) [] [] [] [num 1]))
  (aliasDeclarationConflictMessage "C" "D")
-- A block written in a target is compared by its declaration identity.
#guard returns (.algorithmExpr (alg [] [] [
  privateProp "A" (.alias none [] [] (.dotMember (.algorithmExpr ((alg [] [] [publicProp "m" five] [num 0]).withDeclarationId (some (.shared 11)))) "m" (resolve "m") none) (some (.shared 12))),
  privateProp "B" (.alias none [] [] (.dotMember (.algorithmExpr ((alg [] [] [publicProp "m" five] [num 0]).withDeclarationId (some (.shared 11)))) "m" (resolve "m") none) (some (.shared 12)))]
  [resolve "A" + resolve "B"])) (.atom 10)

/-! ## Declaring contexts of expression roots, owner views, open heads and modules -/

#guard refusedWith (.listLiteral [.algorithmExpr aliasA, .algorithmExpr copiedR]) synMessage
#guard refusedWith (.listLiteral [
  .algorithmExpr (.alias none [] [] (num 1) (some (.shared 100))),
  .algorithmExpr (.alias none [] [] (.stringLiteral "two") (some (.shared 100)))])
  (aliasDeclarationConflictMessage "(num)" "(stringLiteral)")

def ownerOf (d : Nat) (a : Algorithm) : Algorithm :=
  (alg [] [] [] [.algorithmExpr a]).withDeclarationId (some (.shared d))
#guard refusedWith (.listLiteral [.algorithmExpr (ownerOf 101 aliasA), .algorithmExpr (ownerOf 101 copiedR)]) synMessage
#guard aliasDeclarationViolation? (.listLiteral [.algorithmExpr (ownerOf 101 aliasA),
  .algorithmExpr (ownerOf 102 copiedR)]) == none

def openHolder (a : Algorithm) : Expr :=
  .algorithmExpr (alg [] [.algorithmExpr a] [] [num 0])
def host (n : Nat) : ScopeCtx := .mk none [] [] [] [] [] none (some (.host n))

#guard refusedWith (.listLiteral [openHolder aliasA, openHolder copiedR]) synMessage
#guard refusedWith (.listLiteral [openHolder (aliasA.withParent (some (host 1))),
  openHolder (copiedR.withParent (some (host 1)))]) synMessage
#guard returns (.algorithmExpr (alg [] [.algorithmExpr (aliasA.withParent (some (host 1))),
  .algorithmExpr (copiedR.withParent (some (host 2)))] [] [num 0])) (.atom 0)
#guard returns (.algorithmExpr (alg [] [.algorithmExpr aliasA] [privateProp "R" copiedR] [num 0])) (.atom 0)
#guard refusedWith (.listLiteral [
  .algorithmExpr (alg [] [] [privateProp "A" (aliasA.withDeclarationId (some (.module 1)))] [num 0]),
  .algorithmExpr (alg [] [] [privateProp "R" (copiedR.withDeclarationId (some (.module 1)))] [num 0])]) synMessage

-- The prepared admission relation keeps the component view and activation. Public input
-- identification clears runtime activations. The two calls of F above exercise real activations.
def activatedOpen (n view : Nat) (a : Algorithm) : Expr :=
  openHolder (a.withParent (some (.mk none [] [] [] [] [] (some n) (some (.sharedView 40 view)))))
#guard refusedWith (.listLiteral [activatedOpen 1 1 aliasA, activatedOpen 1 1 copiedR]) synMessage
#guard (aliasDeclarationViolation? (.listLiteral [activatedOpen 1 1 aliasA, activatedOpen 2 1 copiedR])).isNone
#guard returns (.listLiteral [activatedOpen 1 1 aliasA, activatedOpen 1 2 copiedR]) (.listValue [.atom 0, .atom 0])


/-! ## 4. The declaration fields (owner decision of 2026-12-07, option 2)

Two aliases of one declaration in one declaring level with ONE written target `G` must also agree on
their kind, their own `open` targets and their own declarations (`aliasDeclarationFieldViolation?`,
after the host provenance check). A copy that changes one of them is refused at admission; a newly
constructed alias (a fresh identity) runs, and shows what the changed field decides. Lean
expressions carry no source position: the location-only control is C#'s
(`AliasDeclarationFieldAdmissionTests`); the C# correspondence rows are HP-37. -/

/-- `G = { public X = v ⏎ 0 }`. -/
def gWith (v : Nat) : Algorithm := alg [] [] [publicProp "X" (alg [] [] [] [num v])] [num 0]
/-- `A.X` and `B.X`. -/
def readsX : List Expr :=
  [.dotMember (resolve "A") "X" (resolve "X") none, .dotMember (resolve "B") "X" (resolve "X") none]
/-- An alias `G` of the declaration `d`. -/
def aliasG (d : Nat) (reference : Bool := true) (opens : List Expr := []) (props : List PropDef := []) : Algorithm :=
  .alias none opens props (resolve "G") (some (.shared d)) reference
/-- The level holding `G = { public X = 1 }`, `A` and `B`, reading `A.X` and `B.X`. -/
def kindLevel (a b : Algorithm) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (gWith 1), privateProp "A" a, privateProp "B" b] readsX)
/-- The kind conflict's message, the first alias a transparent reference. -/
def kindMessage : String := aliasDeclarationFieldConflictMessage "G" (.kind true)

-- The kind decides where `A.X` looks for `X`: a transparent reference reads it among the target's
-- members (`G.X = 1`), a structural forwarding carrier among its own declarations. Switching a
-- copy of the reference into a carrier is refused; a fresh carrier runs and reads its own `X`, or
-- fails to find one.
#guard refusedWith (kindLevel (aliasG 20) (aliasG 20 false)) kindMessage
#guard refusedWith (kindLevel (aliasG 20 false) (aliasG 20)) (aliasDeclarationFieldConflictMessage "G" (.kind false))
#guard returns (kindLevel (aliasG 20) (aliasG 20)) (.sequenceValue [.atom 1, .atom 1])
#guard fails (kindLevel (aliasG 20) (aliasG 21 false)) (innermostIsUnknownName "X")
#guard returns (kindLevel (aliasG 20) (aliasG 21 false [] [publicProp "X" (alg [] [] [] [num 2])]))
  (.sequenceValue [.atom 1, .atom 2])

/-- `L = { public G = { public X = v ⏎ 0 } ⏎ 0 }`, a library an alias can open. -/
def library (v : Nat) : Algorithm := alg [] [] [publicProp "G" (gWith v)] [num 0]
/-- The level holding `L1`, `L2`, `A` and `B` but no `G`: each alias finds `G` through its own opens. -/
def openLevel (a b : Algorithm) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L1" (library 1), privateProp "L2" (library 2),
    privateProp "A" a, privateProp "B" b] readsX)

-- A lookup-relevant open: the alias's own `open` decides which `G` its target names.
#guard refusedWith (openLevel (aliasG 22 true [resolve "L1"]) (aliasG 22 true [resolve "L2"]))
  (aliasDeclarationFieldConflictMessage "G" .opens)
#guard returns (openLevel (aliasG 22 true [resolve "L1"]) (aliasG 22 true [resolve "L1"]))
  (.sequenceValue [.atom 1, .atom 1])
#guard returns (openLevel (aliasG 22 true [resolve "L1"]) (aliasG 23 true [resolve "L2"]))
  (.sequenceValue [.atom 1, .atom 2])

/-- An own member `X = v` whose algorithm is the declaration `m`. -/
def memberX (m v : Nat) (isPublic : Bool := true) : PropDef :=
  { name := "X", alg := (alg [] [] [] [num v]).withDeclarationId (some (.shared m)), isPublic := isPublic }

-- An exposed member: a carrier's own declarations are its members.
#guard refusedWith (kindLevel (aliasG 24 false [] [memberX 30 1]) (aliasG 24 false [] [memberX 31 2]))
  (aliasDeclarationFieldConflictMessage "G" .declarations)
#guard refusedWith (kindLevel (aliasG 24 false [] [memberX 30 1]) (aliasG 24 false [] [memberX 30 1 false]))
  (aliasDeclarationFieldConflictMessage "G" .declarations)
#guard returns (kindLevel (aliasG 24 false [] [memberX 30 1]) (aliasG 24 false [] [memberX 30 1]))
  (.sequenceValue [.atom 1, .atom 1])
#guard returns (kindLevel (aliasG 24 false [] [memberX 30 1]) (aliasG 25 false [] [memberX 31 2]))
  (.sequenceValue [.atom 1, .atom 2])

-- Owner depths participate only in a captured member's accessibility check.
#guard (let x := memberX 30 1
  returns (kindLevel (aliasG 24 false [] [x])
    (aliasG 24 false [] [{ x with requiredOwnerDepths := some [("unused", some 3)] }]))
    (.sequenceValue [.atom 1, .atom 1]))
#guard (let x := { memberX 30 1 with exposure := .localConditional }
  aliasMembersAgree x { x with requiredOwnerDepths := some [("unused", some 3)] })
#guard (let x := { memberX 30 1 with exposure := .localCapturedAncestorParams [] }
  aliasMembersAgree x { x with requiredOwnerDepths := some [] })
#guard (let x := { memberX 30 1 with exposure := .localCapturedAncestorParams ["n"] }
  !(aliasMembersAgree x { x with requiredOwnerDepths := some [] }))

-- Distinct declaring levels: the carrier copy in a nested level is another binding. Its two
-- property lists require separate component tokens even across those levels.
#guard returns (.algorithmExpr (alg [] [] [privateProp "G" (gWith 1), privateProp "A" ((aliasG 20).withDeclarationId (some (.sharedView 20 0))),
  privateProp "L" (alg [] [] [privateProp "G" (gWith 1),
    privateProp "B" ((aliasG 20 false [] [publicProp "X" (alg [] [] [] [num 2])]).withDeclarationId (some (.sharedView 20 1)))]
    [.dotMember (resolve "B") "X" (resolve "X") none])]
  [.dotMember (resolve "A") "X" (resolve "X") none, resolve "L"])) (.sequenceValue [.atom 1, .atom 2])

-- Refused before evaluation and publication: the pure check's violation, and the entry state
-- returned unchanged although a row would tick first.
#guard (match checkProgramAdmission ((identifyPropertyExpr (kindLevel (aliasG 20) (aliasG 20 false))).run' 0) with
  | .error v => v == .aliasDeclarationFieldConflict "G" (.kind true) &&
      (match v.toError with
       | .illegalInEval m => m == kindMessage
       | _ => false)
  | _ => false)
#guard (match (runResultM (.algorithmExpr (alg [] [] [privateProp "G" (gWith 1), privateProp "A" (aliasG 20),
    privateProp "B" (aliasG 20 false)] (tick :: readsX)))).runState EvalState.empty with
  | (.error (.illegalInEval m), s) => m == kindMessage && reprStr s == reprStr EvalState.empty
  | _ => false)
-- A copy that changes its target and its kind reports the target first.
#guard refusedWith (.algorithmExpr (alg [] [] [privateProp "G" (gWith 1), privateProp "H" (gWith 2),
  privateProp "A" (aliasG 20), privateProp "B" (.alias none [] [] (resolve "H") (some (.shared 20)) false)] readsX))
  (aliasDeclarationConflictMessage "G" "H")

/-! ## 5. Admitted views of one alias declaration (HP-38; owner decision of 2026-12-09 on list storage, option A)

The field rule compares an alias's own `open` targets and own declarations by their WRITTEN CONTENTS:
a C# host may rebuild an equivalent ordered list while copying an alias, and allocating a list is no
alias declaration conflict. A rebuilt nonempty list creates another view. C# compares nonempty
lists by reference (`Evaluator.IsSameDeclaringLevel`) and the encoder distinguishes those views
with distinct tokens. If the views reach providers in distinct declaring scopes
(`sameDeclaringScope`, `resolveAllOpens`), opening both makes the shared name ambiguous even when
their values agree. Both views in HP-38h reach the same provider. The encoder numbers an owned slot
in its declaring context, and the field rule compares no slot identity. The fixtures are the
encoder's output for C# host graphs HP-38a through HP-38e, h, k and m
(`CoreTests/HostParentDifferential.lean`), and
`AdmittedAliasViewReplayTests` checks that each is that generated text; HP-38b takes the view token
of its copy `U'` as a parameter. The generated module pins each view of HP-38c and HP-38d read alone
(HP-38i, HP-38j: 1, 1) and the fresh declarations of HP-38l (1, 2). -/

/-- The program the public run judges, identified as `withAdmittedProgram` identifies it. -/
def identified (e : Expr) : Expr := (identifyPropertyExpr e).run' 0

/-- The public admission verdict of a program, without a run. -/
def verdict (e : Expr) : Option AdmissionViolation :=
  match checkProgramAdmission (identified e) with
  | .error v => some v
  | .ok _ => none

/-- The root level's property `name`. -/
def rootProperty? (e : Expr) (name : Ident) : Option PropDef :=
  match e with
  | .algorithmExpr (.mk _ _ _ props _ _) => props.find? (·.name == name)
  | _ => none

/-- The declaration identity, with its view token, of the root level's property `name`. -/
def declarationOf (e : Expr) (name : Ident) : Option PropertyIdentity :=
  (rootProperty? e name).bind (·.alg.declarationId)

/-- The own declarations of the root level's alias `name`. -/
def ownDeclarationsOf (e : Expr) (name : Ident) : List PropDef :=
  match rootProperty? e name with
  | some p => match p.alg with
    | .alias _ _ members _ _ _ => members
    | _ => []
  | none => []

/-- Whether the innermost error is `ambiguousOpen` for `name` from `providers`, in order. -/
def innermostIsAmbiguousOpen (name : Ident) (providers : List String) : Error → Bool
  | .withContext _ inner => innermostIsAmbiguousOpen name providers inner
  | .ambiguousOpen n ps => n == name && ps == providers
  | _ => false

/-- HP-38a: the root opens two aliases whose target blocks share one written body. -/
def targetBlockCopyViews : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) "N" none))))] [.resolve "X"])))

#guard algorithmBodyViolation? (identified targetBlockCopyViews) == none
#guard verdict targetBlockCopyViews == none
#guard fails targetBlockCopyViews (innermostIsAmbiguousOpen "X" ["A", "B"])

/-- HP-38e: two readers open the target-block views separately. -/
def targetBlockCopyViewsReadAlone : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 7)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) "N" none)))), privateProp "Ra" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A"] [] [.resolve "X"])), privateProp "Rb" (Algorithm.withDeclarationId (some (.sharedView 7 6)) (alg [] [.resolve "B"] [] [.resolve "X"]))] [.resolve "Ra", .resolve "Rb"])))

#guard algorithmBodyViolation? (identified targetBlockCopyViewsReadAlone) == none
#guard verdict targetBlockCopyViewsReadAlone == none
#guard returns targetBlockCopyViewsReadAlone (.sequenceValue [.atom 1, .atom 2])


/-- HP-38c: `A = H.N` with its own `H = U`, and its copy `B` whose own-declaration list is rebuilt
    around the same `U`; the root opens `A` and `B` and reads `X`. -/
def rebuiltMemberList : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 5)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] []))] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 4)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 3) }] []))) with identity := some (.shared 2) }] []))] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"])))

-- Admitted through the field rule, and by every later rule.
#guard aliasDeclarationFieldViolation? (identified rebuiltMemberList) == none
#guard verdict rebuiltMemberList == none
-- The raw graphs differ: two view tokens, and `U`'s slots numbered in each view's context (`shared 0`
-- and `shared 1` under `A`, `shared 2` and `shared 3` under `B`). The written contents agree.
#guard declarationOf rebuiltMemberList "A" == some (.sharedView 3 3)
#guard declarationOf rebuiltMemberList "B" == some (.sharedView 3 4)
#guard reprStr (ownDeclarationsOf rebuiltMemberList "A") != reprStr (ownDeclarationsOf rebuiltMemberList "B")
#guard aliasMemberListsAgree (ownDeclarationsOf rebuiltMemberList "A") (ownDeclarationsOf rebuiltMemberList "B")
-- `U` is declared in two scopes, so `X` has two providers.
#guard fails rebuiltMemberList (innermostIsAmbiguousOpen "X" ["A", "B"])

/-- HP-38d: `A = H.N` with its own `H = U` and its own `open Lib`, and its copy `B` whose opens list
    is rebuilt alike; the root holds `Lib = { public X = 9 }`, opens `A` and `B` and reads `X`. -/
def rebuiltOpenList : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 6)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 4)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 5) }] []))) with identity := some (.shared 4) }] []))) with identity := some (.shared 3) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "Lib" (Algorithm.withDeclarationId (some (.sharedView 5 5)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 9]))] []))] [.resolve "X"])))

#guard aliasDeclarationFieldViolation? (identified rebuiltOpenList) == none
#guard verdict rebuiltOpenList == none
-- `H` is one property object, and the encoder marks its slot in each view's context. The field rule
-- compares no slot identity.
#guard (ownDeclarationsOf rebuiltOpenList "A").map (·.identity) == [some (.shared 0)]
#guard (ownDeclarationsOf rebuiltOpenList "B").map (·.identity) == [some (.shared 3)]
#guard aliasMemberListsAgree (ownDeclarationsOf rebuiltOpenList "A") (ownDeclarationsOf rebuiltOpenList "B")
#guard fails rebuiltOpenList (innermostIsAmbiguousOpen "X" ["A", "B"])

/-- HP-38h: `A = Lib` opening `Lib`, with no own declarations, and its copy `B` whose opens list is
    rebuilt alike; the root holds `Lib = { public X = 7 }`. -/
def rebuiltOpensNoMembers : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 3 4)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 0 1)) (.alias none [.resolve "Lib"] [] (.resolve "Lib"))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 0 2)) (.alias none [.resolve "Lib"] [] (.resolve "Lib"))), privateProp "Lib" (Algorithm.withDeclarationId (some (.sharedView 2 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (alg [] [] [] [.num 7]))] []))] [.resolve "X"])))

-- Two raw views, one observable provider: through either view `X` is the member of the root's `Lib`.
#guard declarationOf rebuiltOpensNoMembers "A" == some (.sharedView 0 1)
#guard declarationOf rebuiltOpensNoMembers "B" == some (.sharedView 0 2)
#guard verdict rebuiltOpensNoMembers == none
#guard returns rebuiltOpensNoMembers (.atom 7)

/-- HP-38b: `A = H.N` with its own `H = U`, and its copy `B` with its own `H = U'`, a copy of `U` (its
    declaration) with another member `N`. The encoder writes `.sharedView 2 5` for `U'`. -/
def bodyCopyViews (u : PropertyIdentity) : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 7)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 6)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some u) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"])))

-- The encoder's distinct views: admitted, and two providers.
#guard algorithmBodyViolation? (identified (bodyCopyViews (.sharedView 2 5))) == none
#guard verdict (bodyCopyViews (.sharedView 2 5)) == none
#guard fails (bodyCopyViews (.sharedView 2 5)) (innermostIsAmbiguousOpen "X" ["A", "B"])
-- Lean-only: `U'` under `U`'s view token presents a second property list for one view. The field rule
-- compares the members' algorithms by declaration and the body rule finds one body, so both admit it;
-- the owner view rule refuses it. No C# graph encodes this way.
#guard aliasDeclarationFieldViolation? (identified (bodyCopyViews (.sharedView 2 2))) == none
#guard algorithmBodyViolation? (identified (bodyCopyViews (.sharedView 2 2))) == none
#guard verdict (bodyCopyViews (.sharedView 2 2)) == some (.ownerViewConflict "sharedView 2 2")

/-- HP-38k: HP-38e's views with `U''`, a copy of `U` (its declaration) that also writes the row `0`;
    `Ra` and `Rb` each open one view and read `X`. -/
def rowAddedCopy : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 7)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] [.num 0]))) "N" none)))), privateProp "Ra" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A"] [] [.resolve "X"])), privateProp "Rb" (Algorithm.withDeclarationId (some (.sharedView 7 6)) (alg [] [.resolve "B"] [] [.resolve "X"]))] [.resolve "Ra", .resolve "Rb"])))

-- The written target compares `U''` by its declaration, so FWD-03 admits it, and so do the
-- declaration identity rules; the algorithm body rule refuses it for its output rows. Constructing
-- the block and the alias anew gives (1, 2) (HP-38l).
#guard hostProvenanceViolation? (identified rowAddedCopy) == none
#guard aliasDeclarationFieldViolation? (identified rowAddedCopy) == none
#guard declarationIdentityViolation? (identified rowAddedCopy) == none
#guard verdict rowAddedCopy == some (.algorithmBodyConflict .output)

/-- HP-38m: HP-38c's copy with its own-declaration list rebuilt around `H` = a holder constructed
    anew: the same contents under another declaration. -/
def freshMemberCopy : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 7 7)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 6)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 1]))] []))] []))] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"])))

-- An alias field conflict, not a body conflict: each holder is one body, and the members differ by
-- declaration.
#guard algorithmBodyViolation? (identified freshMemberCopy) == none
#guard declarationIdentityViolation? (identified freshMemberCopy) == none
#guard verdict freshMemberCopy == some (.aliasDeclarationFieldConflict "H.N" .declarations)

end KatLangTests.AliasDeclarationIdentity
