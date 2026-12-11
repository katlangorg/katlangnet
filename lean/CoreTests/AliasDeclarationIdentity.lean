import KatLang
import CoreTests.Common

/-!
FWD-03, the one declaration rule on callable aliases (owner decision of 2026-12-10, option B-2): one
declaration identity is one written declaration, so a host-built tree that holds two aliases of ONE
declaration identity which differ in their written target, their kind, their own `open` targets or
their own declarations is refused before evaluation (`declarationViolation?`), wherever the two are
declared. The fixtures are the encoder's view of C# host graphs: a record copy (`with`) keeps its
declaration, so the encoder gives both the original and the copy one `shared` identity; a newly
constructed alias gets its own.

The SYN witnesses: `A` points to `R.m`, and the host builds `R` by copying `A` and changing its
target to `C`. Without the rule, the bare read of `A` returned `5` in C# (the static-end memo took
`R`'s binding for `A`'s) and reported an alias cycle in Lean (the chase read `R` as a revisit of
`A`). Both engines refuse every variant at admission; giving `R` a fresh identity (SYN_C1) admits it.
The executable C# correspondence is HP-34, HP-36, HP-37 and HP-38 in the generated
`CoreTests/HostParentDifferential.lean`; the C# tests are `DeclarationAdmissionTests`; the laws are
§ 5 of `KatLangArityLaws/AdmittedSet.lean`. § 4 covers an alias's other parts: kind, own `open`
targets and own declarations. § 5 replays the copies of one declaration under the open walk, HP-38: a
copy whose lists were rebuilt with the same contents is the same declaration and one open provider.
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
  | .error v => v == .declarationConflict (.aliasTarget "R.m" "C") &&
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
-- Distinct declaring levels: one declaration with the same target in a nested level is one declaration
-- under two parents.
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" aliasB, privateProp "C" five,
  privateProp "L" (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C") (some (.shared 3)))] [resolve "A"])]
  [resolve "A" + resolve "L"])) (.atom 10)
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

-- A declaring level is no boundary: one declaration with a different target in a nested level is
-- refused (formerly 14).
#guard refusedWith (.algorithmExpr (alg [] [] [privateProp "A" aliasB, privateProp "C" five,
  privateProp "D" (alg [] [] [] [num 9]),
  privateProp "L" (alg [] [] [privateProp "A" (.alias none [] [] (resolve "D") (some (.shared 3)))] [resolve "A"])]
  [resolve "A" + resolve "L"])) (aliasDeclarationConflictMessage "C" "D")
-- A view token separates nothing (`PropertyIdentity.callableDeclaration` erases it): one declaration
-- under two tokens with different targets conflicts in its targets; with one target it is one
-- declaration, under two tokens as under one (Lean-only).
#guard refusedWith (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C") (some (.sharedView 7 1))),
  privateProp "B" (.alias none [] [] (resolve "D") (some (.sharedView 7 2))), privateProp "C" five,
  privateProp "D" (alg [] [] [] [num 9])] [resolve "A"])) (aliasDeclarationConflictMessage "C" "D")
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C") (some (.sharedView 7 1))),
  privateProp "B" (.alias none [] [] (resolve "C") (some (.sharedView 7 2))), privateProp "C" five]
  [resolve "A" + resolve "B"])) (.atom 10)
#guard returns (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (resolve "C") (some (.sharedView 7 1))),
  privateProp "B" (.alias none [] [] (resolve "C") (some (.sharedView 7 1))), privateProp "C" five]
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
/-- `five` with its declaration, its member and its member's slot marked, as the encoder marks
    everything under a repeated object. -/
def markedFive : Algorithm :=
  (alg [] [] [{ publicProp "q" ((alg [] [] [] [num 7]).withDeclarationId (some (.shared 14))) with
    identity := some (.shared 14) }] [num 5]).withDeclarationId (some (.shared 13))
/-- Two aliases of one declaration whose target is the block `{ public m = member ⏎ 0 }.m`, the block
    one declaration (`shared 11`). -/
def blockTargets (member : Algorithm) : Expr :=
  let target : Expr := .dotMember (.algorithmExpr
    ((alg [] [] [publicProp "m" member] [num 0]).withDeclarationId (some (.shared 11)))) "m" (resolve "m") none
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] target (some (.shared 12))),
    privateProp "B" (.alias none [] [] target (some (.shared 12)))] [resolve "A" + resolve "B"])
-- A block written in a target is compared by its declaration identity, and is itself held to the
-- rule: marked throughout, the repeated block is one written declaration.
#guard returns (blockTargets markedFive) (.atom 10)
-- An unmarked block is a fresh declaration at each position, so a repeated block that holds one is
-- two written declarations: a raw tree must mark the blocks under a repeated declaration.
#guard refusedWith (blockTargets five) (declarationConflictMessage .declarations)

/-! ## No declaring context separates two occurrences: expression roots, owners, open heads, modules -/

#guard refusedWith (.listLiteral [.algorithmExpr aliasA, .algorithmExpr copiedR]) synMessage
#guard refusedWith (.listLiteral [
  .algorithmExpr (.alias none [] [] (num 1) (some (.shared 100))),
  .algorithmExpr (.alias none [] [] (.stringLiteral "two") (some (.shared 100)))])
  (aliasDeclarationConflictMessage "(num)" "(stringLiteral)")

def ownerOf (d : Nat) (a : Algorithm) : Algorithm :=
  (alg [] [] [] [.algorithmExpr a]).withDeclarationId (some (.shared d))
-- Under one owner declaration and under two (formerly admitted).
#guard refusedWith (.listLiteral [.algorithmExpr (ownerOf 101 aliasA), .algorithmExpr (ownerOf 101 copiedR)]) synMessage
#guard refusedWith (.listLiteral [.algorithmExpr (ownerOf 101 aliasA), .algorithmExpr (ownerOf 102 copiedR)]) synMessage

def openHolder (a : Algorithm) : Expr :=
  .algorithmExpr (alg [] [.algorithmExpr a] [] [num 0])
def host (n : Nat) : ScopeCtx := .mk none [] [] [] [] [] none (some (.host n))

-- As two open heads, under one host level and under two, and as an open head beside a member of the
-- level (the last two formerly admitted, `0`).
#guard refusedWith (.listLiteral [openHolder aliasA, openHolder copiedR]) synMessage
#guard refusedWith (.listLiteral [openHolder (aliasA.withParent (some (host 1))),
  openHolder (copiedR.withParent (some (host 1)))]) synMessage
#guard refusedWith (.algorithmExpr (alg [] [.algorithmExpr (aliasA.withParent (some (host 1))),
  .algorithmExpr (copiedR.withParent (some (host 2)))] [] [num 0])) synMessage
#guard refusedWith (.algorithmExpr (alg [] [.algorithmExpr aliasA] [privateProp "R" copiedR] [num 0])) synMessage
#guard refusedWith (.listLiteral [
  .algorithmExpr (alg [] [] [privateProp "A" (aliasA.withDeclarationId (some (.module 1)))] [num 0]),
  .algorithmExpr (alg [] [] [privateProp "R" (copiedR.withDeclarationId (some (.module 1)))] [num 0])]) synMessage

-- Under parent levels that differ in their activation or their view token (both formerly admitted).
-- Public input identification clears runtime activations. The two calls of F above exercise real
-- activations.
def activatedOpen (n view : Nat) (a : Algorithm) : Expr :=
  openHolder (a.withParent (some (.mk none [] [] [] [] [] (some n) (some (.sharedView 40 view)))))
#guard refusedWith (.listLiteral [activatedOpen 1 1 aliasA, activatedOpen 1 1 copiedR]) synMessage
#guard declarationViolation? (.listLiteral [activatedOpen 1 1 aliasA, activatedOpen 2 1 copiedR]) ==
  some (.declarationConflict (.aliasTarget "R.m" "C"))
#guard declarationViolation? (.listLiteral [activatedOpen 1 1 aliasA, activatedOpen 1 2 copiedR]) ==
  some (.declarationConflict (.aliasTarget "R.m" "C"))


/-! ## 4. An alias's other parts: kind, own `open` targets, own declarations

Two aliases of one declaration with ONE written target `G` also agree on their kind, their own `open`
targets and their own declarations (`DeclarationField.aliasKind`, `aliasOpens`, `aliasDeclarations`).
A copy that changes one of them is refused at admission; a newly constructed alias (a fresh identity)
runs, and shows what the changed part decides. Lean expressions carry no source position: the
location-only control is C#'s (`DeclarationAdmissionTests`); the C# correspondence rows are HP-37. -/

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
def kindMessage : String := declarationConflictMessage (.aliasKind "G" true)

-- The kind decides where `A.X` looks for `X`: a transparent reference reads it among the target's
-- members (`G.X = 1`), a structural forwarding carrier among its own declarations. Switching a
-- copy of the reference into a carrier is refused; a fresh carrier runs and reads its own `X`, or
-- fails to find one.
#guard refusedWith (kindLevel (aliasG 20) (aliasG 20 false)) kindMessage
#guard refusedWith (kindLevel (aliasG 20 false) (aliasG 20)) (declarationConflictMessage (.aliasKind "G" false))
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
  (declarationConflictMessage (.aliasOpens "G"))
#guard returns (openLevel (aliasG 22 true [resolve "L1"]) (aliasG 22 true [resolve "L1"]))
  (.sequenceValue [.atom 1, .atom 1])
#guard returns (openLevel (aliasG 22 true [resolve "L1"]) (aliasG 23 true [resolve "L2"]))
  (.sequenceValue [.atom 1, .atom 2])

/-- An own member `X = v` whose algorithm is the declaration `m`. -/
def memberX (m v : Nat) (isPublic : Bool := true) : PropDef :=
  { name := "X", alg := (alg [] [] [] [num v]).withDeclarationId (some (.shared m)), isPublic := isPublic }

-- An exposed member: a carrier's own declarations are its members.
#guard refusedWith (kindLevel (aliasG 24 false [] [memberX 30 1]) (aliasG 24 false [] [memberX 31 2]))
  (declarationConflictMessage (.aliasDeclarations "G"))
#guard refusedWith (kindLevel (aliasG 24 false [] [memberX 30 1]) (aliasG 24 false [] [memberX 30 1 false]))
  (declarationConflictMessage (.aliasDeclarations "G"))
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

-- A declaring level is no boundary, and neither is a view token: the carrier copy in a nested level is
-- the same declaration with another kind (formerly `(1, 2)`).
#guard refusedWith (.algorithmExpr (alg [] [] [privateProp "G" (gWith 1), privateProp "A" ((aliasG 20).withDeclarationId (some (.sharedView 20 0))),
  privateProp "L" (alg [] [] [privateProp "G" (gWith 1),
    privateProp "B" ((aliasG 20 false [] [publicProp "X" (alg [] [] [] [num 2])]).withDeclarationId (some (.sharedView 20 1)))]
    [.dotMember (resolve "B") "X" (resolve "X") none])]
  [.dotMember (resolve "A") "X" (resolve "X") none, resolve "L"])) kindMessage

-- Refused before evaluation and publication: the pure check's violation, and the entry state
-- returned unchanged although a row would tick first.
#guard (match checkProgramAdmission ((identifyPropertyExpr (kindLevel (aliasG 20) (aliasG 20 false))).run' 0) with
  | .error v => v == .declarationConflict (.aliasKind "G" true) &&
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

/-! ## 5. Copies of one declaration under the open walk (HP-38)

A C# host may rebuild an equivalent ordered list while copying an alias or a block. The copy is the
same written declaration: the rule admits it, and opening the declaration and its copy opens ONE
provider (HP-38c, d, h). A copy that changes anything written is refused wherever it stands, with the
part that differs (HP-38a, b, e, k, m). The fixtures are the encoder's output for those C# host graphs
(`CoreTests/HostParentDifferential.lean`), and `AdmittedAliasViewReplayTests` checks that each is that
generated text. The encoder gives the occurrences of one written declaration one view token and a
changed copy another, which the rule reads as the same declaration, so a changed copy is refused for
its contents. The generated module pins each alias of
HP-38c and HP-38d read alone (HP-38i, HP-38j: 1, 1) and the fresh declarations of HP-38l (1, 2). -/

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

/-- The declaration identity of the root level's property `name`. -/
def declarationOf (e : Expr) (name : Ident) : Option PropertyIdentity :=
  (rootProperty? e name).bind (·.alg.declarationId)

/-- The own declarations of the root level's alias `name`. -/
def ownDeclarationsOf (e : Expr) (name : Ident) : List PropDef :=
  match rootProperty? e name with
  | some p => match p.alg with
    | .alias _ _ members _ _ _ => members
    | _ => []
  | none => []

/-- HP-38a: the root opens `A = { U }.N` and its copy `B = { U' }.N`, `U'` a copy of `U` (its
    declaration) that declares another `N`. -/
def targetBlockCopy : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) "N" none))))] [.resolve "X"])))

-- One block declaration, two lists of own declarations (formerly `ambiguousOpen X`).
#guard verdict targetBlockCopy == some (.declarationConflict .declarations)
#guard refusedWith targetBlockCopy (declarationConflictMessage .declarations)

/-- HP-38e: two readers open the aliases of HP-38a separately. -/
def targetBlockCopyReadAlone : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 7)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) "N" none)))), privateProp "Ra" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A"] [] [.resolve "X"])), privateProp "Rb" (Algorithm.withDeclarationId (some (.sharedView 7 6)) (alg [] [.resolve "B"] [] [.resolve "X"]))] [.resolve "Ra", .resolve "Rb"])))

-- Refused wherever the copy stands (formerly `(1, 2)`).
#guard verdict targetBlockCopyReadAlone == some (.declarationConflict .declarations)
#guard refusedWith targetBlockCopyReadAlone (declarationConflictMessage .declarations)

/-- HP-38c: `A = H.N` with its own `H = U`, and its copy `B` whose own-declaration list is rebuilt
    around the same `U`; the root opens `A` and `B` and reads `X`. -/
def rebuiltMemberList : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"]))

-- One written declaration: the encoder gives both occurrences one identity and their members the same
-- slots, and the rule admits them.
#guard verdict rebuiltMemberList == none
#guard declarationOf rebuiltMemberList "A" == some (.shared 3)
#guard declarationOf rebuiltMemberList "B" == some (.shared 3)
#guard reprStr (ownDeclarationsOf rebuiltMemberList "A") == reprStr (ownDeclarationsOf rebuiltMemberList "B")
-- `U` is one declaration under one declaring scope, so `X` has one provider (formerly `ambiguousOpen X`).
#guard returns rebuiltMemberList (.atom 1)

/-- HP-38d: `A = H.N` with its own `H = U` and its own `open Lib`, and its copy `B` whose opens list
    is rebuilt alike; the root holds `Lib = { public X = 9 }`, opens `A` and `B` and reads `X`. -/
def rebuiltOpenList : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 9])] [])] [.resolve "X"]))

#guard verdict rebuiltOpenList == none
#guard reprStr (ownDeclarationsOf rebuiltOpenList "A") == reprStr (ownDeclarationsOf rebuiltOpenList "B")
#guard returns rebuiltOpenList (.atom 1)

/-- HP-38h: `A = Lib` opening `Lib`, with no own declarations, and its copy `B` whose opens list is
    rebuilt alike; the root holds `Lib = { public X = 7 }`. -/
def rebuiltOpensNoMembers : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [.resolve "Lib"] [] (.resolve "Lib"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [.resolve "Lib"] [] (.resolve "Lib"))), privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 7])] [])] [.resolve "X"]))

#guard declarationOf rebuiltOpensNoMembers "A" == some (.shared 0)
#guard declarationOf rebuiltOpensNoMembers "B" == some (.shared 0)
#guard verdict rebuiltOpensNoMembers == none
#guard returns rebuiltOpensNoMembers (.atom 7)

/-- HP-38b: `A = H.N` with its own `H = U`, and its copy `B` with its own `H = U'`, a copy of `U` (its
    declaration) with another member `N`. -/
def bodyCopy : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 6)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 5)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"])))

-- The aliases' own declarations agree (`H` is one declaration in both); the holder `U` presents two
-- lists of own declarations (formerly `ambiguousOpen X`).
#guard aliasMemberListsAgree (ownDeclarationsOf bodyCopy "A") (ownDeclarationsOf bodyCopy "B")
#guard verdict bodyCopy == some (.declarationConflict .declarations)

/-- HP-38k: HP-38e's aliases with `U''`, a copy of `U` (its declaration) that also writes the row `0`;
    `Ra` and `Rb` each open one alias and read `X`. -/
def rowAddedCopy : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 7)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] [.num 0]))) "N" none)))), privateProp "Ra" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A"] [] [.resolve "X"])), privateProp "Rb" (Algorithm.withDeclarationId (some (.sharedView 7 6)) (alg [] [.resolve "B"] [] [.resolve "X"]))] [.resolve "Ra", .resolve "Rb"])))

-- The written target compares `U''` by its declaration, so the aliases agree; the block's own
-- declarations and its output rows differ, and its own declarations are compared first. Constructing
-- the block and the alias anew gives (1, 2) (HP-38l).
#guard hostTokenViolation? (identified rowAddedCopy) == none
#guard verdict rowAddedCopy == some (.declarationConflict .declarations)

/-- HP-38m: HP-38c's copy with its own-declaration list rebuilt around `H` = a holder constructed
    anew: the same contents under another declaration. -/
def freshMemberCopy : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 7 7)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 6)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 1]))] []))] []))] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"])))

-- The aliases differ in their own declarations: each holder is one written declaration, and the two
-- members are different declarations.
#guard verdict freshMemberCopy == some (.declarationConflict (.aliasDeclarations "H.N"))

end KatLangTests.AliasDeclarationIdentity
