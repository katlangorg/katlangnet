import KatLang
import CoreTests.Common

/-!
Lean's explicit identities under the one declaration rule (owner decision of 2026-12-10, option B-2):
the public admission check (`checkProgramAdmission`) refuses a hand-built program whose explicit
identities do not state one written declaration for every declaration identity, before evaluation or
publication (`declarationViolation?`). Two parts of the rule read them.

1. `DeclarationField.property`: one shared property identity denotes one property definition — the
   same name, visibility, exposure, owner metadata and declared algorithm, pre-wired under the same
   scope (`declarationMembersAgree`).
   Reusing the identity for the same property stays valid.
2. `DeclarationField.declarations`: every occurrence of one declaration presents one list of own
   declarations and, in one enclosing scope, writes each of them under one property slot
   (`memberSlotsDiffer`). A view token (`.sharedView`, `.moduleView`) separates nothing: every view of
   a declaration is that declaration, in the rule and in every key, and a changed copy takes a fresh
   declaration identity.

All compare declaration data only: no property is evaluated. A property identity conflict is reported
before a different list.

The fixtures are the fixed-activation runtime witness of
`docs/design/experiments/alias-scope-identity/ScopeIdentity.lean` § 2: `F(k)` declares two occurrences
`L` and `M` of one declaration, each with the slots `A` (exported) and `B` (local-only on `k`), and every
slot holds an alias whose row `Pick(tick()).Algorithm` selects `Ten` on its first establishment and
`Hun` on a second one. So `(10, 10)` is one binding cell and `(10, 100)` two. Without the rule the
unmarked permutation was admitted and read one cell for an exported and a local-only slot of
different lists, `(10, 10)`; `KatLangArityLaws/IdentityCoherenceAdmission.lean` keeps that former
outcome as its witness. The C# encoder marks one owner reached twice with one declaration identity
and shared slot identities, and numbers the own declarations of every occurrence of one written
declaration alike; the generated corpora (`CoreTests/HostParentDifferential.lean`) run the encoder's
actual output.
-/

namespace KatLangTests.DeclarationIdentityCoherence
open KatLang

/-! ## Fixtures (`ScopeIdentity.lean` § 2) -/

/-- The neutral value encoding of the experiment. -/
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

/-- One public run from the empty state: its neutral value (or the refusal message) and the number of
    binding cells it recorded. -/
def observe (e : Expr) : String × Nat :=
  match (runResultM e []).runState EvalState.empty with
  | (.ok value, state) => (neutral value, state.aliasCells.length)
  | (.error (.illegalInEval message), state) => ("refused: " ++ message, state.aliasCells.length)
  | (.error _, state) => ("err", state.aliasCells.length)

def row : Expr := .dotCall (.call (.resolve "Pick") [.call (.resolve "tick") []]) "Algorithm" none

def aliasOf (declaration : Nat) : Algorithm := .alias none [] [] row (some (.shared declaration))

/-- An occurrence of the declaration `owner`: slot `A` (exported) holds alias `first`, slot `B`
    (local-only on `k`) holds alias `second`; `a` and `b` are the slots' property identities (`none`:
    identification assigns fresh ones). -/
def view (first second : Nat) (owner : PropertyIdentity) (a b : Option PropertyIdentity) : Algorithm :=
  (alg [] []
    [{ privateProp "A" (aliasOf first) with identity := a },
     { privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (aliasOf second) with identity := b }]
    [.num 0]).withDeclarationId (some owner)

def library : List PropDef :=
  [ privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]),
    privateProp "Ten" (alg ["x"] [] [] [.binary .mul (.param "x") (.num 10)]),
    privateProp "Hun" (alg ["x"] [] [] [.binary .mul (.param "x") (.num 100)]),
    privateProp "Pick" (alg ["n"] [] [] [.call (.resolve "if")
      [.comparison (.param "n") [{ op := .eq, operand := .num 1 }],
       .call (.resolve "Cap") [.call (.resolve "Ten") [.num 0]],
       .call (.resolve "Cap") [.call (.resolve "Hun") [.num 0]]]]) ]

/-- `F(k) = { L = l; M = m; L.A(1), M.slot(1) }`, `F(0)`. -/
def program (l m : Algorithm) (slot : Ident) : Expr :=
  .algorithmExpr (alg [] [] (library ++ [privateProp "F" (alg ["k"] [] [privateProp "L" l, privateProp "M" m]
    [.dotCall (.resolve "L") "A" (some [.num 1]), .dotCall (.resolve "M") slot (some [.num 1])])])
    [.call (.resolve "F") [.num 0]])

def shared (n : Nat) : Option PropertyIdentity := some (.shared n)

/-- THE PERMUTATION: `L` holds aliases 7 (in `A`) and 8 (in `B`), `M` holds them in the opposite slots;
    the rows read `L.A` and `M.B`, one alias declaration exported in `L` and local-only in `M`. -/
def permutation (ownerL ownerM : PropertyIdentity) (aL bL aM bM : Option PropertyIdentity) : Expr :=
  program (view 7 8 ownerL aL bL) (view 8 7 ownerM aM bM) "B"

/-- THE COPY: both occurrences hold alias 7 in `A` and alias 8 in `B`; the rows read `L.A` and `M.A`. -/
def copy (ownerL ownerM : PropertyIdentity) (aL bL aM bM : Option PropertyIdentity) : Expr :=
  program (view 7 8 ownerL aL bL) (view 7 8 ownerM aM bM) "A"

/-- The identified tree, which the public admission check is given. -/
def identified (e : Expr) : Expr := (identifyPropertyExpr e).run' 0

/-- The public admission check's verdict: `none` admits. -/
def verdict (e : Expr) : Option AdmissionViolation :=
  match checkProgramAdmission (identified e) with
  | .ok () => none
  | .error v => some v

/-- The program is refused with `v`: the pure check reports exactly `v`, and the public run returns
    its translated message, records no binding cell and leaves the empty state untouched. -/
def refusedWith (e : Expr) (v : AdmissionViolation) : Bool :=
  verdict e == some v &&
  (match (runResultM e []).runState EvalState.empty with
   | (.error err, state) => reprStr err == reprStr v.toError && reprStr state == reprStr EvalState.empty
   | (.ok _, _) => false)

/-- Whether the rule finds, somewhere in the identified tree, a property identity conflict and a
    different list of own declarations. -/
def broken (e : Expr) : Bool × Bool :=
  let differences := declarationDifferences (identified e)
  (differences.any fun d => match d with | .property .. => true | _ => false,
   differences.contains .declarations)

def propertyConflict : AdmissionViolation := .declarationConflict (.property 10 "A" "A")
def listConflict : AdmissionViolation := .declarationConflict .declarations

/-! ## 1. Each part on its own -/

-- A PROPERTY IDENTITY ON TWO DEFINITIONS. The slot identity 10 is given to `A` holding alias 7 in `L`
-- and to `A` holding alias 8 in `M`. The two lists differ as well; the property identity is reported.
def tokensKeptIds : Expr := permutation (.sharedView 20 1) (.sharedView 20 2) (shared 10) (shared 11) (shared 10) (shared 11)
#guard broken tokensKeptIds == (true, true)
#guard refusedWith tokensKeptIds propertyConflict
-- The diagnostic names the identity and both definitions' names, then asks for a fresh identity.
#guard observe tokensKeptIds == ("refused: " ++ propertyIdentityConflictMessage 10 "A" "A", 0)
#guard propertyIdentityConflictMessage 10 "A" "A" ==
  "property identity 10 is given to two different property definitions (A and A); " ++
    "one property identity must denote one definition: give the changed property a fresh identity"

-- TWO LISTS OF OWN DECLARATIONS. Identification gives the unmarked slots fresh identities, so no
-- property identity is reused, but one declaration presents two lists.
def unmarkedFresh : Expr := permutation (.shared 20) (.shared 20) none none none none
#guard broken unmarkedFresh == (false, true)
#guard refusedWith unmarkedFresh listConflict
#guard observe unmarkedFresh == ("refused: " ++ declarationConflictMessage .declarations, 0)
#guard declarationConflictMessage .declarations ==
  "algorithms that share one declaration identity differ in their own declarations; one algorithm declaration " ++
    "must denote one written body: give the changed copy a fresh declaration identity (construct a new " ++
    "algorithm instead of copying one and changing its declarations)"
-- Distinct explicit slot identities: the same refusal.
#guard refusedWith (permutation (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 12) (shared 13)) listConflict
-- A module declaration is judged the same way.
#guard refusedWith (permutation (.module 20) (.module 20) none none none none) listConflict
-- Equal lists of unmarked slots are one written declaration; each unmarked slot is a slot of its own,
-- so the two reads establish two cells.
#guard verdict (copy (.shared 20) (.shared 20) none none none none) == none
#guard observe (copy (.shared 20) (.shared 20) none none none none) == ("S[10, 100]", 2)

-- TWO VIEW TOKENS. The same lists under two view tokens are ONE declaration: every view of it is that
-- declaration in every key, so both reads use ONE cell, `(10, 10)` (formerly two views, `(10, 100)`
-- from two cells).
def markedCopy : Expr := copy (.sharedView 20 1) (.sharedView 20 2) (shared 10) (shared 11) (shared 10) (shared 11)
#guard broken markedCopy == (false, false)
#guard verdict markedCopy == none
#guard observe markedCopy == ("S[10, 10]", 1)
-- With unmarked slots each read has a slot of its own, as without view tokens.
#guard verdict (copy (.sharedView 20 1) (.sharedView 20 2) none none none none) == none
#guard observe (copy (.sharedView 20 1) (.sharedView 20 2) none none none none) == ("S[10, 100]", 2)
-- One occurrence under a view token and one unmarked are one declaration too, in either order: a key
-- reads whether a level declares something from its own lists, never from a view token, so both reads
-- use ONE cell.
#guard verdict (copy (.sharedView 20 1) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)) == none
#guard observe (copy (.sharedView 20 1) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)) ==
  ("S[10, 10]", 1)
#guard observe (copy (.shared 20) (.sharedView 20 1) (shared 10) (shared 11) (shared 10) (shared 11)) ==
  ("S[10, 10]", 1)
-- The same lists whose members are written under different property slots in one enclosing scope: one
-- member would be two cache entries, a difference in the own declarations.
#guard refusedWith (copy (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 12) (shared 13)) listConflict

/-! ## 2. Several parts broken: the first diagnostic -/

-- The C3 tree of the experiment, which the check before the declaration identity rules admitted and
-- ran to `(10, 10)` from ONE cell (`IdentityCoherenceAdmission.Witness`): one declaration, no view
-- tokens and the SAME slot identities in both lists while the alias declarations change places.
def unmarkedC3 : Expr := permutation (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)
#guard broken unmarkedC3 == (true, true)
-- THE FIRST DIAGNOSTIC: the property identity comes before the list.
#guard declarationViolation? (identified unmarkedC3) == some propertyConflict
#guard refusedWith unmarkedC3 propertyConflict
#guard observe unmarkedC3 == ("refused: " ++ propertyIdentityConflictMessage 10 "A" "A", 0)
-- The algorithm-level check agrees.
#guard match identified unmarkedC3 with
  | .algorithmExpr a => match checkAlgorithmAdmission a with
      | .error v => v == propertyConflict
      | .ok () => false
  | _ => false
-- An alias's parts come before a property identity. `A` and `R` give the property identity 5 to two
-- definitions AND are aliases of one declaration: with different written targets the target is
-- reported, with one target and different kinds the kind.
def precedenceLevel (r : Algorithm) : Expr :=
  .algorithmExpr (alg [] []
    [{ privateProp "A" (.alias none [] [] (.resolve "C") (some (.shared 1))) with identity := shared 5 },
     { privateProp "R" r with identity := shared 5 },
     privateProp "C" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])]
    [.resolve "A"])
def targetConflict : Expr := precedenceLevel (.alias none [] [] (.resolve "D") (some (.shared 1)))
def fieldConflict : Expr := precedenceLevel (.alias none [] [] (.resolve "C") (some (.shared 1)) false)
#guard refusedWith targetConflict (.declarationConflict (.aliasTarget "C" "D"))
#guard refusedWith fieldConflict (.declarationConflict (.aliasKind "C" true))
-- Without the alias conflict the property identity is reported for the same pair.
#guard refusedWith (precedenceLevel (.alias none [] [] (.resolve "C") (some (.shared 2))))
  (.declarationConflict (.property 5 "A" "R"))

/-! ## 3. The correction is a fresh declaration identity -/

-- Fresh slot identities alone leave the two lists; view tokens alone leave the property identity.
#guard refusedWith unmarkedFresh listConflict
#guard refusedWith tokensKeptIds propertyConflict
-- View tokens with fresh or coherent slot identities leave the two lists too: a view token separates
-- nothing (both formerly admitted, `(10, 100)` from two cells).
def viewTokens : Expr := permutation (.sharedView 20 1) (.sharedView 20 2) none none none none
#guard broken viewTokens == (false, true)
#guard refusedWith viewTokens listConflict
#guard refusedWith (permutation (.sharedView 20 1) (.sharedView 20 2) (shared 10) (shared 11) (shared 12) (shared 13))
  listConflict
-- A fresh declaration identity for the changed copy admits the permutation, and its two reads
-- establish TWO cells, `(10, 100)`: with fresh slot identities, and with explicit, coherent ones.
def freshDeclaration : Expr := permutation (.shared 20) (.shared 21) none none none none
#guard broken freshDeclaration == (false, false)
#guard verdict freshDeclaration == none
#guard observe freshDeclaration == ("S[10, 100]", 2)
#guard verdict (permutation (.shared 20) (.shared 21) (shared 10) (shared 11) (shared 12) (shared 13)) == none
#guard observe (permutation (.shared 20) (.shared 21) (shared 10) (shared 11) (shared 12) (shared 13)) ==
  ("S[10, 100]", 2)

/-! ## 4. Legitimate sharing -/

-- ONE OWNER REACHED TWICE: the same lists under one identity, the same slots under the same
-- identities. It is admitted, and both reads use ONE cell, `(10, 10)` — the encoder's view of
-- `witness-dag`.
def sharedOwner : Expr := copy (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)
#guard broken sharedOwner == (false, false)
#guard verdict sharedOwner == none
#guard observe sharedOwner == ("S[10, 10]", 1)
-- One view token on both occurrences is one identity slot: the same sharing.
#guard verdict (copy (.sharedView 20 1) (.sharedView 20 1) (shared 10) (shared 11) (shared 10) (shared 11)) == none
#guard observe (copy (.sharedView 20 1) (.sharedView 20 1) (shared 10) (shared 11) (shared 10) (shared 11)) ==
  ("S[10, 10]", 1)
#guard verdict (copy (.sharedView 20 1) (.sharedView 20 1) none none none none) == none
-- Under one token, under one token and none, and under two tokens and none, a different list is
-- refused; both input orders.
#guard refusedWith (permutation (.sharedView 20 1) (.sharedView 20 1) none none none none) listConflict
#guard refusedWith (permutation (.shared 20) (.sharedView 20 1) none none none none) listConflict
#guard refusedWith (permutation (.moduleView 20 1) (.module 20) none none none none) listConflict
#guard refusedWith (.listLiteral [.algorithmExpr (view 7 8 (.sharedView 20 1) none none),
  .algorithmExpr (view 8 7 (.sharedView 20 2) none none), .algorithmExpr (view 8 7 (.shared 20) none none)])
  listConflict

/-! ## 5. The rule reads declaration data, not values -/

-- Two definitions whose algorithms compute the same value but are different declarations are not one
-- definition: the rule never evaluates them.
def ten (declaration : Nat) : Algorithm := (alg [] [] [] [.num 10]).withDeclarationId (some (.shared declaration))
#guard refusedWith (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ privateProp "P" (ten 2) with identity := shared 5 }] [.resolve "P"])]
    [.resolve "P"])) (.declarationConflict (.property 5 "P" "P"))
-- The same declaration under one property identity is one definition, wherever it is declared.
#guard verdict (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ privateProp "P" (ten 1) with identity := shared 5 }] [.resolve "P"])]
    [.resolve "P"])) == none
-- A changed name or visibility under one identity is another definition.
#guard (verdict (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ privateProp "R" (ten 1) with identity := shared 5 }] [.num 0])]
    [.num 0]))) == some (.declarationConflict (.property 5 "P" "R"))
#guard (verdict (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ publicProp "P" (ten 1) with identity := shared 5 }] [.num 0])]
    [.num 0]))) == some (.declarationConflict (.property 5 "P" "P"))
-- Builtins: the same builtin is one declared algorithm.
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (.builtin .tickBuiltin))
#guard !aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (ten 1))

/-! ## 6. Sharing and differences in the written declaration data -/

def repeatedProperty (a b : Algorithm) : Expr :=
  .algorithmExpr (alg [] [] [{ privateProp "P" a with identity := shared 5 },
    privateProp "Q" (alg [] [] [{ privateProp "P" b with identity := shared 5 }] [.resolve "P"])] [.resolve "P"])

-- One explicit property identity carries one declared algorithm at two positions.
#guard verdict (repeatedProperty (ten 1) (ten 1)) == none
#guard observe (repeatedProperty (ten 1) (ten 1)) == ("10", 0)
-- An unmarked block is a fresh declaration at each position, so one property identity on two unmarked
-- values is two definitions, even when they are written alike: a raw tree that repeats a property
-- marks its value (the encoder marks everything under a repeated object).
#guard refusedWith (repeatedProperty (alg [] [] [] [.num 10]) (alg [] [] [] [.num 10]))
  (.declarationConflict (.property 5 "P" "P"))
-- Reusing the algorithm identity cannot hide a changed row, even across scopes or when both compute
-- 10: the definitions agree (one declared algorithm), and that declaration has two bodies.
def bodyWithId (e : Expr) : Algorithm := (alg [] [] [] [e]).withDeclarationId (shared 1)
#guard refusedWith (repeatedProperty (ten 1) (bodyWithId (.num 100))) (.declarationConflict .output)
#guard refusedWith (repeatedProperty (ten 1) (bodyWithId (.binary .add (.num 9) (.num 1))))
  (.declarationConflict .output)

def markedOwner (n : Int) : Algorithm :=
  (alg [] [] [{ publicProp "X" ((alg [] [] [] [.num n]).withDeclarationId (shared (40 + n.toNat))) with
    identity := shared (40 + n.toNat) }] []).withDeclarationId (shared 30)
def underTwoParents (a b : Algorithm) : Expr :=
  .listLiteral [.algorithmExpr (alg [] [] [privateProp "A" a] [.num 0]),
    .algorithmExpr (alg [] [] [privateProp "B" b] [.num 0])]
-- The declaration keeps its list at every reach, including reaches through different holders, and a
-- view token separates nothing there either (the last formerly admitted).
#guard verdict (underTwoParents (markedOwner 10) (markedOwner 10)) == none
#guard refusedWith (underTwoParents (markedOwner 10) (markedOwner 100)) listConflict
#guard refusedWith (underTwoParents ((markedOwner 10).withDeclarationId (some (.sharedView 30 1)))
  ((markedOwner 100).withDeclarationId (some (.sharedView 30 2)))) listConflict

-- Across two enclosing scopes the encoder numbers the slots of one declaration anew, so there the rule
-- compares only whether each member carries an explicit slot: two numbers are one declaration, an
-- explicit slot against an unmarked one is not.
#guard verdict (underTwoParents (view 7 8 (.shared 20) (shared 10) (shared 11))
  (view 7 8 (.shared 20) (shared 12) (shared 13))) == none
#guard refusedWith (underTwoParents (view 7 8 (.shared 20) none none) (view 7 8 (.shared 20) (shared 10) none))
  listConflict

-- A C# record copy can keep its declaration and its property-list object but replace a
-- prewired host parent. LeanAstEncoder consequently numbers the same owned property twice.
-- Both inline blocks are later evaluated at the caller.
def prewired (host slot : Nat) : Algorithm :=
  let parent := ScopeCtx.mk none [] [] [] [] [] none (some (.host host))
  .mk (some parent) [] [] [{ privateProp "P" (ten 0) with identity := shared slot }]
    [.resolve "P"] (shared 1)

def prewiredPair (secondHost secondSlot : Nat) : Expr :=
  .capture [.algorithmExpr (prewired 0 0), .algorithmExpr (prewired secondHost secondSlot)]

-- Under two host parents the two numbers are one declaration; under one host parent they are two
-- slots for one member.
#guard verdict (prewiredPair 1 1) == none
#guard observe (prewiredPair 1 1) == ("S[10, 10]", 0)
#guard refusedWith (prewiredPair 0 1) listConflict
#guard verdict (prewiredPair 0 0) == none

-- The slots of an occurrence are compared with the first occurrence of its identity in ITS enclosing
-- scope, whichever scope the identity was first declared in: the two occurrences under host 1 that
-- write the member under slots 1 and 2 are refused in every order of the three occurrences.
def prewiredTriple (order : List (Nat × Nat)) : Expr :=
  .capture (order.map fun (host, slot) => .algorithmExpr (prewired host slot))

#guard refusedWith (prewiredTriple [(0, 0), (1, 1), (1, 2)]) listConflict
#guard refusedWith (prewiredTriple [(1, 1), (1, 2), (0, 0)]) listConflict
#guard refusedWith (prewiredTriple [(1, 1), (0, 0), (1, 2)]) listConflict
#guard verdict (prewiredTriple [(0, 0), (1, 1), (1, 1)]) == none
#guard observe (prewiredTriple [(0, 0), (1, 1), (1, 1)]) == ("S[10, 10, 10]", 0)

/-! ## 8. The scope a written block is pre-wired under (owner decision of 2026-12-11)

A block a declaration writes — an `open` target, a row, a member, a branch body — is compared by its
declaration and by the scope a host pre-wired it under (`sameBlockWiring`): the evaluator keeps a
pre-wired `open` target's parent, and no key reads it apart from the declaration that holds the block.
The occurrence's own parent stays its wiring, so two DIFFERENT declarations may hold the block under two
host levels. The former comparison (`aliasTargetsAgree`) reads the declaration alone. -/

/-- A host level with the token `host` and no declarations. -/
def hostLevel (host : Nat) : ScopeCtx := .mk none [] [] [] [] [] none (some (.host host))

/-- Declaration 3, pre-wired under the host level `host` when one is given. -/
def wiredBlock (host : Option Nat) : Algorithm :=
  .mk (host.map hostLevel) [] [] [publicProp "Run" (ten 4)] [.num 1] (shared 3)

/-- Two occurrences `A` and `B` of declaration 2, made by `occurrence` from the block each writes. -/
def copies (occurrence : Algorithm → Algorithm) (first second : Algorithm) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (occurrence first), privateProp "B" (occurrence second)] [.num 0])

def opening (block : Algorithm) : Algorithm := (alg [] [.algorithmExpr block] [] [.num 0]).withDeclarationId (shared 2)
def writing (block : Algorithm) : Algorithm := (alg [] [] [] [.algorithmExpr block]).withDeclarationId (shared 2)
def holding (block : Algorithm) : Algorithm := (alg [] [] [privateProp "Z" block] [.num 0]).withDeclarationId (shared 2)
def branching (block : Algorithm) : Algorithm := .conditional none [] [{ pattern := .bind "x", body := block }] (shared 2)
def aliasing (block : Algorithm) : Algorithm := .alias none [.algorithmExpr block] [] (.resolve "Run") (shared 2)

#guard aliasTargetsAgree (.algorithmExpr (wiredBlock (some 0))) (.algorithmExpr (wiredBlock (some 1)))
#guard !writtenExprsAgree (.algorithmExpr (wiredBlock (some 0))) (.algorithmExpr (wiredBlock (some 1)))
#guard writtenExprsAgree (.algorithmExpr (wiredBlock (some 0))) (.algorithmExpr (wiredBlock (some 0)))
#guard !sameBlockWiring (wiredBlock none) (wiredBlock (some 0))
#guard sameBlockWiring (wiredBlock none) (wiredBlock none)

-- Under two host levels the copies are refused, by the part that writes the block.
#guard refusedWith (copies opening (wiredBlock (some 0)) (wiredBlock (some 1))) (.declarationConflict .opens)
#guard refusedWith (copies writing (wiredBlock (some 0)) (wiredBlock (some 1))) (.declarationConflict .output)
#guard refusedWith (copies holding (wiredBlock (some 0)) (wiredBlock (some 1))) listConflict
#guard refusedWith (copies branching (wiredBlock (some 0)) (wiredBlock (some 1))) (.declarationConflict .branches)
#guard refusedWith (copies aliasing (wiredBlock (some 0)) (wiredBlock (some 1)))
  (.declarationConflict (.aliasOpens "Run"))
-- Pre-wired in one copy and unwired in the other is a difference too.
#guard refusedWith (copies opening (wiredBlock none) (wiredBlock (some 0))) (.declarationConflict .opens)
-- Under one host level, or unwired in both, the copies are one written declaration.
#guard verdict (copies opening (wiredBlock (some 0)) (wiredBlock (some 0))) == none
#guard verdict (copies holding (wiredBlock (some 0)) (wiredBlock (some 0))) == none
#guard verdict (copies opening (wiredBlock none) (wiredBlock none)) == none
-- Two different declarations opening the block under two host levels: each holds its own occurrence.
#guard verdict (.algorithmExpr (alg [] [] [privateProp "A" (opening (wiredBlock (some 0))),
    privateProp "B" ((alg [] [.algorithmExpr (wiredBlock (some 1))] [] [.num 0]).withDeclarationId (shared 5))]
    [.num 0])) == none

end KatLangTests.DeclarationIdentityCoherence
