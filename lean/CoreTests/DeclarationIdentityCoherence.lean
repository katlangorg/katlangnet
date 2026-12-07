import KatLang
import CoreTests.Common

/-!
The declaration identity rules (owner decision of 2026-12-07, option D): the public admission check
(`checkProgramAdmission`, after the alias declaration rules) refuses a hand-built program whose
explicit declaration identities are incoherent, before evaluation or publication
(`declarationIdentityViolation?`).

1. THE PROPERTY IDENTITY RULE (`propertyIdentityViolation?`): one shared property identity must
   denote one property definition — the same name, visibility, exposure, owner metadata and declared
   algorithm (`propertyDefinitionsAgree`). Reusing the identity for the same property stays valid.
2. THE OWNER VIEW RULE (`ownerViewViolation?`): one owner declaration requires distinct tokens for distinguishably different
   lists (`propertyListsAgree`, including explicit slot identities within a declaring context). Distinct lists need distinct view tokens (`.sharedView`, `.moduleView`); an identical
   view reached repeatedly is legitimate sharing.

Both compare declaration data only: no property is evaluated. In a program that breaks both rules
the property identity conflict is reported.

The fixtures are the fixed-activation runtime witness of
`docs/design/experiments/alias-scope-identity/ScopeIdentity.lean` § 2: `F(k)` declares two owner views
`L` and `M` of one declaration, each with the slots `A` (exported) and `B` (local-only on `k`), and every
slot holds an alias whose row `Pick(tick()).Algorithm` selects `Ten` on its first establishment and
`Hun` on a second one. So `(10, 10)` is one binding cell and `(10, 100)` two. Before the rules the
unmarked permutation was admitted and read one cell for an exported and a local-only slot of
different owner views, `(10, 10)`; `KatLangArityLaws/IdentityCoherenceAdmission.lean` keeps that
former outcome as its witness. The C# encoder's views of the same host graphs (`witness-dag`,
`witness-copy`, `witness-c3` in the experiment's census) mark one owner reached twice with shared
slot identities and give distinct component lists distinct view tokens; the generated corpora
(`CoreTests/HostParentDifferential.lean`, among them HP-14q, HP-14r and HP-34x with view tokens) run
the encoder's actual output.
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

/-- An owner view of declaration `owner`: slot `A` (exported) holds alias `first`, slot `B` (local-only
    on `k`) holds alias `second`; `a` and `b` are the slots' property identities (`none`:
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

/-- THE COPY: both views hold alias 7 in `A` and alias 8 in `B`; the rows read `L.A` and `M.A`. -/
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

/-- Which of the two rules a program breaks, each judged on its own: (property identity, owner view). -/
def broken (e : Expr) : Bool × Bool :=
  ((propertyIdentityViolation? (identified e)).isSome, (ownerViewViolation? (identified e)).isSome)

def propertyConflict : AdmissionViolation := .propertyIdentityConflict 10 "A" "A"
def ownerConflict : AdmissionViolation := .ownerViewConflict "shared 20"

/-! ## 1. Each rule on its own -/

-- THE PROPERTY IDENTITY RULE ALONE. Distinct view tokens keep the owners apart, but the slot identity
-- 10 is given to `A` holding alias 7 in `L` and to `A` holding alias 8 in `M`: two definitions.
def tokensKeptIds : Expr := permutation (.sharedView 20 1) (.sharedView 20 2) (shared 10) (shared 11) (shared 10) (shared 11)
#guard broken tokensKeptIds == (true, false)
#guard refusedWith tokensKeptIds propertyConflict
-- The diagnostic names the identity and both definitions' names, then asks for a fresh identity.
#guard observe tokensKeptIds == ("refused: " ++ propertyIdentityConflictMessage 10 "A" "A", 0)
#guard propertyIdentityConflictMessage 10 "A" "A" ==
  "property identity 10 is given to two different property definitions (A and A); " ++
    "one property identity must denote one definition: give the changed property a fresh identity"
-- The conflict is in declaration data: the two definitions name different alias declarations.
#guard match propertyIdentityConflictExpr? (identified tokensKeptIds) with
  | some (10, first, second) => first.alg.declarationId == some (.shared 7) &&
      second.alg.declarationId == some (.shared 8) && !propertyDefinitionsAgree first second
  | _ => false

-- THE OWNER VIEW RULE ALONE. Identification gives the unmarked slots fresh identities, so no property
-- identity is reused, but one owner declaration without view tokens presents two property lists.
def unmarkedFresh : Expr := permutation (.shared 20) (.shared 20) none none none none
#guard broken unmarkedFresh == (false, true)
#guard refusedWith unmarkedFresh ownerConflict
#guard observe unmarkedFresh == ("refused: " ++ ownerViewConflictMessage "shared 20", 0)
#guard ownerViewConflictMessage "shared 20" ==
  "owner declaration shared 20 presents two different property lists without distinct view tokens; " ++
    "give each distinct view of the owner its own view token, or present one property list"
-- Distinct explicit slot identities, still without view tokens: the same refusal.
#guard refusedWith (permutation (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 12) (shared 13)) ownerConflict
-- A module owner is judged the same way, and named as such.
#guard refusedWith (permutation (.module 20) (.module 20) none none none none) (.ownerViewConflict "module 20")
-- Indistinguishable lists of unmarked slots stay admissible after identification.
#guard verdict (copy (.shared 20) (.shared 20) none none none none) == none

/-! ## 2. Both rules: the combined unmarked permutation -/

-- The C3 tree of the experiment, which the former check admitted and ran to `(10, 10)` from ONE cell
-- (`IdentityCoherenceAdmission.Witness`): one owner declaration, no view tokens and the SAME slot
-- identities in both views while the alias declarations change places. Both rules refuse it.
def unmarkedC3 : Expr := permutation (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)
#guard broken unmarkedC3 == (true, true)
-- THE FIRST DIAGNOSTIC: the property identity rule comes first.
#guard declarationIdentityViolation? (identified unmarkedC3) == some propertyConflict
#guard ownerViewViolation? (identified unmarkedC3) == some ownerConflict
#guard refusedWith unmarkedC3 propertyConflict
#guard observe unmarkedC3 == ("refused: " ++ propertyIdentityConflictMessage 10 "A" "A", 0)
-- The algorithm-level check agrees.
#guard match identified unmarkedC3 with
  | .algorithmExpr a => match checkAlgorithmAdmission a with
      | .error v => v == propertyConflict
      | .ok () => false
  | _ => false
-- Precedence against the earlier steps: the alias declaration rules come first. `A` and `R` give the
-- property identity 5 to two definitions AND are aliases of one declaration: with different written
-- targets the written-target rule reports, with one target and different kinds the field rule does.
def precedenceLevel (r : Algorithm) : Expr :=
  .algorithmExpr (alg [] []
    [{ privateProp "A" (.alias none [] [] (.resolve "C") (some (.shared 1))) with identity := shared 5 },
     { privateProp "R" r with identity := shared 5 },
     privateProp "C" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])]
    [.resolve "A"])
def targetConflict : Expr := precedenceLevel (.alias none [] [] (.resolve "D") (some (.shared 1)))
def fieldConflict : Expr := precedenceLevel (.alias none [] [] (.resolve "C") (some (.shared 1)) false)
#guard (propertyIdentityViolation? (identified targetConflict)).isSome
#guard (propertyIdentityViolation? (identified fieldConflict)).isSome
#guard refusedWith targetConflict (.aliasDeclarationConflict "C" "D")
#guard refusedWith fieldConflict (.aliasDeclarationFieldConflict "C" (.kind true))
-- Without the alias declaration conflict the property identity rule reports the same pair.
#guard refusedWith (precedenceLevel (.alias none [] [] (.resolve "C") (some (.shared 2))))
  (.propertyIdentityConflict 5 "A" "R")

/-! ## 3. Fixing one violation is not satisfying both rules -/

-- Fixing the property identities alone (fresh slot identities) leaves the owner view conflict.
#guard refusedWith unmarkedFresh ownerConflict
-- Fixing the owner views alone (view tokens) leaves the property identity conflict.
#guard refusedWith tokensKeptIds propertyConflict
-- Fixing both admits the permutation, and its two reads establish TWO cells, `(10, 100)`.
def bothFixed : Expr := permutation (.sharedView 20 1) (.sharedView 20 2) none none none none
#guard broken bothFixed == (false, false)
#guard verdict bothFixed == none
#guard observe bothFixed == ("S[10, 100]", 2)
-- So does fixing both with explicit, coherent slot identities: one identity per definition.
def bothFixedExplicit : Expr :=
  permutation (.sharedView 20 1) (.sharedView 20 2) (shared 10) (shared 11) (shared 12) (shared 13)
#guard verdict bothFixedExplicit == none
#guard observe bothFixedExplicit == ("S[10, 100]", 2)

/-! ## 4. Legitimate sharing and correctly marked views -/

-- ONE OWNER REACHED TWICE: an identical unmarked view, the same slots under the same identities. It is
-- admitted, and both reads use ONE cell, `(10, 10)` — the encoder's view of `witness-dag`.
def sharedOwner : Expr := copy (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)
#guard broken sharedOwner == (false, false)
#guard verdict sharedOwner == none
#guard observe sharedOwner == ("S[10, 10]", 1)
-- THE DISTINCTLY ENCODED COPY: the same lists under distinct view tokens. The shared slot identities
-- still denote one definition each, so it is admitted, and the two views read TWO cells, `(10, 100)`.
def markedCopy : Expr := copy (.sharedView 20 1) (.sharedView 20 2) (shared 10) (shared 11) (shared 10) (shared 11)
#guard verdict markedCopy == none
#guard observe markedCopy == ("S[10, 100]", 2)
-- The same copy with fresh slot identities and view tokens: admitted, two cells.
#guard verdict (copy (.sharedView 20 1) (.sharedView 20 2) none none none none) == none
#guard observe (copy (.sharedView 20 1) (.sharedView 20 2) none none none none) == ("S[10, 100]", 2)
-- THE DISTINCTLY ENCODED PERMUTATION: `bothFixed` above, `(10, 100)` from two cells.
-- Views that only the token distinguishes: equal property lists under two tokens are two owners.
#guard verdict (copy (.sharedView 20 1) (.sharedView 20 2) (shared 10) (shared 11) (shared 10) (shared 11)) == none
-- Two owner declarations that happen to present different lists are no conflict.
#guard verdict (permutation (.shared 20) (.shared 21) none none none none) == none
#guard observe (permutation (.shared 20) (.shared 21) none none none none) == ("S[10, 100]", 2)
-- A repeated owner whose view token is the same is ONE view: an identical list is admitted, a different
-- one is refused.
#guard verdict (copy (.sharedView 20 1) (.sharedView 20 1) (shared 10) (shared 11) (shared 10) (shared 11)) == none
#guard verdict (copy (.sharedView 20 1) (.sharedView 20 1) none none none none) == none
#guard refusedWith (permutation (.sharedView 20 1) (.sharedView 20 1) none none none none)
  (.ownerViewConflict "sharedView 20 1")
-- A single marked view cannot distinguish two different lists; check both input orders.
#guard refusedWith (permutation (.shared 20) (.sharedView 20 1) none none none none)
  (.ownerViewConflict "sharedView 20 1")
#guard refusedWith (permutation (.moduleView 20 1) (.module 20) none none none none)
  (.ownerViewConflict "module 20")
-- Two marked views followed by an unmarked copy of the newer list. It must agree with the older one too.
#guard refusedWith (.listLiteral [.algorithmExpr (view 7 8 (.sharedView 20 1) none none),
  .algorithmExpr (view 8 7 (.sharedView 20 2) none none), .algorithmExpr (view 8 7 (.shared 20) none none)])
  (.ownerViewConflict "shared 20")

/-! ## 5. The rules read declaration data, not values -/

-- Two definitions whose algorithms compute the same value but are different declarations are not one
-- definition: the rule never evaluates them.
def ten (declaration : Nat) : Algorithm := (alg [] [] [] [.num 10]).withDeclarationId (some (.shared declaration))
#guard refusedWith (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ privateProp "P" (ten 2) with identity := shared 5 }] [.resolve "P"])]
    [.resolve "P"])) (.propertyIdentityConflict 5 "P" "P")
-- The same declaration under one property identity is one definition, wherever it is declared.
#guard verdict (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ privateProp "P" (ten 1) with identity := shared 5 }] [.resolve "P"])]
    [.resolve "P"])) == none
-- A changed name or visibility under one identity is another definition.
#guard (verdict (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ privateProp "R" (ten 1) with identity := shared 5 }] [.num 0])]
    [.num 0]))) == some (.propertyIdentityConflict 5 "P" "R")
#guard (verdict (.algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ publicProp "P" (ten 1) with identity := shared 5 }] [.num 0])]
    [.num 0]))) == some (.propertyIdentityConflict 5 "P" "P")
-- Builtins: the same builtin is one declared algorithm.
#guard sameDeclaredAlgorithm (.builtin .tickBuiltin) (.builtin .tickBuiltin)
#guard !sameDeclaredAlgorithm (.builtin .tickBuiltin) (ten 1)

/-! ## 6. Sharing and differences in the written declaration data -/

def repeatedProperty (a b : Algorithm) : Expr :=
  .algorithmExpr (alg [] [] [{ privateProp "P" a with identity := shared 5 },
    privateProp "Q" (alg [] [] [{ privateProp "P" b with identity := shared 5 }] [.resolve "P"])] [.resolve "P"])

-- One explicit property identity can carry the same unmarked value at two positions.
#guard verdict (repeatedProperty (alg [] [] [] [.num 10]) (alg [] [] [] [.num 10])) == none
-- Reusing the algorithm identity cannot hide a changed row, even across scopes or when both compute 10.
def bodyWithId (e : Expr) : Algorithm := (alg [] [] [] [e]).withDeclarationId (shared 1)
#guard refusedWith (repeatedProperty (ten 1) (bodyWithId (.num 100))) (.propertyIdentityConflict 5 "P" "P")
#guard refusedWith (repeatedProperty (ten 1) (bodyWithId (.binary .add (.num 9) (.num 1))))
  (.propertyIdentityConflict 5 "P" "P")
-- The algorithm-level raw check sees changed bodies even before identification assigns identities.
#guard match repeatedProperty (alg [] [] [] [.num 10]) (alg [] [] [] [.num 100]) with
  | .algorithmExpr a => match checkAlgorithmAdmission a with
    | .error v => v == .propertyIdentityConflict 5 "P" "P"
    | _ => false
  | _ => false

def unmarkedOwner (n : Int) : Algorithm :=
  (alg [] [] [publicProp "X" (alg [] [] [] [.num n])] []).withDeclarationId (shared 30)
def underTwoParents (a b : Algorithm) : Expr :=
  .listLiteral [.algorithmExpr (alg [] [] [privateProp "A" a] [.num 0]),
    .algorithmExpr (alg [] [] [privateProp "B" b] [.num 0])]
-- The owner declaration keeps its list at every reach, including reaches through different holders.
#guard verdict (underTwoParents (unmarkedOwner 10) (unmarkedOwner 10)) == none
#guard refusedWith (underTwoParents (unmarkedOwner 10) (unmarkedOwner 100)) (.ownerViewConflict "shared 30")
#guard verdict (underTwoParents ((unmarkedOwner 10).withDeclarationId (some (.sharedView 30 1)))
  ((unmarkedOwner 100).withDeclarationId (some (.sharedView 30 2)))) == none

-- Owned slot numbers inside a property value are qualified by the declaring context. Replacing
-- a nested slot in one context is visible in the definition of P. The same slot reached through
-- different holders can have two numbers in the encoder's output.
def nestedSlots (slot : Nat) : Algorithm :=
  let value := alg [] [] [{ publicProp "X" (ten 1) with identity := shared slot }] [.num 0]
  (alg [] [] [{ privateProp "P" value with identity := shared 5 }] [.num 0]).withDeclarationId (shared 30)
#guard refusedWith (.listLiteral [.algorithmExpr (nestedSlots 81), .algorithmExpr (nestedSlots 82)])
  (.propertyIdentityConflict 5 "P" "P")
#guard verdict (underTwoParents (nestedSlots 81) (nestedSlots 82)) == none
-- A change between an explicit and an unmarked slot is visible even across holders.
#guard refusedWith (underTwoParents (view 7 8 (.shared 20) none none)
  (view 7 8 (.shared 20) (shared 10) none)) (.ownerViewConflict "shared 20")

-- A C# record copy can keep its declaration and its property-list object but replace a
-- prewired host parent. LeanAstEncoder consequently numbers the same owned property twice.
-- Both inline blocks are later evaluated at the caller.
def prewired (host slot : Nat) : Algorithm :=
  let parent := ScopeCtx.mk none [] [] [] [] [] none (some (.host host))
  .mk (some parent) [] [] [{ privateProp "P" (ten 0) with identity := shared slot }]
    [.resolve "P"] (shared 1)

def prewiredPair (secondHost secondSlot : Nat) : Expr :=
  .capture [.algorithmExpr (prewired 0 0), .algorithmExpr (prewired secondHost secondSlot)]

#guard verdict (prewiredPair 1 1) == none
#guard observe (prewiredPair 1 1) == ("S[10, 10]", 0)
#guard refusedWith (prewiredPair 0 1) (.ownerViewConflict "shared 1")
#guard verdict (prewiredPair 0 0) == none

end KatLangTests.DeclarationIdentityCoherence
