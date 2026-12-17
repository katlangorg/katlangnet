import KatLang
import CoreTests.Common

/-!
Lean's explicit identities under the one declaration rule (owner decision of 2026-12-10, option B-2):
the public admission check (`checkProgramAdmission`) refuses a hand-built program whose explicit
identities do not state one written declaration for every declaration identity, before evaluation or
publication (`declarationViolation?`). The part of the rule read here is
`DeclarationField.declarations`: every occurrence of one declaration presents one list of own
declarations (`declarationMemberListsAgree`) — the same names, visibilities, exposures, owner metadata
and declared algorithms, position by position, pre-wired under the same scope. A changed copy takes a
fresh declaration identity.

The rule compares declaration data only: no property is evaluated. It reads no SLOT identity
(`PropDef.identity`), which C# does not have: it is the storage number the encoder gives one property of
one occurrence, and it decides which cache cell a read uses. Two declarations under one number are
outside the encoder's output.

The fixtures are the fixed-activation runtime witness of
`docs/design/experiments/alias-scope-identity/ScopeIdentity.lean` § 2: `F(k)` declares two occurrences
`L` and `M` of one declaration, each with the slots `A` (exported) and `B` (local-only on `k`), and every
slot holds an alias whose row `Pick(tick()).Algorithm` selects `Ten` on its first establishment and
`Hun` on a second one. So `(10, 10)` is one binding cell and `(10, 100)` two. The C# encoder marks one
owner reached twice with one declaration identity and shared slot identities, and numbers the own
declarations of every occurrence of one written declaration alike; the generated corpora
(`CoreTests/HostParentDifferential.lean`) run the encoder's actual output.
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
  | (.incomplete, state) => ("incomplete", state.aliasCells.length)

def row : Expr := .dotCall (.call (.resolve "Pick") [.call (.resolve "tick") []]) "Algorithm" none

def aliasOf (declaration : Nat) : Algorithm := .alias none [] [] row (some (.shared declaration))

/-- An occurrence of the declaration `owner`: slot `A` (exported) holds alias `first`, slot `B`
    (local-only on `k`) holds alias `second`; `a` and `b` are the slot identities (`none`:
    identification assigns fresh ones). -/
def occurrence (first second : Nat) (owner : PropertyIdentity) (a b : Option PropertyIdentity) : Algorithm :=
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
  program (occurrence 7 8 ownerL aL bL) (occurrence 8 7 ownerM aM bM) "B"

/-- THE COPY: both occurrences hold alias 7 in `A` and alias 8 in `B`; the rows read `L.A` and `M.A`. -/
def copy (ownerL ownerM : PropertyIdentity) (aL bL aM bM : Option PropertyIdentity) : Expr :=
  program (occurrence 7 8 ownerL aL bL) (occurrence 7 8 ownerM aM bM) "A"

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
   | _ => false)

/-- Whether the rule finds, somewhere in the identified tree, a different list of own declarations. -/
def listsDiffer (e : Expr) : Bool := (declarationDifferences (identified e)).contains .declarations

def listConflict : AdmissionViolation := .declarationConflict .declarations

/-! ## 1. One declaration, one list of own declarations -/

-- TWO LISTS OF OWN DECLARATIONS: one declaration presents two lists. Identification gives the unmarked
-- slots fresh identities.
def unmarkedFresh : Expr := permutation (.shared 20) (.shared 20) none none none none
#guard listsDiffer unmarkedFresh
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

-- The same lists whose members are written under different slot identities are one written declaration
-- too: the rule reads no slot identity, and the two reads establish two cells.
#guard verdict (copy (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 12) (shared 13)) == none
#guard observe (copy (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 12) (shared 13)) == ("S[10, 100]", 2)

/-! ## 2. One slot identity on two own declarations -/

-- The C3 tree of the experiment: one declaration and the SAME slot identities in both lists while the
-- alias declarations change places. The lists differ, whatever slot identities their members carry.
def unmarkedC3 : Expr := permutation (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)
#guard listsDiffer unmarkedC3
#guard declarationViolation? (identified unmarkedC3) == some listConflict
#guard refusedWith unmarkedC3 listConflict
#guard observe unmarkedC3 == ("refused: " ++ declarationConflictMessage .declarations, 0)
-- The algorithm-level check agrees.
#guard match identified unmarkedC3 with
  | .algorithmExpr a => match checkAlgorithmAdmission a with
      | .error v => v == listConflict
      | .ok () => false
  | _ => false
-- `A` and `R` carry one slot identity. Aliases of one declaration with different written targets report
-- the target, with one target and different kinds the kind; aliases of two declarations are admitted.
def oneSlotLevel (r : Algorithm) : Expr :=
  .algorithmExpr (alg [] []
    [{ privateProp "A" (.alias none [] [] (.resolve "C") (some (.shared 1))) with identity := shared 5 },
     { privateProp "R" r with identity := shared 5 },
     privateProp "C" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])]
    [.resolve "A"])
def targetConflict : Expr := oneSlotLevel (.alias none [] [] (.resolve "D") (some (.shared 1)))
def fieldConflict : Expr := oneSlotLevel (.alias none [] [] (.resolve "C") (some (.shared 1)) false)
#guard refusedWith targetConflict (.declarationConflict (.aliasTarget "C" "D"))
#guard refusedWith fieldConflict (.declarationConflict (.aliasKind "C" true))
#guard verdict (oneSlotLevel (.alias none [] [] (.resolve "C") (some (.shared 2)))) == none

/-! ## 3. The correction is a fresh declaration identity -/

-- Fresh slot identities alone leave the two lists.
#guard refusedWith unmarkedFresh listConflict
-- A fresh declaration identity for the changed copy admits the permutation, and its two reads
-- establish TWO cells, `(10, 100)`: with fresh slot identities, and with explicit, coherent ones.
def freshDeclaration : Expr := permutation (.shared 20) (.shared 21) none none none none
#guard !listsDiffer freshDeclaration
#guard verdict freshDeclaration == none
#guard observe freshDeclaration == ("S[10, 100]", 2)
#guard verdict (permutation (.shared 20) (.shared 21) (shared 10) (shared 11) (shared 12) (shared 13)) == none
#guard observe (permutation (.shared 20) (.shared 21) (shared 10) (shared 11) (shared 12) (shared 13)) ==
  ("S[10, 100]", 2)

/-! ## 4. Legitimate sharing -/

-- ONE OWNER REACHED TWICE: the same lists under one identity, the same slots under the same
-- identities. It is admitted, and both reads use ONE cell, `(10, 10)` — the encoder's output for
-- `witness-dag`.
def sharedOwner : Expr := copy (.shared 20) (.shared 20) (shared 10) (shared 11) (shared 10) (shared 11)
#guard !listsDiffer sharedOwner
#guard verdict sharedOwner == none
#guard observe sharedOwner == ("S[10, 10]", 1)

/-! ## 5. The rule reads declaration data, not values -/

/-- `10` as the declaration `declaration`. -/
def ten (declaration : Nat) : Algorithm := (alg [] [] [] [.num 10]).withDeclarationId (some (.shared declaration))

/-- `P = 10` of the declaration 1 at the root and the own declaration `second` of `Q`, under one slot
    identity. -/
def heldTwice (second : PropDef) : Expr :=
  .algorithmExpr (alg [] []
    [{ privateProp "P" (ten 1) with identity := shared 5 }, privateProp "Q" (alg [] [] [{ second with identity := shared 5 }] [.num 0])]
    [.resolve "P"])

-- Two levels that are two declarations hold their own lists: the same declaration, another declaration
-- that computes the same value, and the same declaration under another name or visibility are admitted.
#guard [privateProp "P" (ten 1), privateProp "P" (ten 2), privateProp "R" (ten 1), publicProp "P" (ten 1)].all fun second =>
  verdict (heldTwice second) == none
-- Builtins: the same builtin is one declared algorithm.
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (.builtin .tickBuiltin))
#guard !aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (ten 1))

/-! ## 6. Sharing and differences in the written declaration data -/

def repeatedProperty (a b : Algorithm) : Expr :=
  .algorithmExpr (alg [] [] [{ privateProp "P" a with identity := shared 5 },
    privateProp "Q" (alg [] [] [{ privateProp "P" b with identity := shared 5 }] [.resolve "P"])] [.resolve "P"])

-- One slot identity on one declared algorithm at two positions.
#guard verdict (repeatedProperty (ten 1) (ten 1)) == none
#guard observe (repeatedProperty (ten 1) (ten 1)) == ("10", 0)
-- An unmarked block is a fresh declaration at each position, whatever slot identity holds it.
#guard verdict (repeatedProperty (alg [] [] [] [.num 10]) (alg [] [] [] [.num 10])) == none
-- Reusing the algorithm identity cannot hide a changed row, even across scopes or when both compute
-- 10: one declared algorithm has two bodies.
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
-- The declaration keeps its list at every reach, including reaches through different holders.
#guard verdict (underTwoParents (markedOwner 10) (markedOwner 10)) == none
#guard refusedWith (underTwoParents (markedOwner 10) (markedOwner 100)) listConflict

-- The encoder numbers the slots of one declaration anew across two enclosing scopes. The rule reads no
-- slot identity: two numbers, or an explicit slot beside an unmarked one, are one declaration.
#guard verdict (underTwoParents (occurrence 7 8 (.shared 20) (shared 10) (shared 11))
  (occurrence 7 8 (.shared 20) (shared 12) (shared 13))) == none
#guard verdict (underTwoParents (occurrence 7 8 (.shared 20) none none) (occurrence 7 8 (.shared 20) (shared 10) none)) == none

-- A C# record copy can keep its declaration and its property-list object but replace a
-- prewired host parent. LeanAstEncoder consequently numbers the same owned property twice.
-- Both inline blocks are later evaluated at the caller.
def prewired (host slot : Nat) : Algorithm :=
  let parent := ScopeCtx.mk none [] [] [] [] [] none (some (.host host))
  .mk (some parent) [] [] [{ privateProp "P" (ten 0) with identity := shared slot }]
    [.resolve "P"] (shared 1)

def prewiredPair (secondHost secondSlot : Nat) : Expr :=
  .capture [.algorithmExpr (prewired 0 0), .algorithmExpr (prewired secondHost secondSlot)]

-- Two numbers are one declaration under two host parents and under one.
#guard verdict (prewiredPair 1 1) == none
#guard observe (prewiredPair 1 1) == ("S[10, 10]", 0)
#guard verdict (prewiredPair 0 1) == none
#guard verdict (prewiredPair 0 0) == none

/-- One inline block per pair of a host parent and a slot number. -/
def prewiredTriple (order : List (Nat × Nat)) : Expr :=
  .capture (order.map fun (host, slot) => .algorithmExpr (prewired host slot))

-- Three occurrences under two host parents are one declaration, in every order and under any numbers.
#guard [[(0, 0), (1, 1), (1, 2)], [(1, 1), (1, 2), (0, 0)], [(1, 1), (0, 0), (1, 2)], [(0, 0), (1, 1), (1, 1)]].all fun order =>
  verdict (prewiredTriple order) == none && observe (prewiredTriple order) == ("S[10, 10, 10]", 0)

/-! ## 8. The scope a written block is pre-wired under (owner decision of 2026-12-11)

A block a declaration writes — an `open` target, a row, a member, a branch body — is compared by its
declaration and by the scope a host pre-wired it under (`sameBlockWiring`): the evaluator keeps a
pre-wired `open` target's parent, and no key reads it apart from the declaration that holds the block.
The occurrence's own parent stays its wiring, so two DIFFERENT declarations may hold the block under two
host levels. The comparison of written targets (`aliasTargetsAgree`) reads the declaration alone. -/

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
