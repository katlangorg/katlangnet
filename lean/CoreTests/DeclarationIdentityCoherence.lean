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

§§ 9–11 read the rule's comparisons themselves: what they tell apart in written expressions, clause heads
and parameter lists, which of several differences is reported, and both admission checks.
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

/-! ## 9. The three structural decisions

The rule compares two written expressions, two clause heads and two parameter lists by structure:
constructor by constructor, every field, every list in order and of one length
(`aliasTargetsAgree`, `clausePatternsAgree`, `parameterPatternListsAgree`).
`KatLangArityLaws/WrittenDeclarationLaws.lean` proves what each decides for every input. The cases here
run the rule on concrete trees. Each table lists written forms that differ pairwise, so a form beside
itself is one written declaration, and beside any other form it is a conflict in the part that holds
it. C#: `AliasDeclarationConflictAdmissionTests` (written expressions), `DeclarationAdmissionTests`
(parameters, rows and branches). -/

/-- The declaration `id` with the parameter patterns `ps` and the one row `truth`. -/
def user (id : Nat) (truth : Bool) (ps : List ParameterPattern := []) : Algorithm :=
  .mk none ps [] [] [.boolLiteral truth] (shared id)

/-- Declaration 14, a clause family with the one head `head`, whose body is declaration 15. -/
def family (head : Pattern) : Algorithm := .conditional none [] [⟨head, user 15 true⟩] (shared 14)

/-- What the rule reports for a tree that writes `occurrences` in this order. -/
def reported (occurrences : List Algorithm) : Option DeclarationField :=
  declarationConflict? (.listLiteral (occurrences.map .algorithmExpr))

def difference (a b : Algorithm) : Option DeclarationField := reported [a, b]

/-- An ordinary, a collecting and a meta capture. -/
def named (name : Ident) : ParameterPattern := .capture ⟨name, .normal⟩
def collecting (name : Ident) : ParameterPattern := .capture ⟨name, .collecting⟩
def metaNamed (name : Ident) : ParameterPattern := .capture ⟨name, .metaRef⟩

-- One declaration written twice, two declarations, and one declaration with another row, another
-- parameter name and another clause head.
#guard difference (user 14 true) (user 14 true) == none
#guard difference (user 14 true) (user 15 false) == none
#guard difference (user 14 true) (user 14 false) == some .output
#guard difference (user 14 true [named "x"]) (user 14 true [named "x"]) == none
#guard difference (user 14 true [named "x"]) (user 14 true [named "y"]) == some .parameters
#guard difference (family (.litInt 1)) (family (.litInt 1)) == none
#guard difference (family (.litInt 1)) (family (.litInt 2)) == some .branches
-- A shared and a module declaration of one number are two declarations.
#guard difference (user 14 true) ((user 14 false).withDeclarationId (some (.module 14))) == none

/-- Whether declaration 14, written by `occurrence` from two forms of the table, is one written
    declaration exactly when the two are one entry, and is refused for `field` otherwise. -/
def toldApart {α : Type} (forms : List α) (occurrence : α → Algorithm) (field : α → α → DeclarationField) : Bool :=
  forms.zipIdx.all fun (a, i) => forms.zipIdx.all fun (b, j) =>
    difference (occurrence a) (occurrence b) == if i == j then none else some (field a b)

/-- Texts that a rendering would have to escape, and texts that look like one. -/
def texts : List String :=
  ["", " ", "a", "A", "a b", "\"", "\\", "\\\"", "\"a\"", "a\" \"b", "'", "\n", "\\n", "\r\n", "\t",
    "é", "e\u0301", "→", "😀", "1", "true", "none", "[]", "KatLang.Expr.num 1"]

-- Parameter lists: names and kinds at every depth, the delimiter, order, length and multiplicity.
#guard toldApart
  [[], [named "x"], [named "y"], [collecting "x"], [metaNamed "x"], [named "x", named "y"], [named "y", named "x"],
    [named "x", named "x"], [named "x", collecting "y"], [.sequenceValue []], [.listValue []], [.unpacking []],
    [.sequenceValue [named "x"]], [.sequenceValue [named "x", named "y"]], [.sequenceValue [named "y", named "x"]],
    [.listValue [named "x", named "y"]], [.unpacking [named "x", named "y"]],
    [.sequenceValue [named "x", collecting "y"]], [.sequenceValue [named "x", .listValue [named "y"]]],
    [.sequenceValue [named "x", .listValue [collecting "y"]]], [.sequenceValue [named "x", .sequenceValue [named "y"]]],
    [.sequenceValue [named "x"], .sequenceValue [named "y"]], [.sequenceValue [.sequenceValue [named "x", named "y"]]]]
  (user 14 true ·) (fun _ _ => .parameters)
#guard toldApart (texts.map fun text => [named text]) (user 14 true ·) (fun _ _ => .parameters)

/-- Clause heads that differ in a literal's kind or value, a binder's name or marker, the delimiter, the
    order or the length. -/
def heads : List Pattern :=
  [.litInt 0, .litInt 1, .litInt (-1), .litString "1", .litString "x", .litBool true, .litBool false, .litString "true",
    .bind "x", .bind "y", .bind "x" true, .sequenceValue [], .listValue [], .sequenceValue [.bind "x"],
    .sequenceValue [.bind "x", .bind "y"], .sequenceValue [.bind "y", .bind "x"], .sequenceValue [.bind "x", .bind "x"],
    .listValue [.bind "x", .bind "y"], .sequenceValue [.bind "x", .bind "y" true], .sequenceValue [.bind "x", .litInt 1],
    .sequenceValue [.bind "x", .listValue [.bind "y"]], .sequenceValue [.bind "x", .listValue [.bind "y" true]],
    .sequenceValue [.bind "x", .sequenceValue [.bind "y"]], .listValue [.listValue [.litString "x"]]]
#guard toldApart heads family (fun _ _ => .branches)
#guard toldApart (texts.map .litString) family (fun _ _ => .branches)
#guard toldApart (texts.map (.bind ·)) family (fun _ _ => .branches)
-- Two heads that accept the same inputs under other names are two written heads.
#guard Pattern.isMatchEquivalent (.sequenceValue [.bind "x", .bind "y"]) (.sequenceValue [.bind "a", .bind "b"])
#guard difference (family (.sequenceValue [.bind "x", .bind "y"])) (family (.sequenceValue [.bind "a", .bind "b"])) ==
  some .branches
-- A branch list keeps its order, its length and the declaration of each body.
#guard toldApart [[(1, 15), (2, 16)], [(2, 16), (1, 15)], [(1, 16), (2, 15)], [(1, 15), (2, 15)], [(1, 15)],
    [(1, 15), (2, 16), (2, 16)], []]
  (fun branches => .conditional none [] (branches.map fun (head, body) => ⟨.litInt head, user body true⟩) (shared 14))
  (fun _ _ => .branches)

/-- Written expressions that differ in one field: a constructor, a name, a literal, an operator, an
    operand, a link, a selector, an argument, a stored fallback, a block's declaration, an order or a
    length. -/
def forms : List Expr :=
  let x := Expr.resolve "x"; let y := Expr.resolve "y"; let z := Expr.resolve "z"
  let m := Expr.resolve "m"
  [x, y, .param "x", .stringLiteral "x", .num 0, .num 1, .num (-1), .stringLiteral "1", .boolLiteral true,
    .boolLiteral false, .stringLiteral "true",
    -- Operators and their operands, by position and by grouping.
    .unary .minus x, .unary .not x, .unary .minus y, .unary .minus (.num 1), .unary .minus (.unary .minus x),
    .binary .add x y, .binary .add y x, .binary .sub x y, .binary .add (.binary .add x y) z,
    .binary .add x (.binary .add y z),
    -- Comparison chains: the first operand, each link's operator and operand, their order and number.
    .comparison x [], .comparison x [⟨.lt, y⟩], .comparison y [⟨.lt, x⟩], .comparison x [⟨.le, y⟩],
    .comparison x [⟨.lt, z⟩], .comparison x [⟨.lt, y⟩, ⟨.lt, z⟩], .comparison x [⟨.lt, z⟩, ⟨.lt, y⟩],
    .comparison x [⟨.lt, y⟩, ⟨.le, z⟩], .comparison (.comparison x [⟨.lt, y⟩]) [⟨.lt, z⟩],
    -- Selection, lists, captures, spreads and the empty sequence.
    .index x [], .index x [.num 0], .index x [.num 1], .index x [.num 0, .num 1], .index x [.num 1, .num 0],
    .index y [.num 0], .emptySequence, .listLiteral [], .capture [], .listLiteral [x], .capture [x],
    .listLiteral [x, y], .listLiteral [y, x], .listLiteral [x, x], .listLiteral [x, y, y], .capture [x, y],
    .listLiteral [.listLiteral [x], y], .listLiteral [.listLiteral [x, y]], .sequenceSpread x,
    .sequenceSpread (.sequenceSpread x), .capture [.sequenceSpread x],
    -- Calls and dot edges: an absent argument bundle is not the empty one, and the stored fallback counts.
    .call x [], .call x [y], .call y [x], .call x [y, z], .call x [z, y], .call (.call x [y]) [z],
    .dotMember x "m" m none, .dotMember x "m" m (some []), .dotMember x "m" m (some [y]),
    .dotMember x "m" m (some [y, z]), .dotMember x "m" m (some [z, y]), .dotMember x "m" (.param "m") none,
    .dotMember x "m" (.resolve "n") none, .dotMember x "m" (.num 1) none, .dotMember x "n" m none,
    .dotMember y "m" m none, .dotMember (.dotMember x "m" m none) "m" m none,
    -- Blocks: a builtin is its tag, every other block its declaration, a module's or an unmarked one included.
    .algorithmExpr (.builtin .tickBuiltin), .algorithmExpr (.builtin .countBuiltin), .algorithmExpr (user 15 true),
    .algorithmExpr (user 16 true), .algorithmExpr ((user 15 true).withDeclarationId (some (.module 15))),
    .algorithmExpr ((user 15 true).withDeclarationId (some (.syntax 15))),
    .algorithmExpr ((user 15 true).withDeclarationId none), .call (.algorithmExpr (user 15 true)) [],
    .dotMember (.algorithmExpr (user 15 true)) "m" m none]

-- One comparison in every part that writes an expression: a row, an own `open` target, an alias's
-- target and an alias's own `open` target.
#guard toldApart forms (fun e => .mk none [] [] [] [e] (shared 14)) (fun _ _ => .output)
#guard toldApart forms (fun e => .mk none [] [e] [] [] (shared 14)) (fun _ _ => .opens)
#guard toldApart forms (fun e => .alias none [] [] e (shared 14))
  (fun a b => .aliasTarget (aliasDeclarationTargetName a) (aliasDeclarationTargetName b))
#guard toldApart forms (fun e => .alias none [e] [] (.resolve "T") (shared 14)) (fun _ _ => .aliasOpens "T")
#guard toldApart (texts.map .stringLiteral ++ texts.map .resolve ++ texts.map .param)
  (fun e => .mk none [] [] [] [e] (shared 14)) (fun _ _ => .output)
#guard toldApart (texts.map fun name => .dotMember (.resolve "x") name (.resolve "m") none)
  (fun e => .mk none [] [] [] [e] (shared 14)) (fun _ _ => .output)
-- A row list keeps its order, its length and its repetitions.
#guard toldApart [[], [.num 1], [.num 1, .num 2], [.num 2, .num 1], [.num 1, .num 1], [.num 1, .num 2, .num 2]]
  (fun rows => .mk none [] [] [] rows (shared 14)) (fun _ _ => .output)

/-! ## 10. Where a difference is found, and which one is reported -/

/-- Declaration 14 with the one row `block`. -/
def holdingBlock (block : Algorithm) : Algorithm := .mk none [] [] [] [.algorithmExpr block] (shared 14)

-- An enclosing expression does not read a block's contents: two contents of declaration 15 leave the
-- rows, the target and the branch that hold it equal, and the conflict is the block's own
-- (`parameters`), at its own occurrence.
#guard writtenExprsAgree (.algorithmExpr (user 15 true [named "x"])) (.algorithmExpr (user 15 true [named "y"]))
#guard [holdingBlock, fun block => .conditional none [] [⟨.litInt 1, block⟩] (shared 14),
    fun block => .alias none [] [] (.dotMember (.algorithmExpr block) "m" (.resolve "m") none) (shared 14),
    fun block => .mk none [] [.algorithmExpr block] [] [] (shared 14)].all fun holder =>
  difference (holder (user 15 true [named "x"])) (holder (user 15 true [named "y"])) == some .parameters &&
    difference (holder (user 15 true [named "x"])) (holder (user 15 true [named "x"])) == none
-- Two unmarked blocks project to one absent declaration in the tree as built. The identified tree, which
-- admission judges, gives each its own, so the rows that hold them differ.
def unmarkedBlocks : Expr :=
  .listLiteral [.algorithmExpr (holdingBlock (alg [] [] [] [.num 1])), .algorithmExpr (holdingBlock (alg [] [] [] [.num 1]))]
#guard declarationConflict? unmarkedBlocks == none
#guard declarationConflict? (identified unmarkedBlocks) == some .output
#guard refusedWith unmarkedBlocks (.declarationConflict .output)

-- Two parts differ in one occurrence: the parameters are read before the rows.
#guard difference (user 14 true [named "x"]) (user 14 false [named "y"]) == some .parameters
-- Several occurrences differ: every one is compared with the first of its identity, in admission order.
#guard declarationDifferences (.listLiteral ([user 14 true, user 24 true [named "x"], user 24 true [named "y"],
    user 14 false, user 14 true, user 14 false [named "z"], family (.litInt 1)].map .algorithmExpr)) ==
  [.parameters, .output, .parameters, .kind .algorithm .family]
-- Within one rank the first in admission order is reported, in either order.
#guard reported [user 14 true, user 14 false, user 24 true [named "x"], user 24 true [named "y"]] == some .output
#guard reported [user 24 true [named "x"], user 24 true [named "y"], user 14 true, user 14 false] == some .parameters

/-- Pairs that differ in one part each, by falling rank: rows, own `open` targets, own declarations, an
    alias's kind and an alias's target. -/
def conflictsByRank : List (List Algorithm × DeclarationField) :=
  [([user 14 true, user 14 false], .output),
    ([.mk none [] [.resolve "L"] [] [] (shared 50), .mk none [] [.resolve "M"] [] [] (shared 50)], .opens),
    ([.mk none [] [] [privateProp "P" (ten 1)] [] (shared 51), .mk none [] [] [privateProp "Q" (ten 1)] [] (shared 51)],
      .declarations),
    ([.alias none [] [] (.resolve "T") (shared 52), .alias none [] [] (.resolve "T") (shared 52) false], .aliasKind "T" true),
    ([.alias none [] [] (.resolve "T") (shared 53), .alias none [] [] (.resolve "U") (shared 53)], .aliasTarget "T" "U")]
-- The lowest rank is reported wherever it stands, before or after the higher ones.
#guard (List.range conflictsByRank.length).all fun n =>
  let pairs := conflictsByRank.take (n + 1)
  let expected := (pairs.getLast?).map (·.2)
  reported (pairs.flatMap (·.1)) == expected && reported (pairs.reverse.flatMap (·.1)) == expected

/-- An algorithm of the declaration 40 under a host-supplied level: the declaration `id` with the own
    declarations `props`. -/
def underLevel (id : Nat) (props : List PropDef) : Algorithm :=
  .mk (some (.mk none [] [] props [] [] none (shared id))) [] [] [] [.num 0] (shared 40)

-- SCOPE FIRST: a level that comes before the first algorithm of its declaration lends its lists, and
-- the first algorithm is then the reference for the body of every later one.
#guard reported [underLevel 14 [], user 14 true [named "x"], user 14 true [named "x"]] == none
#guard reported [underLevel 14 [], user 14 true [named "x"], user 14 true [named "y"]] == some .parameters
#guard reported [underLevel 14 [], user 14 true, user 14 false] == some .output
#guard reported [underLevel 14 [privateProp "P" (ten 1)], user 14 true] == some .declarations
-- A member of a host-supplied level is an occurrence of its declaration.
#guard reported [underLevel 41 [privateProp "F" (user 14 true [named "x"])], user 14 true [named "x"]] == none
#guard reported [underLevel 41 [privateProp "F" (user 14 true [named "x"])], user 14 true [named "y"]] == some .parameters
-- An occurrence's own parent is its wiring: an unchanged copy under another host level is one
-- declaration, and a changed one is refused for what changed.
#guard difference ((user 14 true [named "x"]).withParent (some (hostLevel 0)))
  ((user 14 true [named "x"]).withParent (some (hostLevel 1))) == none
#guard difference ((user 14 true [named "x"]).withParent (some (hostLevel 0)))
  ((user 14 true [named "y"]).withParent (some (hostLevel 1))) == some .parameters

/-! ## 11. Both admission checks

The program check and the algorithm check of the program's root report one first violation, each public
entry translates it to `IllegalInEval` with the part's message and returns its state, and the public run
stops there: the first row's `tick()` never runs. The four changed copies change what the copies of the
C# rows B-T1p, B-T1, `branches: a branch pattern` and B-T2 change (`DeclarationAdmissionTests`). -/

/-- `tick(), F(7), G(7)` over two occurrences `F` and `G`, beside `T(x) = x` and `U(x) = x + 1`. -/
def calling (f g : Algorithm) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" f, privateProp "G" g, privateProp "T" (alg ["x"] [] [] [.param "x"]),
      privateProp "U" (alg ["x"] [] [] [.binary .add (.param "x") (.num 1)])]
    [.call (.resolve "tick") [], .call (.resolve "F") [.num 7], .call (.resolve "G") [.num 7]])

/-- Check the error and the first row's counter directly on the validation entries and on the run. -/
private def refusedAt {α : Type} (field : DeclarationField) : EvalOutcome α × EvalState → Bool
  | (.error (.illegalInEval message), state) =>
      message == declarationConflictMessage field && state.tickCounter == 0 &&
        reprStr state == reprStr EvalState.empty
  | _ => false

/-- Refused for `field` by both checks, both entries and the public run, each leaving its state empty. -/
def refusedByBoth (e : Expr) (field : DeclarationField) : Bool :=
  verdict e == some (.declarationConflict field) &&
    refusedAt field ((runResultM e []).runState EvalState.empty) &&
    refusedAt field ((validateExplicitParamOutputInvariantExpr (identified e)).runState EvalState.empty) &&
    match identified e with
    | .algorithmExpr root =>
        (match checkAlgorithmAdmission root with
          | .error violation => violation == .declarationConflict field
          | .ok () => false) &&
        refusedAt field ((validateExplicitParamOutputInvariant root).runState EvalState.empty)
    | _ => false

/-- Both validation entries succeed before any tick. The run returns `value` and counts one tick. -/
def admittedByBoth (e : Expr) (value : String) : Bool :=
  let admittedAt : EvalOutcome Unit × EvalState → Bool
    | (.ok (), state) => state.tickCounter == 0
    | _ => false
  verdict e == none &&
    admittedAt ((validateExplicitParamOutputInvariantExpr (identified e)).runState EvalState.empty) &&
    (match identified e with
      | .algorithmExpr root =>
          (checkAlgorithmAdmission root).isOk &&
            admittedAt ((validateExplicitParamOutputInvariant root).runState EvalState.empty)
      | _ => false) &&
    match (runResultM e []).runState EvalState.empty with
    | (.ok result, state) => neutral result == value && state.tickCounter == 1
    | _ => false

/-- Per part: the first occurrence, a changed copy, the part reported, and the value of the program
    whose changed copy has a declaration of its own. -/
def bodyCopies : List (Algorithm × Algorithm × DeclarationField × String) :=
  let rows (x : Ident) (e : Expr) : Algorithm := .mk none [named x] [] [] [e] (shared 14)
  let branches (n : Int) : Algorithm := .conditional none []
    [⟨.litInt n, (alg [] [] [] [.num 10]).withDeclarationId (shared 15)⟩,
      ⟨.bind "x", (alg [] [] [] [.param "x"]).withDeclarationId (shared 16)⟩] (shared 14)
  [(rows "x" (.param "x"), rows "y" (.binary .add (.param "y") (.num 1)), .parameters, "S[1, 7, 8]"),
    (rows "x" (.param "x"), rows "x" (.binary .add (.param "x") (.num 1)), .output, "S[1, 7, 8]"),
    (branches 0, branches 7, .branches, "S[1, 7, 10]"),
    (.alias none [] [] (.resolve "T") (shared 14), .alias none [] [] (.resolve "U") (shared 14),
      .aliasTarget "T" "U", "S[1, 7, 8]")]

#guard bodyCopies.all fun (first, changed, field, value) =>
  refusedByBoth (calling first changed) field &&
    admittedByBoth (calling first first) "S[1, 7, 7]" &&
    admittedByBoth (calling first (changed.withDeclarationId (shared 60))) value

/-- One violation of each rule, in the order of the admission check: a host token on two levels, a
    declaration conflict, a repeated name, and the walk's (parameters without output). -/
def ruleViolations : List (List PropDef × AdmissionViolation) :=
  let under (props : List PropDef) := (alg [] [] [] [.num 0]).withParent (some (.mk none [] [] props [] [] none (some (.host 0))))
  [([privateProp "H" (under []), privateProp "I" (under [privateProp "P" (ten 1)])], .hostIncoherent 0),
    ([privateProp "A" (user 14 true), privateProp "B" (user 14 false)], .declarationConflict .output),
    ([privateProp "D" (ten 1), privateProp "D" (ten 1)], .duplicateProperty "D"),
    ([privateProp "W" (.mk none [named "x"] [] [] [])], .explicitParamsRequireOutput)]
-- One tree holds all four, the first rule's violation last. Each rule is reported once the ones before
-- it pass.
#guard (List.range (ruleViolations.length + 1)).all fun n =>
  let left := ruleViolations.drop n
  verdict (.algorithmExpr (alg [] [] (left.reverse.flatMap (·.1)) [.num 0])) == left.head?.map (·.2)

end KatLangTests.DeclarationIdentityCoherence
