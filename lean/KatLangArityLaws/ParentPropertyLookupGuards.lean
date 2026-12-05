import KatLangArityLaws.ParentPropertyLookup

open KatLang KatLang.ParentPropertyLookup

/-!
# Executable cases of the structural parent declaration search (December 2026)

The theorems of `ParentPropertyLookup.lean` hold for every chain and name. These guards run the
compiled definitions on hand-built chains and check concrete results: the one walk
`parentProperty?`, the two lookups derived from it (`lookupInParentsDirect`,
`lookupInParentsStructuralProperty`), their former definitions (`legacy*`) and the ownership-first
chain `lookupLexicalPropertyRaw` that consumes the structural lookup. The cases cover duplicate,
shadowed and absent names, private declarations, module boundaries, host parent levels, an activated
level with parameters and a branch, unusual chains, the current head's own level and the independent
opens pass. Identity slots distinguish the duplicate declarations and shadowed levels. The walk still
selects a level's first declaration of a duplicated name; its consumers refuse that selection
(`parentPropertyDuplicate?`, owner decision 2026-12-05), which the duplicate refusal section checks.
-/

namespace KatLang.ParentPropertyLookupGuards

/-- A level of a hand-built chain. -/
def lvl (props : List PropDef) (parent : Option ScopeCtx := none) (id : Option PropertyIdentity := none)
    (params : List Ident := []) (act : Option Nat := none) (branches : List CondBranch := [])
    (opens : List Expr := []) : ScopeCtx :=
  .mk parent params opens props [] branches act id

/-- A declaration named `name` whose identity slot is `.syntax n`. -/
def decl (name : Ident) (n : Nat) (isPublic : Bool := false) (body : Algorithm := alg [] [] [] [.num n]) :
    PropDef :=
  { name := name, alg := body, isPublic := isPublic, identity := some (.syntax n) }

/-- A body that is a loaded module's own declaration. -/
def moduleBody (n : Nat) : Algorithm := .mk none [] [] [] [.num 0] (some (.module n))

/-- The selected level's and declaration's identities. -/
def found? (sc : ScopeCtx) (name : Ident) : Option (Option PropertyIdentity × Option PropertyIdentity) :=
  (parentProperty? sc name).map fun (level, prop) => (level.declarationId, prop.identity)

/-- The level the direct lookup wired its member under, by identity. -/
def directParent? (sc : ScopeCtx) (name : Ident) : Option (Option PropertyIdentity) :=
  (lookupInParentsDirect sc name).map fun member => member.parent.bind ScopeCtx.declarationId

/-- Every derived result equals its former definition, printed in full. -/
def agreesWithLegacy (sc : ScopeCtx) (name : Ident) : Bool :=
  reprStr (lookupInParentsDirect sc name) == reprStr (legacyLookupInParentsDirect sc name) &&
  reprStr (lookupInParentsStructuralProperty sc name) == reprStr (legacyLookupInParentsStructuralProperty sc name) &&
  reprStr (lookupInParentsDirect sc name) == reprStr ((lookupInParentsStructuralProperty sc name).map (·.alg))

/-! ## The chain: a root, an activated level with a parameter and a branch, an inner level -/

def root : ScopeCtx :=
  lvl [decl "Q" 1, decl "P" 2, decl "M" 3 (body := moduleBody 7)] (id := some (.syntax 100))

def branch : CondBranch := { pattern := .bind "b", body := alg [] [] [] [.num 0] }

/-- Declares `D` twice (first `.syntax 11`, then `.syntax 12`), shadows `P` and holds a module. -/
def mid : ScopeCtx :=
  lvl [decl "D" 11, decl "P" 13, decl "D" 12, decl "N" 14 (body := moduleBody 8)] (parent := some root)
    (id := some (.syntax 200)) (params := ["x"]) (act := some 7) (branches := [branch])

def inner : ScopeCtx := lvl [decl "P" 21 (isPublic := true)] (parent := some mid) (id := some (.syntax 300))

/- Shadowing: the nearest declaring level wins, `inner`'s `P` over `mid`'s and `root`'s. -/
#guard found? inner "P" == some (some (.syntax 300), some (.syntax 21))
#guard found? mid "P" == some (some (.syntax 200), some (.syntax 13))
/- Duplicates in one level: the level's FIRST declaration wins. -/
#guard found? inner "D" == some (some (.syntax 200), some (.syntax 11))
/- A name only the root declares is found two levels out; an absent name is found nowhere. -/
#guard found? inner "Q" == some (some (.syntax 100), some (.syntax 1))
#guard found? inner "Z" == none
#guard (lookupInParentsDirect inner "Z").isNone && (lookupInParentsStructuralProperty inner "Z").isNone
/- Any visibility: `mid`'s `D` is private and still selected. -/
#guard (parentProperty? inner "D").any fun (_, prop) => !prop.isPublic

/- The member is wired under the level that declares it — the activated level itself, activation kept. -/
#guard directParent? inner "D" == some (some (.syntax 200))
#guard (lookupInParentsDirect inner "D").any fun member => member.parent.any (·.activation == some 7)
/- MODULE BOUNDARIES: a loaded module's own declaration is wired under the chain's ROOT level, not
    under the level that declares it; its owner is still that level. -/
#guard directParent? inner "N" == some (some (.syntax 100))
#guard (lookupInParentsStructuralProperty inner "N").any fun r => r.owner.declarationId == some (.syntax 200)
#guard directParent? inner "M" == some (some (.syntax 100))

/-! ## The rebuilt owner -/

/- THE OWNER'S IDENTITY: rebuilt from the declaring level `mid` — its identity slot, its parameter
    `x` as a normal pattern, its own parent `root` (never `mid` itself, as `Algorithm.forOpens mid`
    would have it); its scope is `mid` without the activation and the branch. -/
#guard (lookupInParentsStructuralProperty inner "D").any fun r =>
  r.owner.declarationId == some (.syntax 200) && Algorithm.params r.owner == ["x"] &&
  r.owner.parent.bind ScopeCtx.declarationId == some (.syntax 100) &&
  reprStr r.owner.asScopeCtx ==
    reprStr (ScopeCtx.mk (some root) ["x"] [] mid.props [] [] none (some (.syntax 200)))
#guard (Algorithm.forOpens mid).parent.bind ScopeCtx.declarationId == some (.syntax 200)
/- The binding is the selected declaration; the member is its algorithm under `mid`. -/
#guard (lookupInParentsStructuralProperty inner "D").any fun r =>
  r.binding.identity == some (.syntax 11) && r.openAccess.isNone && r.openAdmissions.isEmpty

/-! ## Host parent levels -/

def hostRoot : ScopeCtx := lvl [decl "H" 31] (id := some (.host 4))
def hostLeaf : ScopeCtx := lvl [] (parent := some hostRoot) (id := some (.host 9))

/- The owner rebuilt from a host level carries the level's token and its whole host chain. -/
#guard (lookupInParentsStructuralProperty hostLeaf "H").any fun r =>
  r.owner.declarationId == some (.host 4) && r.owner.asScopeCtx.hostChain == hostRoot.hostChain
#guard directParent? hostLeaf "H" == some (some (.host 4))

/-! ## Unusual chains -/

/-- A deep chain declaring the name only at its outermost level. -/
def deep : ScopeCtx :=
  (List.range 6).foldl (fun chain n => lvl [decl s!"L{n}" (40 + n)] (parent := some chain) (id := some (.syntax (50 + n))))
    (lvl [decl "Far" 41] (id := some (.syntax 49)))
#guard found? deep "Far" == some (some (.syntax 49), some (.syntax 41))
#guard found? deep "L3" == some (some (.syntax 53), some (.syntax 43))

/-- Both levels contain the same declaration. Only the nearer level has a parent. -/
def twin : ScopeCtx := lvl [decl "T" 61] (parent := some (lvl [decl "T" 61]))
#guard (parentProperty? twin "T").any fun (level, _) => level.parent.isSome
/- A parentless level that declares nothing finds nothing. -/
#guard found? (lvl []) "P" == none
/-- The walk consults no `open`: a name only the level's open target provides is not declared there. -/
def opening : ScopeCtx :=
  lvl [] (parent := some root) (opens := [.algorithmExpr (alg [] [] [publicProp "O" (alg [] [] [] [.num 9])] [])])
#guard found? opening "O" == none

/- Every case agrees with the former definitions, and the direct member is the structural one's. -/
#guard [(inner, "P"), (mid, "P"), (inner, "D"), (inner, "Q"), (inner, "Z"), (inner, "N"), (inner, "M"),
  (hostLeaf, "H"), (hostLeaf, "Z"), (deep, "Far"), (deep, "L3"), (deep, "Z"), (twin, "T"), (lvl [], "P"),
  (opening, "O"), (opening, "Q")].all fun (sc, name) => agreesWithLegacy sc name

/-! ## The current head and the opens pass (`lookupLexicalPropertyRaw`) -/

/-- A head algorithm under `inner`, with a structural parameter pattern, a local `L` and an `open`
    providing `O` and a competing `P`. -/
def head : Algorithm :=
  .mk (some inner) [.sequenceValue [.capture { name := "s" }]]
    [.algorithmExpr (alg [] [] [decl "O" 72 (isPublic := true), decl "P" 73 (isPublic := true)] [])]
    [decl "L" 71] [.num 0] (some (.syntax 400))

def raw (name : Ident) : Except Error ResolvedProperty :=
  let ctx := { EvalCtx.empty.push head with headScope := some (head.asScopeCtx.withActivation 5) }
  runEvalM (lookupLexicalPropertyRaw head name ctx)

/- A head hit keeps the head's structural parameter pattern on the owner and wires the child under
   the active head scope. -/
#guard match raw "L" with
  | .ok r => r.owner.declarationId == some (.syntax 400) && reprStr r.owner == reprStr head &&
      r.binding.identity == some (.syntax 71) && r.alg.parent.any (·.activation == some 5)
  | .error _ => false
/- A parent-chain hit IS the structural lookup's result. -/
#guard match raw "Q" with
  | .ok r => reprStr (some r) == reprStr (lookupInParentsStructuralProperty inner "Q")
  | .error _ => false
/- A parent-chain hit whose declaring level declares the name twice is refused, the opens unconsulted. -/
#guard match raw "D" with
  | .error (.duplicateProperty "D") => true
  | _ => false
/- The opens pass runs only after the whole structural walk misses: `O` comes from the head's open. -/
#guard match raw "O" with
  | .ok r => r.binding.identity == some (.syntax 72) && r.openAccess.isSome &&
      (lookupInParentsStructuralProperty inner "O").isNone
  | .error _ => false
/- The enclosing level's P (21) wins over P (73) in the head's open target. -/
#guard match raw "P" with
  | .ok r => r.binding.identity == some (.syntax 21) && r.openAccess.isNone && r.openAdmissions.isEmpty
  | .error _ => false
#guard match raw "Z" with
  | .error (.unknownName "Z") => true
  | _ => false

/-! ## `lookupLexicalDirect` is the walk from the algorithm's own level -/

#guard ["L", "D", "N", "P", "Z"].all fun name =>
  reprStr (lookupLexicalDirect head name) == reprStr (lookupInParentsDirect head.asScopeCtx name)

/-! ## The duplicate refusal (`parentPropertyDuplicate?`, owner decision 2026-12-05)

The refusal is local to the requested name and the NEAREST declaring level: `mid` declares `D` twice,
so every chain whose walk reaches `mid` for `D` refuses it; `inner`'s unique `P` shadows `mid`'s, and
`mid`'s duplicate of `D` refuses neither `mid`'s `P` nor `root`'s `Q`. -/

/-- The refusal names `name`. (`Error` has no `BEq`.) -/
def refuses (name : Ident) : Option Error → Bool
  | some (.duplicateProperty n) => n == name
  | _ => false

#guard refuses "D" (parentPropertyDuplicate? inner "D")
#guard refuses "D" (parentPropertyDuplicate? mid "D")
#guard [(inner, "P"), (mid, "P"), (inner, "Q"), (inner, "N"), (inner, "Z"), (hostLeaf, "H"), (deep, "Far"),
  (twin, "T"), (opening, "O")].all fun (sc, name) => (parentPropertyDuplicate? sc name).isNone
/- A nearer unique declaration shadows a farther duplicate. -/
def shadowsDuplicate : ScopeCtx := lvl [decl "D" 81] (parent := some mid) (id := some (.syntax 800))
#guard (parentPropertyDuplicate? shadowsDuplicate "D").isNone &&
  found? shadowsDuplicate "D" == some (some (.syntax 800), some (.syntax 81))
/- The refused selection is still the walk's: the declaring level and its FIRST declaration. -/
#guard found? inner "D" == some (some (.syntax 200), some (.syntax 11))
/- `declaresMoreThanOnce` counts the name over the whole level, any visibility, and nothing else. -/
#guard declaresMoreThanOnce mid.props "D" && !declaresMoreThanOnce mid.props "P" &&
  !declaresMoreThanOnce mid.props "Z" && declaresMoreThanOnce [decl "A" 1, decl "B" 2, decl "A" 3 (isPublic := true)] "A"
/- An `open` target's head and a static reference's head refuse a duplicated name the same way. -/
#guard refuses "D" (openTargetHeadDuplicate? (.resolve "D") (EvalCtx.empty.push head))
#guard refuses "D" (openTargetHeadDuplicate? (.dotMember (.resolve "D") "X" (.resolve "X") none) (EvalCtx.empty.push head))
#guard (openTargetHeadDuplicate? (.resolve "P") (EvalCtx.empty.push head)).isNone
#guard (openTargetHeadDuplicate? (.resolve "D") EvalCtx.empty).isNone

end KatLang.ParentPropertyLookupGuards
