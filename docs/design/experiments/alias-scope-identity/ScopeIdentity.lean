import KatLang

/-! Alias scope identity: Lean's value comparison of a declaring scope (`cacheScopeShape`, `propertyKeyOwner`, the
    host and component marks) beside C#'s reference comparison (`StructuralOwnerIdentity.FromScope`,
    `PropertyDeclaringOwner.CacheIdentityOfLevel`), with the activation chain held fixed. See README.md.

    The file runs against the repository's build: `lake env lean ../docs/design/experiments/alias-scope-identity/ScopeIdentity.lean`
    from `lean/`. It prints nothing and exits 0 when every guard holds. -/
namespace ScopeIdentity
open KatLang

/-! ## 1. The C3 rows record no binding cell

    `CrossExposure.lean` compares binding-cell keys of two aliases whose row is the parameter `p`. A parameter row IS
    the parameter's own cell (NEED-01): `aliasBindingCell` never computes, looks up or records a key for it. C#'s
    `AliasBindingCell` returns `SupplyCell(...)` for an `Expr.Param` target before it computes a key. So the C3 key
    comparison in that fixture is a direct key call. Transporting its parameter rows establishes no alias cell. -/

theorem parameterRowNeverKeyed (wired : Algorithm) (name : Ident) (ctx : EvalCtx) :
    aliasBindingCell wired (.param name) ctx = supplyNeed (.param name) (ctx.push wired) [] := rfl

/-! ## 2. A runtime witness: two owner views, one row, one or two binding cells

    The C3 shape with a runtime row. F(k) declares two owner views L and M of ONE declaration. Each view has the
    slots A (exported) and B (local-only on k); each slot holds an alias whose row is `Pick(tick()).Algorithm`, so
    reading the alias establishes its binding cell, and `(10, 10)` means one cell and `(10, 100)` two (the second
    establishment ticks again and selects `Hun`). The rows read `L.A(1)` and `M.B(1)`.

    In the permuted pair the alias declaration in L's exported slot A is the declaration in M's local-only slot B. The
    two reads share the declaration and F's binding context (`F`'s call owns the invocation the exported key reads and
    is the nearest activation the local-only key reads), so the binding-cell keys differ only in the declaring owner. -/

/-- The neutral value encoding shared with the C# harness (`LeanObsTemplate.SharedDefinitions`). -/
partial def neutral : Result -> String
  | .atom n => toString n
  | .str s => "'" ++ s ++ "'"
  | .bool b => Result.boolText b
  | .sequenceValue rs => "S[" ++ String.intercalate ", " (rs.map neutral) ++ "]"
  | .listValue rs => "L[" ++ String.intercalate ", " (rs.map neutral) ++ "]"
  | .callRef _ => "CallReference"
  | .argView _ => "CallReference"
  | .deferred _ => "Deferred"
  | .pendingList _ => "Deferred"

/-- One plain run: its neutral value (or `err`) and the number of binding cells it recorded. -/
def observe (e : Expr) : String × Nat :=
  match (runResultM e []).runState EvalState.empty with
  | (.ok value, state) => (neutral value, state.aliasCells.length)
  | (.error _, state) => ("err", state.aliasCells.length)

/-- Inspect the two entries actually installed during a successful run. Component marks distinguish their
    addresses; the caller specifies whether their printed remainders also distinguish them. -/
def distinctRecordedKeys (e : Expr) (sameRemainder : Bool) : Bool := Id.run do
  let (.ok _, s) := (runResultM e []).runState EvalState.empty | return false
  let [(.key a, addrA), (.key b, addrB)] := s.aliasCells | return false
  return addrA != addrB && a.hostMarks == b.hostMarks && a.componentMarks != b.componentMarks &&
    ((a.remainder == b.remainder) == sameRemainder)

def row : Expr := .dotCall (.call (.resolve "Pick") [.call (.resolve "tick") []]) "Algorithm" none

def aliasOf (declaration : Nat) : Algorithm := .alias none [] [] row (some (.shared declaration))

/-- An owner view of declaration `owner`: slot A (exported) holds alias `first`, slot B (local-only on `k`) holds
    alias `second`; `a` and `b` are the slots' property identities (`none`: identification assigns fresh ones). -/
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

/-- UNMARKED SYNTHETIC (the C3 tree with a runtime row): one owner declaration, no view tokens, and the SAME property
    identities in both views while the slots' alias declarations change places. -/
def unmarkedC3 : Expr := program (view 7 8 (.shared 20) (shared 10) (shared 11)) (view 8 7 (.shared 20) (shared 10) (shared 11)) "B"

/-- `runResultM` (so `observe`) identifies the program and runs the public admission check before it evaluates. -/
def admitted (e : Expr) : Bool :=
  match checkProgramAdmission ((identifyPropertyExpr e).run' 0) with
  | .ok _ => true
  | .error _ => false

/-- The first public admission diagnostic of the identified program, if any. -/
def verdict (e : Expr) : Option AdmissionViolation :=
  match checkProgramAdmission ((identifyPropertyExpr e).run' 0) with
  | .ok _ => none
  | .error v => some v

-- SINCE 7 DECEMBER 2026 (owner decision, option D) the unmarked tree is REFUSED at public admission, before
-- evaluation: property identity 10 denotes two definitions (alias 7 in L, alias 8 in M), and owner declaration 20
-- presents two different property lists without view tokens. The property identity conflict is reported first
-- (`declarationIdentityViolation?`). Until then no admission check related a property identity to its algorithm, or a
-- declaration to its property lists, and this tree returned `(10, 10)` from ONE binding cell: M.B read the cell L.A
-- established. That former run is pinned in `KatLangArityLaws/IdentityCoherenceAdmission.lean` (`Witness`).
#guard !admitted unmarkedC3
#guard verdict unmarkedC3 == some (.propertyIdentityConflict 10 "A" "A")
#guard observe unmarkedC3 == ("err", 0)

-- Either provenance annotation ALONE fixes one rule and leaves the other broken, so both trees are refused too.
-- Fresh property identities (what identification gives slots the encoder does not mark), no view tokens: the owner
-- view rule refuses it (formerly `(10, 100)`, two cells).
#guard verdict (program (view 7 8 (.shared 20) none none) (view 8 7 (.shared 20) none none) "B")
  == some (.ownerViewConflict "shared 20")
#guard observe (program (view 7 8 (.shared 20) none none) (view 8 7 (.shared 20) none none) "B") == ("err", 0)
-- View tokens (what the encoder gives every owned level once one declaration has two component lists), with the
-- shared slot identities kept: the property identity rule refuses it (formerly `(10, 100)`, two cells).
#guard verdict (program (view 7 8 (.sharedView 20 1) (shared 10) (shared 11)) (view 8 7 (.sharedView 20 2) (shared 10) (shared 11)) "B")
  == some (.propertyIdentityConflict 10 "A" "A")
#guard observe (program (view 7 8 (.sharedView 20 1) (shared 10) (shared 11)) (view 8 7 (.sharedView 20 2) (shared 10) (shared 11)) "B")
  == ("err", 0)
-- Both annotations, the distinctly encoded permutation, separate the owners: `(10, 100)`, two cells.
#guard admitted (program (view 7 8 (.sharedView 20 1) none none) (view 8 7 (.sharedView 20 2) none none) "B")
#guard observe (program (view 7 8 (.sharedView 20 1) none none) (view 8 7 (.sharedView 20 2) none none) "B") == ("S[10, 100]", 2)

/-- Two identical views (the same identities, the same slots): Lean cannot tell one owner reached twice from two
    owners with equal lists. This models the sharing of the encoded C# DAG. The replay uses the encoder's actual
    expression for that DAG and the record copy with a distinct property list. Option D keeps it admitted: one
    identical unmarked view reached repeatedly is legitimate sharing. -/
def unmarkedCopy : Expr := program (view 7 8 (.shared 20) (shared 10) (shared 11)) (view 7 8 (.shared 20) (shared 10) (shared 11)) "A"

#guard admitted unmarkedCopy && observe unmarkedCopy == ("S[10, 10]", 1)
#guard observe (program (view 7 8 (.sharedView 20 1) (shared 10) (shared 11)) (view 7 8 (.sharedView 20 2) (shared 10) (shared 11)) "A")
  == ("S[10, 100]", 2)

/-! ### Why the unmarked pair merges: the key components under one supplied activation

    Model the two owner levels over one activated F level. This control supplies activation 0 and binding
    context 3; neither number is a trace observation. Their printed owners are equal (no component mark, equal
    `cacheScopeShape`), the exposures are opposite, and both binding-context components are `some 3`. -/

def fLevel (activation : Option Nat) : ScopeCtx := .mk none ["k"] [] [] [] [] activation (some (.syntax 99))

def wiredIn (owner : Algorithm) (slot : Nat) (activation : Option Nat) : Algorithm :=
  match owner.props[slot]? with
  | some p => p.alg.withParent (some ((owner.withParent (some (fLevel activation))).asScopeCtx))
  | none => p0
where p0 : Algorithm := .builtin .tickBuiltin

def fState : EvalState := { lexicalActivations := #[{ values := [], bindingContext := 3, ownsInvocation := true }] }
def anyCtx : EvalCtx := { callStack := [], bindingContext := 99 }

def lUnmarked : Algorithm := view 7 8 (.shared 20) (shared 10) (shared 11)
def mUnmarked : Algorithm := view 8 7 (.shared 20) (shared 10) (shared 11)

#guard aliasCellIsExported (wiredIn lUnmarked 0 (some 0)) && !aliasCellIsExported (wiredIn mUnmarked 1 (some 0))
#guard aliasCellBindingContext (wiredIn lUnmarked 0 (some 0)) anyCtx fState == some 3
#guard aliasCellBindingContext (wiredIn mUnmarked 1 (some 0)) anyCtx fState == some 3
#guard aliasBindingCellKey (wiredIn lUnmarked 0 (some 0)) anyCtx fState == aliasBindingCellKey (wiredIn mUnmarked 1 (some 0)) anyCtx fState
-- The chase visit key of the same two steps is equal too (same declaration, shape and activation chain): a chase
-- that reached both would report the second as a revisit. No run of these trees chases from one to the other.
#guard aliasChaseKey (wiredIn lUnmarked 0 (some 0)) == aliasChaseKey (wiredIn mUnmarked 1 (some 0))
-- With view tokens the owner component, and so both keys, differ.
#guard aliasBindingCellKey (wiredIn (view 7 8 (.sharedView 20 1) (shared 10) (shared 11)) 0 (some 0)) anyCtx fState
  != aliasBindingCellKey (wiredIn (view 8 7 (.sharedView 20 2) (shared 10) (shared 11)) 1 (some 0)) anyCtx fState
#guard aliasChaseKey (wiredIn (view 7 8 (.sharedView 20 1) (shared 10) (shared 11)) 0 (some 0))
  != aliasChaseKey (wiredIn (view 8 7 (.sharedView 20 2) (shared 10) (shared 11)) 1 (some 0))

end ScopeIdentity
