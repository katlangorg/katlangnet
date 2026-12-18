import KatLang
import CoreTests.Common

namespace KatLangTests.ModuleUnits
open KatLang (alg publicProp privateProp runResult Algorithm Error Result PropertyIdentity)

--------------------------------------------------------------------------------
-- Loaded modules — Q-31 H-P + Q-32 I-U (decided 2026-10-06)
--
-- A loaded module is a hygienic source unit rooted at the prelude: wherever it is reached,
-- `Algorithm.withParent` wires it under the chain's root level, so its free names never see
-- its holder's (H-P), and one canonical URL is ONE declaration — `PropertyIdentity.module` —
-- so every holder reaches the one declaration in the one declaring scope: one callable
-- identity (NEED-04) and one open provider (Q-19 D-I) (I-U). Lean has no loader; these
-- guards build the elaborated trees the C# loader produces, and the encoder emits the same
-- mark for every C# loaded-module root (`LeanAstEncoder`, `IsModuleElaborated`).
-- C#: `Evaluator.WithParent`, `ModuleHygieneTests`, `ModuleIdentityTests`.
--------------------------------------------------------------------------------

/-- The loaded module `public V = sum((1, 2))`, marked as module declaration `n`. -/
def sumModule (n : Nat) : Algorithm :=
  (alg [] [] [publicProp "V" (alg [] [] [] [.call (.resolve "sum") [.capture [.num 1, .num 2]]])] [])
    |>.withDeclarationId (some (.module n))

/-- The same text written inline (an ordinary declaration): it sees its definition site. -/
def sumInline : Algorithm :=
  alg [] [] [publicProp "V" (alg [] [] [] [.call (.resolve "sum") [.capture [.num 1, .num 2]]])] []

/-- A site whose own `sum` shadows the prelude's, holding `module` as `M` and reading `M.V`. -/
def shadowingSite (module : Algorithm) : KatLang.Expr :=
  .algorithmExpr (alg [] []
    [privateProp "sum" (alg ["xs"] [] [] [.num 999]), privateProp "M" module]
    [.dotCall (.resolve "M") "V" none])

def evaluatesTo (e : KatLang.Expr) (expected : Result) : Bool :=
  match runResult e with
  | .ok value => value == expected
  | _ => false

-- H-P: the module reads the prelude's `sum`, whatever the site shadows; the inline text reads
-- the site's (its definition site) — the one difference the mark makes.
#guard evaluatesTo (shadowingSite (sumModule 0)) (.atom 3)
#guard evaluatesTo (shadowingSite sumInline) (.atom 999)

-- … inside a parameterized owner too: the module is never wired under the owner's activation.
def ownerSite (module : Algorithm) : KatLang.Expr :=
  .algorithmExpr (alg [] []
    [privateProp "sum" (alg ["xs"] [] [] [.num 999]),
     privateProp "G" (alg ["k"] [] [privateProp "M" module]
       [.binary .add (.dotCall (.resolve "M") "V" none) (.binary .mul (.param "k") (.num 0))])]
    [.call (.resolve "G") [.num 1]])

#guard evaluatesTo (ownerSite (sumModule 0)) (.atom 3)
#guard evaluatesTo (ownerSite sumInline) (.atom 999)

/-- The site's properties are never seen either: a module reading an undeclared `Base` (in C# the
    front end makes it the member's own parameter) finds nothing at the prelude. -/
def baseModule : Algorithm :=
  (alg [] [] [publicProp "V" (alg [] [] [] [.binary .add (.resolve "Base") (.num 1)])] [])
    |>.withDeclarationId (some (.module 0))

def baseSite : KatLang.Expr :=
  .algorithmExpr (alg [] [] [privateProp "Base" (alg [] [] [] [.num 10]), privateProp "M" baseModule]
    [.dotCall (.resolve "M") "V" none])

def failsUnknown (e : KatLang.Expr) (name : String) : Bool :=
  match runResult e with
  | .error err => innermostIsUnknownName name err
  | _ => false

#guard failsUnknown baseSite "Base"

/-- The module `public X = 5`, marked as module declaration `n`. Its member is the module's one
    member declaration wherever the module is held, so it carries a shared identity — exactly as
    the encoder carries the members of a C# module root reached twice (`.shared`). -/
def fiveModule (n : Nat) : Algorithm :=
  (alg [] []
    [{ (publicProp "X" ((alg [] [] [] [.num 5]).withDeclarationId (some (.shared (100 + n)))))
        with identity := some (.shared (100 + n)) }] [])
    |>.withDeclarationId (some (.module n))

-- I-U: two holders of ONE module declaration reach one callable (NEED-04) …
def repeatedCallable (a b : Algorithm) : KatLang.Expr :=
  .algorithmExpr (alg [] []
    [privateProp "P" (alg ["f", "f"] [] [] [.param "f"]),
     privateProp "A" a,
     privateProp "C" (alg [] [] [privateProp "B" b] [.dotCall (.resolve "B") "X" none])]
    [.call (.resolve "P") [.dotCall (.resolve "A") "X" none, .dotCall (.dotCall (.resolve "C") "B" none) "X" none]])

#guard evaluatesTo (repeatedCallable (fiveModule 0) (fiveModule 0)) (.atom 5)

-- … while two declarations (two canonical URLs, however equal their bytes) are two callables.
#guard match runResult (repeatedCallable (fiveModule 0) (fiveModule 1)) with
  | .error err => innermostIsTypeMismatch "Repeated bind equality requires the same callable identity" err
  | _ => false

-- … and one open provider (Q-19 D-I), while two declarations are two.
def openTwoHolders (a b : Algorithm) : KatLang.Expr :=
  .algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" a, privateProp "B" b] [.resolve "X"])

#guard evaluatesTo (openTwoHolders (fiveModule 0) (fiveModule 0)) (.atom 5)

def ambiguousX (e : KatLang.Expr) : Bool :=
  match runResult e with
  | .error err => innermostAmbiguity err
  | _ => false
where
  innermostAmbiguity : Error -> Bool
    | .withContext _ inner => innermostAmbiguity inner
    | .ambiguousOpen name _ => name = "X"
    | _ => false

#guard ambiguousX (openTwoHolders (fiveModule 0) (fiveModule 1))

-- The pre-evaluation alias chase restarts at a module: an alias inside it never resolves through
-- its holder. A host-built holder alias `Helper = M.F` over a module alias `F = Helper` is no static
-- cycle (the module's `Helper` is not the holder's), while the same text written inline is one.
def helperAlias : KatLang.PropDef :=
  privateProp "Helper" (.alias none [] [] (.dotCall (.resolve "M") "F" none) none)

def aliasBody : Algorithm :=
  alg [] [] [publicProp "F" (.alias none [] [] (.resolve "Helper") none)] []

def validates (a : Algorithm) : Bool :=
  match KatLang.runEvalM (KatLang.validateExplicitParamOutputInvariant a) with
  | .ok _ => true
  | _ => false

#guard validates (alg [] [] [helperAlias, privateProp "M" (aliasBody.withDeclarationId (some (.module 0)))] [.num 1])
#guard match KatLang.runEvalM (KatLang.validateExplicitParamOutputInvariant
    (alg [] [] [helperAlias, privateProp "M" aliasBody] [.num 1])) with
  | .error err => innermostIsIllegalInEval KatLang.aliasCycleMessage err
  | _ => false

/-! ## A module whose root forwards to a runtime target (FWD-04, 2026-12-18)

The loader supplies one `.module` identity per canonical URL. As in `fiveModule`, repeated
holders also have the same member declarations. Acquisition itself is covered in C# by
`ModuleIdentityTests`. The output rows below match `InlineCarrierCellLifetimeTests`. -/

namespace RuntimeRoot
open KatLang (Expr PropDef algWithParameters runResultM)

def tick : Expr := .call (.resolve "tick") []
def positive (e : Expr) : Expr := .comparison e [{ op := .gt, operand := .num 0 }]
def capture : Algorithm := algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]
def onlyTarget : Algorithm := algWithParameters [{ name := "xs", kind := .collecting }] [] []
  [.binary .mul tick (.num 100)]
def make (name : String) (test : Expr) : Algorithm := alg [name] [] []
  [.call (.resolve "if") [positive test, .call (.resolve "Capture") [.call (.resolve "Only") [.param name]], .num 0]]
def both : Algorithm := alg ["f"] [] [] [.call (.param "f") [], .param "f"]
def rev : Algorithm := alg ["f"] [] [] [.param "f", .call (.param "f") []]

def carrier (id : Nat) (extra : Bool := false) : Algorithm :=
  let member := fun (i : Nat) (name : String) (body : Algorithm) =>
    let mark := some (PropertyIdentity.shared (4 * id + i))
    { (privateProp name (body.withDeclarationId mark)) with identity := mark }
  let props := [member 0 "Capture" capture, member 1 "Only" onlyTarget, member 2 "Mk" (make "n" tick)]
    ++ (if extra then [member 3 "Both" both] else [])
  .alias none [] props (.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none) (some (.module id)) false

def readers := [privateProp "Both" both, privateProp "Rev" rev]
def caller := privateProp "M" (carrier 0) :: readers
def mixed : List PropDef :=
  [privateProp "Capture" capture, privateProp "Only" onlyTarget, privateProp "Mk" (make "n" tick),
   privateProp "Mk3" (make "v" (.param "v"))]

/-- Every Mk execution supplies one tick comparison to if. Exactly one final tick follows
    the rows, so every other tick counts one evaluation of Only. -/
def check (props : List PropDef) (rows : List Expr) (expected : List Result)
    (receivers targets cells : Nat) : Bool :=
  let e := Expr.algorithmExpr (alg [] [] props (rows ++ [tick]))
  let (outcome, state) := (runResultM e).runState {}
  match outcome with
  | .ok value =>
    let tests := state.needs.toList.filter fun cell =>
      match cell.suspension with
      | .expression (.comparison (.call (.resolve "tick") []) _) _ _ => true
      | _ => false
    value == .sequenceValue expected && state.aliasCells.length == cells &&
      tests.length == receivers && state.tickCounter == receivers + targets + 1
  | _ => false

def readM : Expr := .resolve "M"
def callM : Expr := .call readM []
def bothM : Expr := .call (.resolve "Both") [readM]
def firstPair : Result := .sequenceValue [.atom 200, .atom 200]

#guard check caller [readM, readM] [.atom 200, .atom 200, .atom 3] 1 1 1
#guard check caller [bothM] [firstPair, .atom 3] 1 1 1
#guard check caller [.call (.resolve "Rev") [readM], readM]
  [.sequenceValue [.atom 200, .atom 300], .atom 200, .atom 4] 1 2 1
#guard check caller [callM, callM, readM, callM, readM]
  [.atom 200, .atom 300, .atom 200, .atom 400, .atom 200, .atom 5] 1 3 1
#guard check (privateProp "Ignore" (alg ["f"] [] [] [.num 7]) :: caller)
  [.call (.resolve "Ignore") [readM]] [.atom 7, .atom 1] 0 0 0

-- Call first, with just Both and with unused declarations in both source units.
#guard check [privateProp "M" (carrier 0), privateProp "Both" both] [bothM] [firstPair, .atom 3] 1 1 1
#guard check (privateProp "M" (carrier 0 true) :: readers ++ mixed) [bothM] [firstPair, .atom 3] 1 1 1

def holders (other : Nat) := [privateProp "A" (carrier 0), privateProp "B" (carrier other)]
#guard check (holders 0) [.resolve "A", .resolve "B"] [.atom 200, .atom 200, .atom 3] 1 1 1
#guard check (holders 1) [.resolve "A", .resolve "B"] [.atom 200, .atom 400, .atom 5] 2 2 2
-- Cross holders and reader activations. B.Only observes the publication before any bare
-- read through the carrier, and again after the second invocation.
def targetB : Expr := .dotCall (.resolve "B") "Only" none
#guard check (holders 0 ++ [privateProp "Call" (alg ["f"] [] [] [.call (.param "f") []]),
    privateProp "Read" (alg ["g"] [] [] [.param "g"])])
  [.call (.resolve "Call") [.resolve "A"], targetB, .call (.resolve "Read") [.resolve "B"],
   .call (.resolve "Call") [.resolve "B"], targetB]
  [.atom 200, .atom 200, .atom 200, .atom 300, .atom 200, .atom 4] 1 2 1

-- The inline carrier has its own cell. Both M() calls use one module receiver.
#guard check (caller ++ mixed) [callM, .algorithmExpr (.alias none [] []
  (.dotCall (.call (.resolve "Mk3") [callM]) "Algorithm" none) none false)]
  [.atom 200, .atom 400, .atom 5] 1 3 2

end RuntimeRoot
end KatLangTests.ModuleUnits
