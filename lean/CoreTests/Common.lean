import KatLang

--------------------------------------------------------------------------------
-- CoreTests.Common: matcher, constructor, and run helpers shared by the CoreTests domain modules
--------------------------------------------------------------------------------

namespace KatLangTests
open KatLang (alg algWithParameters algWithParameterPatterns algPrivate privateProp publicProp privateLocalProp publicLocalProp runFlat runResult Algorithm Error Result PropExposure)

def sequenceConstruct (left right : KatLang.Expr) : KatLang.Expr :=
  .sequenceConstruct left right

def sequenceItems : List KatLang.Expr -> KatLang.Expr
  | [] => KatLang.emptyResultExpr
  | first :: rest => rest.foldl (fun acc item => .sequenceConstruct acc item) first

def hasContext (target : String) : Error -> Bool
  | .withContext msg inner => msg = target || hasContext target inner
  | _ => false

def innermostIsBadArity : Error -> Bool
  | .withContext _ inner => innermostIsBadArity inner
  | .badArity => true
  | _ => false

def innermostIsBadIndex : Error -> Bool
  | .withContext _ inner => innermostIsBadIndex inner
  | .badIndex => true
  | _ => false

def innermostIsArityMismatch (expected actual : Nat) : Error -> Bool
  | .withContext _ inner => innermostIsArityMismatch expected actual inner
  | .arityMismatch e a => e = expected && a = actual
  | _ => false

def innermostIsTypeMismatch (expected : String) : Error -> Bool
  | .withContext _ inner => innermostIsTypeMismatch expected inner
  | .typeMismatch actual => actual = expected
  | _ => false

def innermostIsMissingOutput : Error -> Bool
  | .withContext _ inner => innermostIsMissingOutput inner
  | .missingOutput _ => true
  | _ => false

def innermostIsDivByZero : Error -> Bool
  | .withContext _ inner => innermostIsDivByZero inner
  | .divByZero => true
  | _ => false

def innermostIsSpreadMissingOutput : Error -> Bool
  | .withContext _ inner => innermostIsSpreadMissingOutput inner
  | .spreadMissingOutput => true
  | _ => false

def innermostIsExplicitParamsRequireOutput : Error -> Bool
  | .withContext _ inner => innermostIsExplicitParamsRequireOutput inner
  | .explicitParamsRequireOutput => true
  | _ => false

def innermostIsIllegalInEval (target : String) : Error -> Bool
  | .withContext _ inner => innermostIsIllegalInEval target inner
  | .illegalInEval actual => actual = target
  | _ => false

def innermostIsUnknownName (target : String) : Error -> Bool
  | .withContext _ inner => innermostIsUnknownName target inner
  | .unknownName name => name = target
  | _ => false

def innermostIsNoMatchingBranch (target : String) : Error -> Bool
  | .withContext _ inner => innermostIsNoMatchingBranch target inner
  | .noMatchingBranch name => name = target
  | _ => false

def innermostIsNotAnAlgorithm (desc : String) : Error -> Bool
  | .withContext _ inner => innermostIsNotAnAlgorithm desc inner
  | .notAnAlgorithm actual => actual = desc
  | _ => false

def innermostIsAnyTypeMismatch : Error -> Bool
  | .withContext _ inner => innermostIsAnyTypeMismatch inner
  | .typeMismatch _ => true
  | _ => false

def innermostIsAnyArityMismatch : Error -> Bool
  | .withContext _ inner => innermostIsAnyArityMismatch inner
  | .arityMismatch _ _ => true
  | _ => false

def innermostIsBranchArityMismatch (target : String) (expected actual : Nat) : Error -> Bool
  | .withContext _ inner => innermostIsBranchArityMismatch target expected actual inner
  | .branchArityMismatch name e a => name = target && e = expected && a = actual
  | _ => false

def innermostIsBranchOutputArityMismatch (target : String) (expected actual : Nat) : Error -> Bool
  | .withContext _ inner => innermostIsBranchOutputArityMismatch target expected actual inner
  | .branchOutputArityMismatch name e a => name = target && e = expected && a = actual
  | _ => false

def innermostIsNotPublicProperty (owner : String) (name : String) : Error -> Bool
  | .withContext _ inner => innermostIsNotPublicProperty owner name inner
  | .notPublicProperty actualOwner actualName => actualOwner = owner && actualName = name
  | _ => false

/-- A refusal with these fields whose exposure states the reason (`LocalOnlyReason.exposure`). -/
def innermostIsLocalOnlyProperty (owner : String) (name : String) (exposure : PropExposure) : Error -> Bool
  | .withContext _ inner => innermostIsLocalOnlyProperty owner name exposure inner
  | .localOnlyProperty actualOwner actualName actualExposure reason =>
      actualOwner = owner && actualName = name && actualExposure = exposure && reason = .exposure
  | _ => false

def innermostIsIllegalInOpen (msg : String) : Error -> Bool
  | .withContext _ inner => innermostIsIllegalInOpen msg inner
  | .illegalInOpen actual => actual = msg
  | _ => false

def innermostIsBadOpenForm (msg : String) : Error -> Bool
  | .withContext _ inner => innermostIsBadOpenForm msg inner
  | .badOpenForm actual => actual = msg
  | _ => false

-- Shared fixtures and helpers used by more than one domain module (moved here from their original sections).

def incAlg : Algorithm :=
  alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]

-- Spread. Surface spreading is the named `spread` intrinsic (`expr*`
-- and `expr*` are equivalent spellings); both lower to the unary node
-- `sequenceSpread expr`, which never takes a right operand. This helper
-- builds that node. The C# surface parser parses source `A* B` as the
-- expression-list slots `A*`, `B`. The `sequenceConstruct` form here is
-- only an internal/test semantic value and is NOT produced from any surface
-- spread spelling.
def sequenceSpread (expr : KatLang.Expr) : KatLang.Expr :=
  .sequenceSpread expr

def sequenceSpreadReceiver (expr : KatLang.Expr) : KatLang.Expr :=
  .capture [sequenceSpread expr]

def evenPredicateAlg19d : Algorithm :=
  alg ["n"] [] [] [
    .compare .eq
      (.binary .mod (.index (.param "n") [.num 1]) (.num 2))
      (.num 0)
  ]

def expectFlat (result : Except Error (List Int)) (expected : List Int) : Bool :=
  match result with
  | Except.ok values => values == expected
  | _ => false

def expectInnermostArityMismatch (expected actual : Nat) (result : Except Error (List Int)) : Bool :=
  match result with
  | Except.error err => innermostIsArityMismatch expected actual err
  | _ => false

/-- `runResult e` produced exactly the Boolean value `expected`. Booleans are
    not numeric atoms, so `runFlat` (a host numeric projection) never shows
    them — comparison, logical, and `contains` results are pinned through the
    structured result instead. -/
def evaluatesToBool (e : KatLang.Expr) (expected : Bool) : Bool :=
  match runResult e with
  | Except.ok (.bool value) => value == expected
  | _ => false

/-- `runResult e` produced exactly the Boolean values `expected`: a lone
    Boolean for one value, otherwise the sequence value of the output rows. -/
def evaluatesToBools (e : KatLang.Expr) (expected : List Bool) : Bool :=
  match runResult e with
  | Except.ok (.bool value) => expected == [value]
  | Except.ok (.sequenceValue items) => items == expected.map Result.bool
  | _ => false

/-- The innermost error is the ONE Boolean-requirement rejection
    (`booleanRequiredMessage`) for `role`, whose supplied value the message
    describes as `description`. -/
def innermostIsBooleanRequired (role description : String) : Error -> Bool :=
  innermostIsTypeMismatch
    s!"{role} must be a Boolean value (true or false), but was {description}"

/-- Evaluate a whole program counted, mirroring `runResultM` but preserving the
    root emitted count, so a boundary returning one value shows count 1 while the
    root output list still shows its slot count. Like `runResultM`, the value is
    materialized before it is returned (lazy collections, issue #204), and a root
    that still requires a supplied argument fails through the ONE definition
    `runResultM` uses (`missingRootInputs`, Q-42) over the root-row input facts
    `rootRows` (none for a hand-built tree). -/
def runCountedProgram (e : KatLang.Expr) (rootRows : KatLang.RootRowInputs := []) :
    Except KatLang.Error KatLang.CountedResult :=
  let ctx : KatLang.EvalCtx := { callStack := [KatLang.preludeAlg] }
  KatLang.runEvalM (do
    let counted <-
      (match e with
       | .algorithmExpr a =>
           let wired := KatLang.wireToCaller ctx a
           if KatLang.Algorithm.acceptsZeroSuppliedArguments wired then
             KatLang.evalZeroArgumentDemandOutputCounted wired ctx []
           else
             KatLang.missingRootInputs wired rootRows ctx
       | _ => KatLang.evalCounted e ctx [])
    pure (<- KatLang.materializeVia KatLang.demandNeedRecursive counted.fst, counted.snd))

end KatLangTests
