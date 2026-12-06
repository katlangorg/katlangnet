import KatLangArityLaws.HeapInsertionPrefixReplay
import KatLangArityLaws.HeapInsertionPublicCount
import KatLangArityLaws.HeapInsertionProbeBoundary
import KatLangArityLaws.HeapInsertionProbeSettlesGuards

open KatLang KatLang.HeapInsertion

/-!
# Guards: born cells at reached requests (ledger E-18.11, E-5, E-37)

`HeapInsertionCellsBorn.lean` proves that a builtin call over written arguments reaches its binder in a state
whose cells are all born (`builtin_call_binder_born`), from a reached entry state whose caller and arguments name
only recorded activations. These guards run the compiled evaluator over whole public programs, from the empty
state, through the E-26 replay:

* **The enclosing call is reached with the theorem's premises.** A breakpoint at `evalResolvedCallCounted` with a
  collection builtin callee and no spread argument checks, at its entry state: the birth bound of each suspension
  (`birthBoundsB`), the DEEP activation bound of every argument and of the caller (`belowExpr`, `belowCtx`: every scope
  level at every depth names an activation below the count recorded so far), and that forming the supply there
  leaves a state whose cells are born, with one more cell for a fresh suspended expression and none for a
  forwarded parameter.
* **The binder is then entered in a born state.** A breakpoint at `bindSequenceBuiltinArguments` checks `reachedB` and
  that the collection argument is a cell of the heap.
* **Every entry of these runs** satisfies the decidable shadows of the reached-state invariant: born cells and
  stored suspensions, published identities and prepared supplies bounded by the recorded activations. This is
  evidence for the per-body obligation `bornContract.Body` on the calls whose bodies are not yet proved, not a
  proof of it.
* **The certified prefix reaches the first collection call.** Changing the tag in the target's incomplete
  reply changes the public answer only if that target occurs in the prefix (`public_prefix_target`).
  The guards check the first collection binder and call at the chosen fuel.
* **The certified prefix continues through a binder.** Every collection binder's body and the recursive VALUE
  demand are covered (`bindSequenceBuiltinArguments_keeps`, `demandNeedRecursive_keeps`), so the second of two
  consecutive count binders lies in the prefix. Removing either body from the domain stops the prefix before it.
-/

namespace KatLang.HeapInsertionCellsBornGuards

open KatLang.CallReferenceGuards (valueIs)
open KatLang.HeapInsertionProbeSettlesGuards
open KatLang.HeapInsertionCellsBorn

/-! ## A decidable activation bound at every depth -/

mutual
  /-- Decidable `boundLevel n` on every scope level at every depth of the expression. -/
  def belowExpr (n : Nat) : Expr → Bool
    | .param _ => true
    | .num _ => true
    | .stringLiteral _ => true
    | .boolLiteral _ => true
    | .unary _ a => belowExpr n a
    | .binary _ a b => belowExpr n a && belowExpr n b
    | .comparison f links => belowExpr n f && belowLinks n links
    | .index a bs => belowExpr n a && belowExprs n bs
    | .sequenceConstruct a b => belowExpr n a && belowExpr n b
    | .emptySequence _ => true
    | .sequenceSpread a => belowExpr n a
    | .listLiteral xs => belowExprs n xs
    | .resolve _ => true
    | .algorithmExpr a => belowAlg n a
    | .capture xs => belowExprs n xs
    | .call f xs => belowExpr n f && belowExprs n xs
    | .dotMember o _ fb args => belowExpr n o && belowExpr n fb && belowOptExprs n args
  def belowExprs (n : Nat) : List Expr → Bool
    | [] => true
    | x :: xs => belowExpr n x && belowExprs n xs
  def belowOptExprs (n : Nat) : Option (List Expr) → Bool
    | none => true
    | some xs => belowExprs n xs
  def belowLinks (n : Nat) : List ComparisonLink → Bool
    | [] => true
    | ⟨_, e⟩ :: ls => belowExpr n e && belowLinks n ls
  def belowProp (n : Nat) : PropDef → Bool
    | ⟨_, a, _, _, _, _⟩ => belowAlg n a
  def belowProps (n : Nat) : List PropDef → Bool
    | [] => true
    | p :: ps => belowProp n p && belowProps n ps
  def belowBranch (n : Nat) : CondBranch → Bool
    | ⟨_, b⟩ => belowAlg n b
  def belowBranches (n : Nat) : List CondBranch → Bool
    | [] => true
    | b :: bs => belowBranch n b && belowBranches n bs
  /-- Decidable `boundLevel n` on every scope level at every depth of the algorithm: its parent
      chain and every expression, property and branch it holds. -/
  def belowAlg (n : Nat) : Algorithm → Bool
    | .mk parent _ opens props output _ => belowOptScope n parent && belowExprs n opens && belowProps n props && belowExprs n output
    | .builtin _ => true
    | .conditional parent opens branches _ => belowOptScope n parent && belowExprs n opens && belowBranches n branches
    | .alias parent opens props target _ _ => belowOptScope n parent && belowExprs n opens && belowProps n props && belowExpr n target
  /-- Decidable `boundLevel n` on the level itself, of every level above it, and of every level
      inside the expressions, properties and branches each of them retains. -/
  def belowScope (n : Nat) : ScopeCtx → Bool
    | .mk parent _ opens props output branches activation _ =>
        belowOptScope n parent && belowExprs n opens && belowProps n props && belowExprs n output &&
          belowBranches n branches && activation.all (fun k => decide (k < n))
  def belowOptScope (n : Nat) : Option ScopeCtx → Bool
    | none => true
    | some s => belowScope n s
end


/-- Decidable `BCtx n`. -/
def belowCtx (n : Nat) (ctx : EvalCtx) : Bool :=
  ctx.callStack.all (belowAlg n) && belowOptScope n ctx.headScope

/-- Decidable `bnd` of a stored cell: its suspension, its published CALLABLE identity and its prepared supply. -/
def belowCell (n : Nat) (c : NeedCell) : Bool :=
  (match c.suspension with
    | .expression source caller _ => belowExpr n source && belowCtx n caller
    | .applied callee cells caller _ _ =>
        belowAlg n callee && cells.all (fun p => p.2.all (belowExpr n)) && belowCtx n caller
    | _ => true) &&
  (match c.callable with
    | .projected (.ok (some a)) => belowAlg n a
    | _ => true) &&
  (match c.plan with
    | .prepared (.ok cells) => cells.all (fun p => p.2.all (belowExpr n))
    | _ => true)

/-- Search the recorded activation prefixes for the witness in `BornSusp`. Earlier activations
    in that prefix matter even when the caller's own scope chain skips them. -/
def birthBoundsB (s : EvalState) : Bool :=
  (List.range s.needs.size).all fun a =>
    match s.needs[a]? with
    | some { suspension := .expression source caller _, .. } =>
        caller.needEnv.all (fun p => decide (p.2 < a)) &&
          (List.range (s.lexicalActivations.size + 1)).any fun top =>
            belowExpr top source && belowCtx top caller &&
              (s.lexicalActivations.toList.take top).all fun act => act.needs.all (fun p => decide (p.2 < a))
    | _ => true

/-- The birth and stored-data clauses of `Reached`. The address invariant is supplied by `public_entries_inv`. -/
def reachedB (s : EvalState) : Bool :=
  birthBoundsB s && s.needs.all (belowCell s.lexicalActivations.size)

def spreadFree (args : List Expr) : Bool :=
  args.all fun
    | .sequenceSpread _ => false
    | _ => true

/-- At a collection builtin's call over written arguments: the shadows of `builtin_call_binder_born`'s premises at
    the entry state, and of its conclusion in the state the supply formation leaves, which holds `fresh` more
    cells. -/
def atBuiltinCall (fresh : Nat) : EvaluatorDialogue.Stop
  | .evalResolvedCallCounted (.builtin b) args ctx env _ _, s =>
      (sequenceBuiltinMetadata? b).isSome && spreadFree args && reachedB s &&
        args.all (belowExpr s.lexicalActivations.size) && belowCtx s.lexicalActivations.size ctx &&
        (match (NeedSupply.form (fun _ _ _ => EvalM.error .badArity) ctx env args).runState s with
          | (.ok cells, t) => reachedB t && cells.length == args.length && t.needs.size == s.needs.size + fresh
          | _ => false)
  | _, _ => false

/-- At a probing binder: a born state, and the collection argument is a cell of the heap. -/
def atBornBinder : EvaluatorDialogue.Stop
  | .bindSequenceBuiltinArguments b metadata args _ _, s =>
      match collectSequenceCallableCallItems args with
      | ci :: rest => rest.length == metadata.suffixArgs.length && b.readsRetainedCollector && reachedB s &&
          ci.need?.any (fun a => decide (a < s.needs.size))
      | [] => false
  | _, _ => false

def finishesAvoiding (e : Expr) (stop : EvaluatorDialogue.Stop) (rows : RootRowInputs := []) : Bool :=
  !((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt stop initialFuel) e rows).runState
    EvalState.empty).1.isIncomplete

def stops (e : Expr) (stop : EvaluatorDialogue.Stop) (rows : RootRowInputs := []) : Bool :=
  finishesAvoiding e (fun _ _ => false) rows && !finishesAvoiding e stop rows

/-- `G(*xs) = { count(xs) }` on `G(1, 2, 3)`: the builtin's argument is the parameter itself, forwarded. -/
def forwarded (b : Ident) : Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("G", algWithParameters (collecting "xs") [] [] [callF b [.param "xs"]])]
    [callF "G" [.num 1, .num 2, .num 3]])

#guard valueIs (runResult (forwarded "count")) (.atom 3)

-- The enclosing call is reached with the theorem's premises. A written reference or a literal is one FRESH
-- suspended expression: the supply formation allocates one cell.
#guard stops (oneHop "count") (atBuiltinCall 1)
#guard stops (twoHop "count") (atBuiltinCall 1)
#guard stops threeHop (atBuiltinCall 1)
#guard stops memberPath (atBuiltinCall 1)
#guard stops (twoHop "first") (atBuiltinCall 1)
#guard stops (twoHop "last") (atBuiltinCall 1)
#guard stops literalCount (atBuiltinCall 1)
-- `take` has a second written argument: two fresh cells.
#guard stops (twoHop "take" [.num 2]) (atBuiltinCall 2)
#guard !stops (twoHop "take" [.num 2]) (atBuiltinCall 1)
-- A parameter is FORWARDED: its existing cell, nothing allocated.
#guard stops (forwarded "count") (atBuiltinCall 0)
#guard !stops (forwarded "count") (atBuiltinCall 1)
#guard !stops (oneHop "count") (atBuiltinCall 0)

-- The binder is then entered in a born state, over a cell of the heap.
#guard stops (oneHop "count") atBornBinder
#guard stops (twoHop "count") atBornBinder
#guard stops threeHop atBornBinder
#guard stops memberPath atBornBinder
#guard stops (twoHop "first") atBornBinder
#guard stops (twoHop "last") atBornBinder
#guard stops (twoHop "take" [.num 2]) atBornBinder
#guard stops literalCount atBornBinder
#guard stops (forwarded "count") atBornBinder
#guard stops gatedCount atBornBinder [[], ["x"]]

/-- An entry whose state fails the shadow of the reached-state invariant. -/
def unreached : EvaluatorDialogue.Stop := fun _ s => !reachedB s

-- Every entry of these public runs is in a state with born cells and bounded stored data.
#guard finishesAvoiding (oneHop "count") unreached
#guard finishesAvoiding (twoHop "count") unreached
#guard finishesAvoiding threeHop unreached
#guard finishesAvoiding memberPath unreached
#guard finishesAvoiding (twoHop "first") unreached
#guard finishesAvoiding (twoHop "last") unreached
#guard finishesAvoiding (twoHop "take" [.num 2]) unreached
#guard finishesAvoiding literalCount unreached
#guard finishesAvoiding (forwarded "count") unreached
#guard finishesAvoiding gatedCount unreached [[], ["x"]]

-- The shadow has teeth: the hand-built states the born premise excludes fail it.
#guard !reachedB climb
#guard !reachedB selfLoop
-- A stored caller naming an activation that is not recorded fails the bound alone.
#guard !belowCtx 0 caller0
#guard belowCtx 1 caller0

-- Only the source uses level zero. Its recorded needs are too young for cell zero at every
-- admissible birth bound. Looking solely at the caller's chains misses this case.
private def lateSource : EvalState :=
  { needs := #[{ suspension := .expression (.algorithmExpr (.mk (some level0) [] [] [] [])) EvalCtx.empty [] }],
    lexicalActivations := #[{ values := [], needs := [("x", 0)] }] }
#guard bornB lateSource
#guard !birthBoundsB lateSource

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionCellsBorn.Contract.history_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.Contract.history_entries

/-- info: 'KatLang.HeapInsertionCellsBorn.public_entries_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.public_entries_inv

/-- info: 'KatLang.HeapInsertionCellsBorn.supply_bsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.supply_bsound

/-- info: 'KatLang.HeapInsertionCellsBorn.form_bsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.form_bsound

/-- info: 'KatLang.HeapInsertionCellsBorn.builtin_call_binder_born' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.builtin_call_binder_born

/-- info: 'KatLang.HeapInsertionCellsBorn.receiverCell_bsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.receiverCell_bsound

/-- info: 'KatLang.HeapInsertionCellsBorn.calleeCell_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.calleeCell_rec

/-- info: 'KatLang.HeapInsertionCellsBorn.stageCallback_bsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.stageCallback_bsound

/-- info: 'KatLang.HeapInsertionCellsBorn.proven_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.proven_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.public_binders_probeFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.public_binders_probeFuel

/-- info: 'KatLang.HeapInsertionCellsBorn.public_binders_probeFuel_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.public_binders_probeFuel_of_rest

/-- info: 'KatLang.HeapInsertionCellsBorn.aliasBindingCell_bsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.aliasBindingCell_bsound

/-- info: 'KatLang.HeapInsertionCellsBorn.evalListLiteralCounted_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.evalListLiteralCounted_keeps

/-! ## The inclusive public prefix and an exhausted synthetic walk -/

open EvaluatorCore EvaluatorDialogue HeapInsertionProbeBoundary

-- The count consumer continues into its binder. Index dispatch is an uncovered entry.
example (md : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    firstUncovered (.applyBuiltinCountedSequence .countBuiltin md args ctx env) s = false := by
  simp [firstUncovered, Covered]

example (e : Expr) (selectors : List Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    firstUncovered (.evalCounted (.index e selectors) ctx env) s = true := by
  simp [firstUncovered, Covered, CountedHere, Proven]

-- A lexical lookup is covered on every route. A plain user head proceeds to its invocation.
example (a : Algorithm) (name : Ident) (ctx : EvalCtx) (s : EvalState) :
    firstUncovered (.lookupLexicalProperty a name ctx) s = false := by
  simp [firstUncovered, Covered]

example (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    firstUncovered (.evalNeedUserSupply callee cells ctx env) s = false ↔ PlainUserHead callee := by
  rw [firstUncovered_eq_false]
  simp [Covered, Proven]

example (previous : Expr) (value : Result) (holds : Bool) (links : List ComparisonLink) (ctx : EvalCtx)
    (env : ValEnv) (s : EvalState) :
    firstUncovered (.evalComparisonLinksCounted previous value holds links ctx env) s = true := by
  simp [firstUncovered, Covered, Proven]

-- Every collection binder and every recursive VALUE demand is covered, whatever the builtin, the supply, the
-- address and the entry state.
example (b : Builtin) (md : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (s : EvalState) : firstUncovered (.bindSequenceBuiltinArguments b md args ctx env) s = false := by
  simp [firstUncovered, Covered]

example (a : Nat) (s : EvalState) : firstUncovered (.demandNeedRecursive a) s = false := by
  simp [firstUncovered, Covered]

-- The CALLABLE projection that names a failed argument is the next uncovered request on that path.
example (a : Nat) (s : EvalState) : firstUncovered (.projectNeedCallable a) s = true := by
  simp [firstUncovered, Covered, Proven]

-- The constructor-level test accepts both bodies and refuses what `Covered` refuses.
example (b : Builtin) (md : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) : coveredB (.bindSequenceBuiltinArguments b md args ctx env) = true := rfl
example (a : Nat) : coveredB (.demandNeedRecursive a) = true := rfl
example (a : Nat) : coveredB (.projectNeedCallable a) = false := rfl

/-! ## The certified prefix reaches the first collection call and the first count binder -/

private def taggedHit (uncovered target : EvaluatorDialogue.Stop) (e : Expr) (rows : RootRowInputs)
    (fuel : Nat) : Bool :=
  let observed := fun tag =>
    ((PublicRunBridge.runResultWith (prefixRunWith uncovered target tag fuel) e rows).runState EvalState.empty).2.tickCounter
  observed 0 != observed 1

/-- The two tags distinguish a target hit from ordinary fuel exhaustion, under the given breakpoint. -/
def certifiedWith (uncovered : EvaluatorDialogue.Stop) (target : EvalCall → Bool) (e : Expr)
    (rows : RootRowInputs := []) (fuel := initialFuel) : Bool :=
  taggedHit uncovered (fun c _ => target c) e rows fuel

/-- The target occurs in the prefix ending at the first uncovered request. -/
def certifiedUpTo (target : EvalCall → Bool) (e : Expr) (rows : RootRowInputs := [])
    (fuel := initialFuel) : Bool :=
  certifiedWith firstUncovered target e rows fuel

/-- The tagged entry must itself be uncovered. An earlier covered occurrence cannot satisfy this guard. -/
private def firstUncoveredIs (target : EvalCall → Bool) (e : Expr) : Bool :=
  taggedHit firstUncovered (fun c s => target c && firstUncovered c s) e [] initialFuel

def isBinder : EvalCall → Bool
  | .bindSequenceBuiltinArguments .. => true
  | _ => false

/-- A collection builtin's call over arguments with no spread: `public_prefix_builtin_calls`'s premises. -/
def isCollectionCall : EvalCall → Bool
  | .evalResolvedCallCounted (.builtin b) args .. => (sequenceBuiltinMetadata? b).isSome && spreadFree args
  | _ => false

/-- `{ count(1) }`: the block does not declare `count`, so the callee is found at an enclosing level. -/
def blockCount : Expr := .algorithmExpr (alg [] [] [] [literalCount])
/-- `{ 1 + 2, count(1) }`: an operator row precedes the call. -/
def blockArithmetic : Expr := .algorithmExpr (alg [] [] [] [.binary .add (.num 1) (.num 2), literalCount])
/-- `{ X = { 5 }; count(X) }`: the argument is suspended, so the property is not read before the binder. -/
def blockProperty : Expr :=
  .algorithmExpr (algPrivate [] [] [("X", alg [] [] [] [.num 5])] [callF "count" [.resolve "X"]])
/-- `{ 1 < 2, count(1) }`: the comparison's link loop precedes the call. -/
def blockComparison : Expr :=
  .algorithmExpr (alg [] [] [] [.comparison (.num 1) [⟨.lt, .num 2⟩], literalCount])
/-- `{ take([1, 2, 3], 2) }`: a collection builtin other than `count`. -/
def blockTake : Expr :=
  .algorithmExpr (alg [] [] [] [callF "take" [.listLiteral [.num 1, .num 2, .num 3], .num 2]])

/-- Two sequential binders with distinct written slots. -/
private def twoCounts : Expr := .algorithmExpr (alg [] [] [] [literalCount, callF "count" [.num 2]])

private def countSlot (value : Int) : EvalCall → Bool
  | .bindSequenceBuiltinArguments .countBuiltin md args _ _ =>
    md.suffixArgs.isEmpty && match collectSequenceCallableCallItems args with
      | [ci] => ci.need?.isSome && match ci.source? with
        | some (.num v) => v == value
        | _ => false
      | _ => false
  | _ => false

private def isValueDemand : EvalCall → Bool
  | .demandNeedRecursive .. => true
  | _ => false

/-- `{ count(1), count(1 / 0) }`: the second slot's demand raises an ordinary error. -/
private def failingSecond : Expr :=
  .algorithmExpr (alg [] [] [] [literalCount, callF "count" [.binary .div (.num 1) (.num 0)]])

private def failingSlot : EvalCall → Bool
  | .bindSequenceBuiltinArguments .countBuiltin md args _ _ =>
    md.suffixArgs.isEmpty && match collectSequenceCallableCallItems args with
      | [ci] => ci.need?.isSome && match ci.source? with
        | some (.binary ..) => true
        | _ => false
      | _ => false
  | _ => false

-- Both binders lie in the certified prefix: the first binder's probe, its miss and the item demand are
-- covered. Ordinary evaluation enters the second binder.
#guard certifiedUpTo (countSlot 1) twoCounts
#guard certifiedUpTo (countSlot 2) twoCounts
#guard stops twoCounts (fun c _ => countSlot 2 c)
-- The same under the constructor-level test, and with a second slot whose demand fails.
#guard certifiedWith firstUnchecked (countSlot 2) twoCounts
#guard certifiedUpTo failingSlot failingSecond
#guard certifiedWith firstUnchecked failingSlot failingSecond
-- Teeth: without the binder's body, or without the recursive VALUE demand, the prefix ends at the first
-- binder's execution and the second binder is not certified.
#guard !certifiedWith (fun c s => firstUncovered c s || isBinder c) (countSlot 2) twoCounts
#guard !certifiedWith (fun c s => firstUncovered c s || isValueDemand c) (countSlot 2) twoCounts
#guard certifiedWith (fun c s => firstUncovered c s || isBinder c) (countSlot 1) twoCounts
#guard certifiedWith (fun c s => firstUncovered c s || isValueDemand c) (countSlot 1) twoCounts
-- With two integer slots all requests are covered. In the failing fixture, the second binder's item demand
-- reaches the CALLABLE projection after the cell's VALUE demand returns an error.
#guard finishesAvoiding twoCounts firstUncovered
#guard finishesAvoiding twoCounts firstUnchecked
#guard !finishesAvoiding failingSecond firstUncovered
#guard firstUncoveredIs (fun | .projectNeedCallable .. => true | _ => false) failingSecond
-- Both binders are covered. Neither can be the first uncovered request.
#guard !firstUncoveredIs isBinder failingSecond

/-- `{ count(count(1)) }`: the outer argument is a written call, so its cell is an invocation plan. -/
private def nestedCount : Expr := .algorithmExpr (alg [] [] [] [callF "count" [literalCount]])
/-- `{ count([1, 2]) }`: the argument is a list literal with deferred elements. -/
private def listCount : Expr := .algorithmExpr (alg [] [] [] [callF "count" [.listLiteral [.num 1, .num 2]]])

-- Runs with no request outside the domain: a plan's execution, a forwarded collector, the row gate.
#guard finishesAvoiding literalCount firstUncovered
#guard finishesAvoiding blockCount firstUncovered
#guard finishesAvoiding nestedCount firstUncovered
#guard finishesAvoiding (forwarded "count") firstUncovered
#guard finishesAvoiding gatedCount firstUncovered [[], ["x"]]
-- These count fixtures enter the binder before its probe or item demand reaches an uncovered request.
private def chasesAlias : EvalCall → Bool
  | .resolveAliasChase _ _ (.alias ..) .. => true
  | _ => false

#guard firstUncoveredIs chasesAlias (oneHop "count")
#guard firstUncoveredIs chasesAlias (twoHop "count")
#guard firstUncoveredIs chasesAlias threeHop
#guard firstUncoveredIs chasesAlias memberPath
#guard firstUncoveredIs (fun | .evalZeroArgPropertyAccessCounted .. => true | _ => false) blockProperty
#guard firstUncoveredIs (fun | .evalExplicitSequenceValueExprSlots .. => true | _ => false) listCount
#guard !finishesAvoiding (oneHop "count") firstUncovered
#guard !finishesAvoiding blockProperty firstUncovered
#guard !finishesAvoiding listCount firstUncovered

#guard valueIs (runResult blockCount) (.atom 1)
#guard certifiedUpTo isBinder literalCount
#guard certifiedUpTo isBinder blockCount
#guard certifiedUpTo isBinder blockArithmetic
#guard certifiedUpTo isBinder blockProperty
#guard certifiedUpTo isBinder gatedCount [[], ["x"]]
#guard certifiedUpTo isBinder (forwarded "count")
#guard certifiedUpTo isBinder (oneHop "count")
#guard certifiedUpTo isBinder (twoHop "count")
#guard certifiedUpTo isBinder threeHop
#guard !certifiedUpTo isBinder (oneHop "count") [] 0
#guard !certifiedUpTo isBinder (oneHop "count") [] 1
#guard !certifiedUpTo isBinder blockComparison
-- The comparison row reaches its link loop before evaluation calls count in the next row.
#guard firstUncoveredIs (fun | .evalComparisonLinksCounted .. => true | _ => false) blockComparison
-- A run that reaches no collection binder certifies none.
#guard !certifiedUpTo isBinder (.algorithmExpr (alg [] [] [] [.num 7]))
-- The take consumer is the last certified entry. Its binder is the immediate child in the ordinary history.
#guard certifiedUpTo isCollectionCall blockTake
#guard certifiedUpTo (fun | .applyBuiltinCountedSequence .takeBuiltin .. => true | _ => false) blockTake
#guard !certifiedUpTo isBinder blockTake
#guard firstUncoveredIs (fun | .applyBuiltinCountedSequence .takeBuiltin .. => true | _ => false) blockTake
#guard firstUncoveredIs (fun | .applyBuiltinCountedSequence .firstBuiltin .. => true | _ => false) (twoHop "first")
#guard firstUncoveredIs (fun | .applyBuiltinCountedSequence .takeBuiltin .. => true | _ => false) (twoHop "take" [.num 2])
#guard certifiedUpTo isCollectionCall blockCount
#guard certifiedUpTo isCollectionCall (twoHop "take" [.num 2])

/-- info: 'KatLang.HeapInsertionCellsBorn.evalNeedUserSupply_plain_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.evalNeedUserSupply_plain_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.public_prefix_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.public_prefix_target

/-- info: 'KatLang.HeapInsertionPublicCount.public_consumer_binder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPublicCount.public_consumer_binder

/-- info: 'KatLang.HeapInsertionCellsBorn.public_prefix_builtin_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.public_prefix_builtin_calls

/-- info: 'KatLang.HeapInsertionCellsBorn.lookupNoted_bsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.lookupNoted_bsound

/-- info: 'KatLang.HeapInsertionCellsBorn.lookupLexical_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.lookupLexical_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.resolveAliasValueTarget_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.resolveAliasValueTarget_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.evalBinaryCounted_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.evalBinaryCounted_keeps

-- The original one-cell heap supplies both endpoints of the first self hop.
example : NonDescendingHop (evalFuel 50) 0 selfLoop 0 0 := by
  exact ⟨selfLoop, _, .resolve "r", caller0, [], 0, selfLoop, rfl, rfl, rfl, by cbv, Nat.le_refl _⟩

/-- info: 'KatLang.HeapInsertionCellsBorn.AddressLayer.bodyAt_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.AddressLayer.bodyAt_of_bounds

/-- info: 'KatLang.HeapInsertionCellsBorn.covered_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.covered_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.body_of_remaining_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.body_of_remaining_bounds

/-- info: 'KatLang.HeapInsertionCellsBorn.public_prefix_probeFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.public_prefix_probeFuel

/-- info: 'KatLang.HeapInsertionCellsBorn.demandNeedRecursive_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.demandNeedRecursive_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.bindSequenceBuiltinArguments_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.bindSequenceBuiltinArguments_keeps

/-- info: 'KatLang.HeapInsertionCellsBorn.coveredB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.coveredB_sound

/-- info: 'KatLang.HeapInsertionCellsBorn.covered_run_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.covered_run_pre

/-- info: 'KatLang.HeapInsertionCellsBorn.prefix_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionCellsBorn.prefix_target

/-- info: 'KatLang.HeapInsertionPublicCount.public_count_pair_born' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPublicCount.public_count_pair_born

/-- info: 'KatLang.HeapInsertionProbeBoundary.public_probe_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeBoundary.public_probe_boundary

/-- info: 'KatLang.HeapInsertionProbeBoundary.distinguishing_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeBoundary.distinguishing_birth

end KatLang.HeapInsertionCellsBornGuards
