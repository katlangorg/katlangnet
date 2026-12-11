import KatLangArityLaws.AliasChaseKeyCorrespondence
import KatLangArityLaws.RuntimeAliasGuards

open KatLang KatLang.CallReferenceGuards KatLang.AlgorithmProjectionGuards KatLang.RuntimeAliasGuards
open KatLang.AliasChaseKeyCorrespondence

/-!
# Typed alias chase visits: executable checks (ledger E-18.13)

Concrete instances of `AliasChaseKeyCorrespondence`. Each guard EXECUTES compiled code: the printed
remainders of the keys are compared by running the printer, which no kernel proof reduces (E-18.13).

1. KEYS (§ 1): pairs of production-builder inputs (declaration-less aliases, one declaration as a
   reference and as a carrier, host and component marks, activations at the declaring level and above)
   are one step under the typed key exactly when they were one under the former text.
2. FORMER STRINGS (§ 2): the decoder on valid and malformed strings; every string round-trips; a former
   list's keys keep order and duplicates and preserve raw strings, and membership agrees.
3. WHOLE RUNS (§ 3): programs through THE FORMER EVALUATOR (`formerFuel`: every chase step by the frozen
   bodies on textual visited lists), through the current evaluator at the same fuel, and through the
   public run, agree on the outcome AND the final state: transparent and runtime aliases, a parameter
   row passed into a call, an alias of a member (a static path and a parameter-rooted one), one
   declaration wired under two holders, a self-link re-entering its own projection, and an alias cycle
   met inside a nested receiver walk (a nested STRUCTURE visit). Every route runs through the public
   admission prefix (`withAdmittedProgram`), so two malformed trees are refused before an evaluator is
   asked. A former chase over a visited list holding a malformed string and a duplicate reports the
   cycle exactly where the current chase does.
4. AXIOMS (§ 4): the main theorems of the correspondence use `propext`, `Classical.choice` and
   `Quot.sound` only; a `sorry` would change the pinned message.
-/

namespace KatLang.AliasChaseKeyCorrespondenceGuards

/-! ## 1. Keys: one step exactly when the former text was one -/

/-- The typed decision of a pair of aliases and the former decision agree. -/
def sameDecision (a b : Algorithm) : Bool :=
  (aliasChaseKey a == aliasChaseKey b) == (legacyAliasChaseKey a == legacyAliasChaseKey b)

-- Declaration-less (host-built) aliases are keyed by their printed shape: a reference to `A` and a
-- carrier of `B` are two steps, under both keys; their binding identities alone (no shape) are one.
def anonA : Algorithm := .alias none [] [] (.resolve "A") none true
def anonB : Algorithm := .alias none [] [] (.resolve "B") none false
#guard aliasChaseKey anonA != aliasChaseKey anonB
#guard legacyAliasChaseKey anonA != legacyAliasChaseKey anonB
#guard sameDecision anonA anonB
#guard aliasCellKey anonA == aliasCellKey anonB
#guard (aliasChaseFields anonA).remainder == aliasCellShapeKey anonA ++ "#" ++ reprStr (cacheAlgorithmShape anonA)

-- One declaration identity as a reference and as a carrier: one binding, one step, under both keys.
def namedRef : Algorithm := .alias none [] [] (.resolve "A") (some (.syntax 8)) true
def namedCarrier : Algorithm := .alias none [] [] (.resolve "B") (some (.syntax 8)) false
#guard aliasChaseKey namedRef == aliasChaseKey namedCarrier
#guard sameDecision namedRef namedCarrier
#guard aliasChaseKey namedRef == .key (aliasCellKey namedRef)

-- Host marks at the declaring level's parent (HOST-NESTED-1): a typed field, and the former prefix.
def hostAt (token : Nat) : ScopeCtx := .mk none [] [] [] [] [] none (some (.host token))
def blockLevel (parent : ScopeCtx) : ScopeCtx := .mk (some parent) [] [] [] [] [] none (some (.shared 951))
def aliasUnder (scope : ScopeCtx) : Algorithm :=
  .alias (some scope) [] [] (.dotCall (.resolve "R") "Algorithm" none) (some (.shared 950))
#guard (aliasChaseFields (aliasUnder (blockLevel (hostAt 1)))).hostMarks == [(1, 1)]
#guard aliasChaseKey (aliasUnder (blockLevel (hostAt 1))) != aliasChaseKey (aliasUnder (blockLevel (hostAt 2)))
#guard sameDecision (aliasUnder (blockLevel (hostAt 1))) (aliasUnder (blockLevel (hostAt 2)))
#guard sameDecision (aliasUnder (blockLevel (hostAt 1))) (aliasUnder (blockLevel (hostAt 1)))
#guard (legacyAliasChaseKey (aliasUnder (blockLevel (hostAt 1)))).startsWith "huzuz@@"

-- Owned component marks: a level whose own lists declare something (here one `open` target) is
-- marked by its declaration (`componentToken?`). Two views of one declaration, and the declaration
-- unmarked, are one step, as every view of a declaration is that declaration (THE ONE DECLARATION
-- RULE); two declarations are two steps, under both keys.
def declaringLevel (id : PropertyIdentity) : ScopeCtx :=
  ((alg [] [.algorithmExpr (alg [] [] [] [.num 9])] [] []).withDeclarationId (some id)).asScopeCtx
def ownedView (view : Nat) : ScopeCtx := declaringLevel (.sharedView 42 view)
def otherDeclaration : ScopeCtx := declaringLevel (.sharedView 43 1)
#guard (aliasChaseFields (aliasUnder (ownedView 1))).componentMarks == [(0, 85)]
#guard aliasChaseKey (aliasUnder (ownedView 1)) == aliasChaseKey (aliasUnder (ownedView 2))
#guard sameDecision (aliasUnder (ownedView 1)) (aliasUnder (ownedView 2))
#guard aliasChaseKey (aliasUnder (ownedView 1)) == aliasChaseKey (aliasUnder (declaringLevel (.shared 42)))
#guard sameDecision (aliasUnder (ownedView 1)) (aliasUnder (declaringLevel (.shared 42)))
#guard aliasChaseKey (aliasUnder (ownedView 1)) != aliasChaseKey (aliasUnder otherDeclaration)
#guard sameDecision (aliasUnder (ownedView 1)) (aliasUnder otherDeclaration)
-- A level that declares nothing contributes no component, whatever identity it carries: nothing a
-- lookup reads there could separate two such levels, so their declarations are no part of the key.
def emptyLevel (id : PropertyIdentity) : ScopeCtx :=
  ((alg [] [] [] []).withDeclarationId (some id)).asScopeCtx
#guard (aliasChaseFields (aliasUnder (emptyLevel (.sharedView 42 0)))).componentMarks == []
#guard aliasChaseKey (aliasUnder (emptyLevel (.sharedView 42 0)))
  == aliasChaseKey (aliasUnder (emptyLevel (.sharedView 43 0)))
#guard sameDecision (aliasUnder (emptyLevel (.sharedView 42 0))) (aliasUnder (emptyLevel (.sharedView 43 0)))

-- DISTINCT ACTIVATION CHAINS: activations of the declaring level (a carrier passed from one call into
-- the next) …
#guard aliasChaseKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 0))
  != aliasChaseKey (keyedAlias (.localCapturedAncestorParams ["p"]) (some 2))
#guard sameDecision (keyedAlias (.localCapturedAncestorParams ["p"]) (some 0))
  (keyedAlias (.localCapturedAncestorParams ["p"]) (some 2))
#guard sameDecision (keyedAlias .exported (some 0)) (keyedAlias .exported none)
-- … and of a level ABOVE it, with the same activation at the declaring level: the whole chain is part
-- of the remainder, under both keys.
def outerLevel (activation : Option Nat) : ScopeCtx := .mk none ["x"] [] [] [] [] activation none
def innerLevel (outer : Option Nat) : ScopeCtx := .mk (some (outerLevel outer)) ["y"] [] [] [] [] (some 1) none
def chained (outer : Option Nat) : Algorithm :=
  ((alias (.resolve "R")).withDeclarationId (some (.shared 9))).withParent (some (innerLevel outer))
#guard aliasChaseKey (chained (some 0)) != aliasChaseKey (chained (some 2))
#guard aliasChaseKey (chained none) != aliasChaseKey (chained (some 0))
#guard aliasChaseKey (chained (some 0)) == aliasChaseKey (chained (some 0))
#guard [none, some 0, some 2].all fun x => [none, some 0, some 2].all fun y => sameDecision (chained x) (chained y)

-- Every pair of the inputs above decides alike.
def keyInputs : List Algorithm :=
  [anonA, anonB, namedRef, namedCarrier, aliasUnder (blockLevel (hostAt 1)), aliasUnder (blockLevel (hostAt 2)),
   aliasUnder (ownedView 1), aliasUnder (ownedView 2), aliasUnder (declaringLevel (.shared 42)),
   aliasUnder otherDeclaration, aliasUnder (emptyLevel (.sharedView 42 0)), aliasUnder (emptyLevel (.sharedView 43 0)),
   keyedAlias .exported (some 0), keyedAlias .exported none,
   keyedAlias (.localCapturedAncestorParams ["p"]) (some 0), keyedAlias (.localCapturedAncestorParams ["p"]) (some 2),
   chained none, chained (some 0), chained (some 2)]
#guard keyInputs.all fun a => keyInputs.all fun b => sameDecision a b
-- The typed key is written as the former text for each of them.
#guard keyInputs.all fun a => keyText (aliasChaseKey a) == legacyAliasChaseKey a

/-! ## 2. Former strings -/

#guard decodeKey "garbage" == none
#guard decodeKey "" == none
#guard decodeKey "@" == none
#guard decodeKey "hzz" == none
#guard decodeKey "@huu@" == none
#guard decodeKey "@@" == some { hostMarks := [], componentMarks := [], remainder := "" }
#guard decodeKey "huzuz@@x" == some { hostMarks := [(1, 1)], componentMarks := [], remainder := "x" }
-- A remainder may hold an `@`, a `#` and code characters: the decoder stops at the second prefix.
#guard decodeKey "@hzuz@h@#u" == some { hostMarks := [], componentMarks := [(0, 1)], remainder := "h@#u" }
#guard keyInputs.all fun a => decodeKey (legacyAliasChaseKey a) == some (aliasChaseFields a)

/-- Former visited strings: valid texts, a duplicate and malformed strings. -/
def formerList : List String :=
  [legacyAliasChaseKey anonA, "garbage", legacyAliasChaseKey anonA, "@", "", legacyAliasChaseKey namedRef, "hzz"]

#guard (keysOf formerList).map keyText == formerList
#guard keysOf formerList == [aliasChaseKey anonA, fromText "garbage", aliasChaseKey anonA,
  fromText "@", fromText "", aliasChaseKey namedRef, fromText "hzz"]
#guard keyInputs.all fun a => (keysOf formerList).contains (aliasChaseKey a) == formerList.contains (legacyAliasChaseKey a)
#guard formerList.all fun x => (keysOf formerList).contains (fromText x)
#guard !(keysOf formerList).contains (fromText "missing")

/-! ## 3. Whole runs: the former evaluator, the current one and the public run -/

/-- The public run (`runResultWithState`) of a program whose root accepts an empty supply, with its
    root read answered by `eval`: the public admission prefix (`withAdmittedProgram`), whose refusal
    ends the run before `eval` is asked, then the root's run value and the run result boundary.
    These programs state no root-row facts. -/
def runWith (eval : EvalRec) (e : Expr) : EvalM Result :=
  withAdmittedProgram e fun e => do
    let ctx : EvalCtx := { callStack := [preludeAlg] }
    exportRunValue (<- eval (.evalRunValue e ctx []))

/-- Compare the full result and state, including the state at a failure. The public entry point
    exposes the final state on success. -/
def agrees (e : Expr) : Bool :=
  let former := runWith (formerFuel initialFuel).1 e
  let current := reprStr ((runWith (evalFuel initialFuel) e).runState EvalState.empty)
  reprStr (former.runState EvalState.empty) == current && current == reprStr ((runResultM e).runState EvalState.empty)

def outcome (e : Expr) : Except Error Result :=
  ((runWith (formerFuel initialFuel).1 e).runState EvalState.empty).1

/-- A program over the runtime-alias fixtures (`RuntimeAliasGuards.runRA`). -/
def prog (decls : List (Ident × Algorithm)) (rows : List Expr) : Expr := program (extra ++ extraRA ++ decls) rows

-- Transparent and runtime aliases: `A = R.Algorithm`, `B = A`.
#guard agrees (prog aliasR [callN "A" [.num 9]]) && valueIs (outcome (prog aliasR [callN "A" [.num 9]])) (.atom 81)
#guard agrees (prog aliasR [callN "B" [.num 3]]) && valueIs (outcome (prog aliasR [callN "B" [.num 3]])) (.atom 9)
-- A parameter row passed into a call, and an alias passed on into a higher-order call.
#guard agrees (prog [] [callN "UseA" [.resolve "Sq"]]) && valueIs (outcome (prog [] [callN "UseA" [.resolve "Sq"]])) (.atom 81)
#guard agrees (prog aliasR [callN "Ap" [.resolve "A", .num 7]])
  && valueIs (outcome (prog aliasR [callN "Ap" [.resolve "A", .num 7]])) (.atom 49)
-- Aliases of members: a parameter-rooted member path, and a static one.
#guard agrees (prog [] [callN "UseB" [.resolve "Box10"]]) && valueIs (outcome (prog [] [callN "UseB" [.resolve "Box10"]])) (.atom 30)
def staticMember : List (Ident × Algorithm) :=
  [("LibQ", alg [] [] [publicProp "KQ" (alg [] [] [] [.num 99])] []),
   ("AQ", alias (.dotMember (.resolve "LibQ") "KQ" (.resolve "KQ") none))]
#guard agrees (prog staticMember [.resolve "AQ"]) && valueIs (outcome (prog staticMember [.resolve "AQ"])) (.atom 99)
-- One declaration wired under two holders: two bindings.
def twoHolders : Expr :=
  prog [("Box1", runtimeAliasHolder "Sq"), ("Box2", runtimeAliasHolder "Inc")]
    [.call (.dotCall (.resolve "Box1") "A" none) [.num 3], .call (.dotCall (.resolve "Box2") "A" none) [.num 3]]
#guard agrees twoHolders && valueIs (outcome twoHolders) (.sequenceValue [.atom 9, .atom 4])
-- A self-link: the projection re-enters its own flight (`demandCycle`).
def selfLink : Expr :=
  prog [("A", alias (algorithm R)), ("R", alg [] [] [] [callN "Capture" [callN "A" [.num 1]]])] [callN "A" [.num 2]]
#guard agrees selfLink && isCycle (outcome selfLink)
def selfAlgorithm : Expr := prog [("A", alias (algorithm (.resolve "A")))] [.resolve "A"]
#guard agrees selfAlgorithm && isCycle (outcome selfAlgorithm)
-- An alias cycle met inside a nested receiver walk (`A = B.C`, `B = A`, opened): a STRUCTURE visit of
-- the enclosing walk revisited, the alias cycle under both keys.
def isAliasCycle : Except Error Result → Bool
  | .error e => match innermost e with
    | .illegalInEval message => message == aliasCycleMessage
    | _ => false
  | .ok _ => false
def receiverCycle (opened : String) : Expr :=
  .algorithmExpr (algPrivate [] [.resolve opened]
    [("A", alias (.dotMember (.resolve "B") "C" (.resolve "C") none)), ("B", alias (.resolve "A"))]
    [.resolve "Y"])
#guard ["A", "B"].all fun opened => agrees (receiverCycle opened) && isAliasCycle (outcome (receiverCycle opened))

-- Malformed trees: admission refuses them before the evaluator is asked. The former run, the current
-- run and the public run report the same first refusal from the empty state, and so does a run whose
-- evaluator fails whenever it is asked. Neither alias is read: one declaration identity with two written
-- targets (FWD-03), and an alias whose target is not a static path.
def copiedAliases : Expr :=
  prog [("C1", .alias none [] [] (.resolve "Sq") (some (.shared 900))),
    ("C2", .alias none [] [] (.resolve "Inc") (some (.shared 900)))] [.num 1]
def numberAlias : Expr := prog [("N", alias (.num 1))] [.num 1]
/-- An evaluator that fails whenever it is asked. -/
def refusingEval : EvalRec := fun _ => .error (.illegalInEval "evaluator asked")
def refusedBeforeEvaluation (e : Expr) (refusal : Error) : Bool :=
  let expected := reprStr ((Except.error refusal : Except Error Result), EvalState.empty)
  agrees e && reprStr ((runWith (formerFuel initialFuel).1 e).runState EvalState.empty) == expected
    && reprStr ((runWith refusingEval e).runState EvalState.empty) == expected
#guard refusedBeforeEvaluation copiedAliases (.illegalInEval (aliasDeclarationConflictMessage "Sq" "Inc"))
#guard refusedBeforeEvaluation numberAlias (.illegalInEval (aliasTargetNotStaticPathMessage "(num)"))
-- An admitted program asks the evaluator: the refusing evaluator's error is then the run's.
#guard match (runWith refusingEval (prog aliasR [callN "A" [.num 9]])).runState EvalState.empty with
  | (.error (.illegalInEval message), _) => message == "evaluator asked"
  | _ => false

-- A former chase over a former visited list: the cycle is decided by the list's keys, a malformed
-- string and a duplicate included.
def chaseCtx : EvalCtx := { callStack := [] }
def formerChase (xs : List String) : String :=
  reprStr (((formerFuel initialFuel).2.chase true false namedRef chaseCtx xs none).runState EvalState.empty)
def currentChase (vs : List AliasChaseKey) : String :=
  reprStr ((evalFuel initialFuel (.resolveAliasChase true false namedRef chaseCtx vs none)).runState EvalState.empty)
#guard formerChase ["garbage", legacyAliasChaseKey namedRef, legacyAliasChaseKey namedRef]
  == currentChase [fromText "garbage", aliasChaseKey namedRef, aliasChaseKey namedRef]
#guard (formerChase ["garbage", legacyAliasChaseKey namedRef]).startsWith "(Except.error"
#guard formerChase ["garbage"] == currentChase [fromText "garbage"]
-- The carrier (same declaration) is the same step: its visit is the reference's revisit.
#guard formerChase [legacyAliasChaseKey namedCarrier] == currentChase [aliasChaseKey namedRef]

/-- An old route oracle inspects the full list and writes state before an error. Reordering or
    dropping a raw entry changes its answer. The structure chase prepends its own key. -/
def observingOracle : LegacyChaseOracle where
  stepIsRuntime a _ _ xs := do
    if xs == [legacyAliasChaseKey a, "?", "", "?"] then
      modify fun s => { s with nextRuntimeDeclaration := s.nextRuntimeDeclaration + 1 }
      .error (.illegalInEval "observed visits")
    else pure true
  chase := (LegacyChaseOracle.ofCurrent (evalFuel 0)).chase

def observed (current : Bool) (xs : List String) : Bool :=
  let oracle := evalFuel 0
  let step := if current then
      EvalBody.resolveAliasChase (observingOracle.toCurrent oracle) false false namedRef chaseCtx (keysOf xs) none
    else legacyResolveAliasChase observingOracle oracle false false namedRef chaseCtx xs none
  let (result, state) := step.runState { nextRuntimeDeclaration := 7 }
  match result with
  | .error (.illegalInEval msg) => msg == "observed visits" && state.nextRuntimeDeclaration == 8
  | _ => false

#guard [true, false].all fun current => observed current ["?", "", "?"] &&
  !observed current ["?", "?", ""] && !observed current ["?", ""]

/-! ## 4. Axioms: the standard three, no `sorry` -/

/-- info: 'KatLang.AliasChaseKeyCorrespondence.keyText_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.keyText_inj

/-- info: 'KatLang.AliasChaseKeyCorrespondence.aliasChaseKey_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.aliasChaseKey_eq_iff

/-- info: 'KatLang.AliasChaseKeyCorrespondence.decodeKey_fieldsText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.decodeKey_fieldsText

/-- info: 'KatLang.AliasChaseKeyCorrespondence.text_fromText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.text_fromText

/-- info: 'KatLang.AliasChaseKeyCorrespondence.fromText_keyText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.fromText_keyText

/-- info: 'KatLang.AliasChaseKeyCorrespondence.contains_keysOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.contains_keysOf

/-- info: 'KatLang.AliasChaseKeyCorrespondence.cycle_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.cycle_decision

/-- info: 'KatLang.AliasChaseKeyCorrespondence.legacyResolveAliasChase_ofCurrent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.legacyResolveAliasChase_ofCurrent

/-- info: 'KatLang.AliasChaseKeyCorrespondence.resolveAliasChase_toCurrent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.resolveAliasChase_toCurrent

/-- info: 'KatLang.AliasChaseKeyCorrespondence.legacyResolveAliasChase_toCurrent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.legacyResolveAliasChase_toCurrent

/-- info: 'KatLang.AliasChaseKeyCorrespondence.legacyAliasStepIsRuntime_toCurrent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.legacyAliasStepIsRuntime_toCurrent

/-- info: 'KatLang.AliasChaseKeyCorrespondence.formerFuel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AliasChaseKeyCorrespondence.formerFuel_eq

end KatLang.AliasChaseKeyCorrespondenceGuards
