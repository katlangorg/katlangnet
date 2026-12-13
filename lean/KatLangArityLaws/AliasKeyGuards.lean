import KatLangArityLaws.RuntimeAliasGuards

open KatLang KatLang.CallReferenceGuards KatLang.AlgorithmProjectionGuards KatLang.RuntimeAliasGuards

/-!
# The two alias keys: executable checks (ledger E-35, E-36)

An alias chase records each binding it passes under an `AliasChaseKey`, and a run's table of binding
cells is keyed by `AliasBindingCellKey`. Each key is three typed fields: the host marks and the owned
component marks of the alias's declaring chain, and the rest of the identity as opaque printed text. Their
laws are in `HostScopeIdentity.lean` and `RuntimeAlias.lean`; more guards of both keys are in
`RuntimeAliasGuards.lean` and `CoreTests/HostScopeIdentity.lean`. Each guard here EXECUTES compiled code:
the printed remainders are compared by running the printer, which no kernel proof reduces (E-18.13).

1. THE CHASE KEY (§ 1): what makes two visits one step and what separates them, and the cycle a chase
   reports when its visited list holds the alias's key.
2. THE BINDING CELL KEY (§ 2): the uses it identifies and the uses it separates, the key of a value view,
   and the marks as fields.
3. THE TABLE (§ 3): the first row of a key wins, and a detached reader is judged on that row's cell.
4. WHOLE PROGRAMS (§ 4): a run records no key twice. The fuelled and public runs agree on the result
   and state, including on failure. Admission precedes evaluation.

These checks stood among the guards that compared each key with its former text
(`AliasChaseKeyCorrespondenceGuards.lean` and `AliasBindingCellKeyCorrespondenceGuards.lean` at
`e03032f0`). Those comparisons are retired (ledger § Retired frozen claims, 2026-12-13); what they checked
about the live keys is restated here.
-/

namespace KatLang.AliasKeyGuards

/-! ## 1. The chase key -/

-- Declaration-less (host-built) aliases are keyed by their printed shape: a reference to `A` and a
-- carrier of `B` are two steps; their binding identities alone (no shape) are one.
def anonA : Algorithm := .alias none [] [] (.resolve "A") none true
def anonB : Algorithm := .alias none [] [] (.resolve "B") none false
#guard aliasChaseKey anonA != aliasChaseKey anonB
#guard aliasCellKey anonA == aliasCellKey anonB
#guard (aliasChaseKey anonA).remainder == aliasCellShapeKey anonA ++ "#" ++ reprStr (cacheAlgorithmShape anonA)

-- One declaration identity as a reference and as a carrier: one binding, one step.
def namedRef : Algorithm := .alias none [] [] (.resolve "A") (some (.syntax 8)) true
def namedCarrier : Algorithm := .alias none [] [] (.resolve "B") (some (.syntax 8)) false
#guard aliasChaseKey namedRef == aliasChaseKey namedCarrier
#guard aliasChaseKey namedRef == aliasCellKey namedRef

/-- An alias of declaration `shared 950` under the given level. -/
def aliasUnder (scope : ScopeCtx) : Algorithm :=
  .alias (some scope) [] [] (.dotCall (.resolve "R") "Algorithm" none) (some (.shared 950))

-- Owned component marks: a level whose own lists declare something (here one `open` target) is
-- marked by its declaration (`componentToken?`); two declarations are two steps.
def declaringLevel (id : PropertyIdentity) : ScopeCtx :=
  ((alg [] [.algorithmExpr (alg [] [] [] [.num 9])] [] []).withDeclarationId (some id)).asScopeCtx
def oneDeclaration : ScopeCtx := declaringLevel (.shared 42)
def otherDeclaration : ScopeCtx := declaringLevel (.shared 43)
#guard (aliasChaseKey (aliasUnder oneDeclaration)).componentMarks == [(0, 85)]
#guard aliasChaseKey (aliasUnder oneDeclaration) != aliasChaseKey (aliasUnder otherDeclaration)
-- A level that declares nothing contributes no component, whatever identity it carries: nothing a
-- lookup reads there could separate two such levels, so their declarations are no part of the key.
def emptyLevel (id : PropertyIdentity) : ScopeCtx :=
  ((alg [] [] [] []).withDeclarationId (some id)).asScopeCtx
#guard (aliasChaseKey (aliasUnder (emptyLevel (.shared 42)))).componentMarks == []
#guard aliasChaseKey (aliasUnder (emptyLevel (.shared 42))) == aliasChaseKey (aliasUnder (emptyLevel (.shared 43)))

-- DISTINCT ACTIVATION CHAINS: an activation of a level ABOVE the declaring one, with the same activation
-- at the declaring level, is part of the key: the whole chain is in the remainder.
def outerLevel (activation : Option Nat) : ScopeCtx := .mk none ["x"] [] [] [] [] activation none
def innerLevel (outer : Option Nat) : ScopeCtx := .mk (some (outerLevel outer)) ["y"] [] [] [] [] (some 1) none
def chained (outer : Option Nat) : Algorithm :=
  ((alias (.resolve "R")).withDeclarationId (some (.shared 9))).withParent (some (innerLevel outer))
#guard aliasChaseKey (chained (some 0)) != aliasChaseKey (chained (some 2))
#guard aliasChaseKey (chained none) != aliasChaseKey (chained (some 0))
#guard aliasChaseKey (chained (some 0)) == aliasChaseKey (chained (some 0))

/-- The chase of `namedRef` that starts with the given visited list. -/
def chase (visited : List AliasChaseKey) : Except Error AliasChaseEnd × EvalState :=
  (evalFuel initialFuel (.resolveAliasChase true false namedRef { callStack := [] } visited none)).runState EvalState.empty

/-- The chase reports the alias cycle. -/
def isAliasCycle {α : Type} : Except Error α → Bool
  | .error e => match innermost e with
    | .illegalInEval message => message == aliasCycleMessage
    | _ => false
  | .ok _ => false

def reportsCycle (visited : List AliasChaseKey) : Bool := isAliasCycle (chase visited).1

-- THE VISITED LIST DECIDES THE CYCLE: the alias's own key anywhere in it, once or twice, is a revisit, and
-- so is its carrier's (one declaration, one step). A list without it changes nothing.
#guard reportsCycle [aliasChaseKey anonA, aliasChaseKey namedRef, aliasChaseKey namedRef]
#guard reportsCycle [aliasChaseKey namedCarrier]
#guard !reportsCycle [aliasChaseKey anonA] && reprStr (chase [aliasChaseKey anonA]) == reprStr (chase [])

/-- The route decision sees the structure chase's new key, then every earlier visit in order.
    Mark the state before failing so the observation checks the state as well as the error. -/
def observingOracle : EvalRec := fun c =>
  match c with
  | .aliasStepIsRuntime a _ _ xs => do
      if xs == [aliasChaseKey a, aliasChaseKey anonA, aliasChaseKey anonB, aliasChaseKey anonA] then
        modify fun s => { s with nextRuntimeDeclaration := s.nextRuntimeDeclaration + 1 }
        .error (.illegalInEval "observed visits")
      else pure true
  | c => evalFuel 0 c

def observed (xs : List AliasChaseKey) : Bool :=
  let step := EvalBody.resolveAliasChase observingOracle false false namedRef { callStack := [] } xs none
  let (result, state) := step.runState { nextRuntimeDeclaration := 7 }
  match result with
  | .error (.illegalInEval msg) => msg == "observed visits" && state.nextRuntimeDeclaration == 8
  | _ => false

#guard observed [aliasChaseKey anonA, aliasChaseKey anonB, aliasChaseKey anonA] &&
  !observed [aliasChaseKey anonA, aliasChaseKey anonA, aliasChaseKey anonB] &&
  !observed [aliasChaseKey anonA, aliasChaseKey anonB]

/-! ## 2. The binding cell key -/

def target : Expr := algorithm R

/-- An identified alias (declaration `shared 7`) under the given level. -/
def identifiedUnder (level : ScopeCtx) : Algorithm :=
  ((alias target).withDeclarationId (some (.shared 7))).withParent (some level)

/-- A declaration-less (host-built) alias with the given row under the given level. -/
def anonymousUnder (row : Expr) (level : ScopeCtx) : Algorithm := (alias row).withParent (some level)

def hostLevel (token : Nat) : ScopeCtx := .mk none ["p"] [] [keyedProp .exported] [] [] none (some (.host token))
def componentLevel (component : Nat) : ScopeCtx :=
  .mk none ["p"] [] [keyedProp .exported] [] [] none (some (.shared component))
def nestedUnder (parent : ScopeCtx) : ScopeCtx := .mk (some parent) [] [] [keyedProp .exported] [] [] none none

def sampleAliases : List Algorithm :=
  [keyedAlias .exported none, keyedAlias .exported (some 0), keyedAlias .exported (some 1),
   keyedAlias (.localCapturedAncestorParams ["p"]) none, keyedAlias (.localCapturedAncestorParams ["p"]) (some 0),
   keyedAlias (.localCapturedAncestorParams ["p"]) (some 1),
   (keyedAlias .exported none).withParent (some (keyedOwner 20)),
   identifiedUnder (hostLevel 1), identifiedUnder (hostLevel 2),
   identifiedUnder (nestedUnder (hostLevel 1)), identifiedUnder (nestedUnder (hostLevel 2)),
   identifiedUnder (componentLevel 1), identifiedUnder (componentLevel 2),
   identifiedUnder (nestedUnder (componentLevel 1)), identifiedUnder (nestedUnder (componentLevel 2)),
   anonymousUnder target (hostLevel 1), anonymousUnder (.param "p") (hostLevel 1),
   anonymousUnder target (nestedUnder (componentLevel 1))]

def sampleStates : List EvalState := [EvalState.empty, twoContexts, twoCalls]
def sampleContexts : List EvalCtx := [accessCtx 1, accessCtx 2]

/-- Every sample use: alias, access context and state. -/
def sampleUses : List (Algorithm × EvalCtx × EvalState) :=
  sampleAliases.flatMap fun a => sampleContexts.flatMap fun c => sampleStates.map fun s => (a, c, s)

/-- The key of a use. -/
def keyOf (u : Algorithm × EvalCtx × EvalState) : AliasBindingCellKey := aliasBindingCellKey u.1 u.2.1 u.2.2

#guard sampleUses.length == 108
-- Fewer keys than uses: the samples identify some uses (one cell for several contexts, states or
-- wirings) and separate others (two declarations are two cells: `componentLevel 1` and
-- `componentLevel 2`, directly and nested).
#guard (sampleUses.map keyOf).eraseDups.length == 20

-- IDENTIFIED REUSE: one declaration under a level and under that level with an activation has one key.
example : aliasBindingCellScopeKey (identifiedUnder ((hostLevel 1).withActivation 4)) =
    aliasBindingCellScopeKey (identifiedUnder (hostLevel 1)) :=
  KatLang.RuntimeAliasLaws.aliasBindingCellScopeKey_withActivation (hostLevel 1) 4 [] [] target (some (.shared 7)) true

-- ANONYMOUS REUSE: two declaration-less aliases with different rows under one level share ONE cell key,
-- while their chase visits differ (the chase key carries the anonymous shape).
example : aliasBindingCellKey (anonymousUnder target (hostLevel 1)) (accessCtx 1) {} =
    aliasBindingCellKey (anonymousUnder (.param "p") (hostLevel 1)) (accessCtx 1) {} := rfl
#guard aliasChaseKey (anonymousUnder target (hostLevel 1)) != aliasChaseKey (anonymousUnder (.param "p") (hostLevel 1))

-- VALUE-VIEW IDENTITY: the value view is keyed as its alias.
#guard sampleUses.all fun u => match u.1 with
  | .alias p op pr row id reference =>
      aliasBindingCellKey (Algorithm.alias p op pr row id reference).aliasPropertyView u.2.1 u.2.2 == keyOf u
  | _ => false

-- The host and component marks are the key's own fields.
def hostMarked : AliasBindingCellKey := aliasBindingCellKey (identifiedUnder (nestedUnder (hostLevel 2))) (accessCtx 1) {}
def componentMarked : AliasBindingCellKey := aliasBindingCellKey (identifiedUnder (componentLevel 2)) (accessCtx 1) {}
#guard hostMarked.hostMarks == [(1, 2)] && hostMarked.componentMarks == []
#guard componentMarked.hostMarks == [] && componentMarked.componentMarks == [(0, 5)]

-- Two calls of one owner: the printed owning invocations differ, the premise of
-- `aliasBindingCellKey_exported_calls_differ` (ledger E-18.13 printing boundary, executed).
#guard reprStr (propertyOwnerInvocation (keyedAlias .exported (some 0)).parent twoCalls) !=
  reprStr (propertyOwnerInvocation (keyedAlias .exported (some 1)).parent twoCalls)

/-! ## 3. The table -/

def sampleUse : Algorithm × EvalCtx × EvalState := (keyedAlias .exported none, accessCtx 1, EvalState.empty)
def otherKey : AliasBindingCellKey := { hostMarks := [], componentMarks := [], remainder := "x" }

def anyCell : NeedCell := { suspension := .expression (.num 0) { callStack := [] } [] }

/-- Lookups and installation over the live table, including an unrelated key and a duplicate. -/
def hitState : EvalState :=
  { needs := #[anyCell, anyCell, anyCell], aliasCells := [(otherKey, 8), (keyOf sampleUse, 1), (keyOf sampleUse, 2)] }
def missState : EvalState := { aliasCells := [(otherKey, 0)] }

def observe (r : Except Error Nat × EvalState) : Option Nat × Nat × List (AliasBindingCellKey × Nat) :=
  (r.1.toOption, r.2.needs.size, r.2.aliasCells)

def observeView (r : Except Error (Option Nat) × EvalState) : Option (Option Nat) × List (AliasBindingCellKey × Nat) :=
  (r.1.toOption, r.2.aliasCells)

-- The sample key occurs twice after an unrelated row. Its first address wins.
#guard lookupAliasCell (keyOf sampleUse) hitState.aliasCells == some 1
#guard lookupAliasCell otherKey hitState.aliasCells == some 8
#guard observe ((aliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState hitState) ==
  (some 1, 3, hitState.aliasCells)
#guard observe ((aliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState missState) ==
  (some 0, 1, (keyOf sampleUse, 0) :: missState.aliasCells)
#guard match (aliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState missState with
  | (.ok a, t) => observe ((aliasBindingCell sampleUse.1 target sampleUse.2.1).runState t) == (some a, 1, t.aliasCells)
  | _ => false
#guard observeView ((valueViewCell? sampleUse.1.aliasPropertyView sampleUse.2.1).runState hitState) ==
  (some (some 1), hitState.aliasCells)
#guard match (aliasBindingCell sampleUse.1 (.param "p") sampleUse.2.1).runState hitState with
  | (.error (.unknownName "p"), t) => t.needs.size == 3 && t.aliasCells == hitState.aliasCells
  | _ => false

/-- The cell at address 0 read the activation 3 under watermark 4; the table holds the sample key there,
    behind another row, and a later duplicate. -/
def readState : EvalState :=
  { needs := #[anyCell],
    aliasCells := [(otherKey, 9), (keyOf sampleUse, 0), (keyOf sampleUse, 5)],
    cellInputs := { records := [(0, { watermark := 4, refusal := aliasReuseRefusal sampleUse.1, reads := [3] })] } }

def reader (owners : List Nat) : EvalCtx := { accessCtx 1 with detachedBefore := 4, detachedOwners := owners }

/-- What a reader that detaches the given owners gets from the sample alias's recorded cell. -/
def readAs (owners : List Nat) : String :=
  match ((aliasBindingCell sampleUse.1 target (reader owners) >>= fun a =>
    reuseRetainedCell a (reader owners) (pure 7 : EvalM Nat)).runState readState).1 with
  | .ok a => toString a
  | .error e => reprStr e

-- A reader that detaches the read input is refused with the alias's refusal, the channel never runs …
#guard [[3], [2, 3]].all fun owners => readAs owners == reprStr (aliasReuseRefusal sampleUse.1)
-- … another reader is admitted and reads the channel.
#guard [[], [2]].all fun owners => readAs owners == "7"

/-! ## 4. Whole programs -/

/-- No key is recorded twice. -/
def keysDistinct (s : EvalState) : Bool := (s.aliasCells.map Prod.fst).eraseDups.length == s.aliasCells.length

def finalState (decls : List (Ident × Algorithm)) (rows : List Expr) : EvalState := (publicationState4 decls rows).2

-- The property-read / explicit-call lifetime programs and the exported-alias programs of
-- `RuntimeAliasGuards`, whose values and cell counts are pinned there.
#guard keysDistinct (finalState (localDecls [readB, readB, memberA, memberA, callN "B" [], memberA]) [callN "FL" [.num 5]])
#guard (finalState (localDecls [readB, callN "B" []]) [callN "FL" [.num 5]]).aliasCells.length == 2
#guard keysDistinct (finalState exportedDecls [callN "FE3" [.num 0], callN "FE2" [.num 1], callN "FE3" [.num 2]])
#guard keysDistinct (finalState exportedDecls
  [.call (.dotCall (.resolve "OuterP") "A" none) [], callN "OuterP" [.num 0],
   .call (.dotCall (.resolve "OuterP") "A" none) []])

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
  reprStr ((runWith (evalFuel initialFuel) e).runState EvalState.empty) ==
    reprStr ((runResultM e).runState EvalState.empty)

def outcome (e : Expr) : Except Error Result :=
  ((runWith (evalFuel initialFuel) e).runState EvalState.empty).1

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
-- Opening either end of the cycle revisits the enclosing structure chase during a receiver walk.
def receiverCycle (opened : String) : Expr :=
  .algorithmExpr (algPrivate [] [.resolve opened]
    [("A", alias (.dotMember (.resolve "B") "C" (.resolve "C") none)), ("B", alias (.resolve "A"))]
    [.resolve "Y"])
#guard ["A", "B"].all fun opened => agrees (receiverCycle opened) && isAliasCycle (outcome (receiverCycle opened))

-- Admission rejects malformed aliases before calling the evaluator, preserving the entry state.
def copiedAliases : Expr :=
  prog [("C1", .alias none [] [] (.resolve "Sq") (some (.shared 900))),
    ("C2", .alias none [] [] (.resolve "Inc") (some (.shared 900)))] [.num 1]
def numberAlias : Expr := prog [("N", alias (.num 1))] [.num 1]
/-- An evaluator that fails whenever it is asked. -/
def refusingEval : EvalRec := fun _ => .error (.illegalInEval "evaluator asked")
def refusedBeforeEvaluation (e : Expr) (refusal : Error) : Bool :=
  let expected := reprStr ((Except.error refusal : Except Error Result), EvalState.empty)
  agrees e && reprStr ((runResultM e).runState EvalState.empty) == expected
    && reprStr ((runWith refusingEval e).runState EvalState.empty) == expected
#guard refusedBeforeEvaluation copiedAliases (.illegalInEval (aliasDeclarationConflictMessage "Sq" "Inc"))
#guard refusedBeforeEvaluation numberAlias (.illegalInEval (aliasTargetNotStaticPathMessage "(num)"))
-- An admitted program asks the evaluator: the refusing evaluator's error is then the run's.
#guard match (runWith refusingEval (prog aliasR [callN "A" [.num 9]])).runState EvalState.empty with
  | (.error (.illegalInEval message), _) => message == "evaluator asked"
  | _ => false

end KatLang.AliasKeyGuards
