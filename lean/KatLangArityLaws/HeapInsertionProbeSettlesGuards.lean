import KatLangArityLaws.HeapInsertionProbeSettles
import KatLangArityLaws.HeapInsertionBinderExitsGuards
import KatLangArityLaws.CallReferenceGuards

open KatLang KatLang.HeapInsertion

/-!
# Guards: the retained-collector probe on born heaps (ledger E-18.11, E-33)

`HeapInsertionProbeSettles.lean` proves that every hop of the probe's walk descends from a born cell
(`hop_descends`), so the walk from a live cell settles within the heap's size (`walk_settles`,
`settles_of_born_live`) and every walk on a born heap is fuel-stable for every extra fuel (`probeFuel_of_born`).
These guards run the compiled evaluator:

* **Real programs.** In whole programs `count` probes through one, two and three transparent references and through
  a member path, and `first`, `last` and `take` through two. On every final heap:
  * every production hop descends (`hopsDescendB`);
  * every walk answers the same, state included, at the heap's size plus one and plus three (`fuelStableB`);
  * `bornB` checks each suspended expression's caller need tier and the snapshot of every activation its
    caller's chains name. The full birth bound is checked by `HeapInsertionCellsBornGuards.birthBoundsB`.
* **Both sides of an insertion on a real heap.** The two-hop program's final heap is used as a binder entry state.
  `count` over the outer reference cell binds the retained slice on both sides of an insertion at three bases,
  shifted on the plan side, with the embedded final state (`insertedAt`).
* **Reached binder entries.** E-26 replays the public runs from the empty state. A positive breakpoint pins the
  collection probe and its shortest settling bound, and a second checks every binder entry against its own heap
  bound (`public_entry_settles`). The runs include a terminal miss on a written literal.
* **What the born premise excludes.** Hand-built states whose caller names an activation recorded with a need tier
  at or above the cell. Production's own hop then climbs to a younger cell (`climb`), or loops on the cell itself
  (`selfLoop`): that walk misses at every fuel and never settles. Neither state is born (`bornB` is false), so
  `hop_descends` does not apply. A cycle whose hops preserve the full state gives the same miss for every extra
  fuel (`fuelStable_of_closed_misses`). The counter oracle of `HeapInsertionBinderExitsGuards` changes the next
  address it returns after revisiting a cell.
* **The empty heap.** `EvalState.empty` is born and fuel-stable for every extra fuel, and no walk settles within
  its bound: the two claims differ there (kernel example).
-/

namespace KatLang.HeapInsertionProbeSettlesGuards

open KatLang.CallReferenceGuards (finalHeap valueIs)
open KatLang.HeapInsertionProbeSettles

/-! ## Checks over a heap -/

/-- The activations a context's chains name: its head scope's and each call-stack algorithm's parent chain. -/
def ctxActs (ctx : EvalCtx) : List Nat :=
  (ScopeCtx.activationChain ctx.headScope).filterMap id ++
    ctx.callStack.flatMap (fun a => (ScopeCtx.activationChain a.parent).filterMap id)

/-- The caller-chain check on every cell: a suspended expression's own need tier and the recorded
    snapshot of every activation its caller's chains name lie below its address. -/
def bornB (s : EvalState) : Bool :=
  (List.range s.needs.size).all fun a =>
    match s.needs[a]? with
    | some { suspension := .expression _ caller _, .. } =>
        caller.needEnv.all (fun p => decide (p.2 < a)) &&
          (ctxActs caller).all fun k =>
            match s.lexicalActivations[k]? with
            | some act => act.needs.all (fun p => decide (p.2 < a))
            | none => false
    | _ => true

/-- Production's hop from every suspended expression answers a cell below it, or none. -/
def hopsDescendB (rec : EvalRec) (s : EvalState) : Bool :=
  (List.range s.needs.size).all fun a =>
    match s.needs[a]? with
    | some { suspension := .expression src caller _, .. } =>
        match ((EvalBody.transparentRetainedCell? rec src caller).runState s).1 with
        | .ok (some next) => decide (next < a)
        | _ => true
    | _ => true

/-- Every walk, from every cell and one address past the heap, answers the same with `k` more fuel. -/
def fuelStableB (rec : EvalRec) (k : Nat) (s : EvalState) : Bool :=
  (List.range (s.needs.size + 1)).all fun a =>
    reprStr ((EvalBody.retainedCellSlice? rec (s.needs.size + k) a).runState s) ==
      reprStr ((EvalBody.retainedCellSlice? rec s.needs.size a).runState s)

/-- The final state of a successful run. -/
def finalState (e : Expr) : EvalState :=
  match runResultWithState e with
  | .ok (_, s) => s
  | .error _ => {}

/-- All three checks on a run's final state, at the evaluator's fuel `n`. -/
def heapChecks (n : Nat) (e : Expr) : Bool :=
  let s := finalState e
  0 < s.needs.size && bornB s && hopsDescendB (evalFuel n) s &&
    fuelStableB (evalFuel n) 1 s && fuelStableB (evalFuel n) 3 s

/-! ## Real programs -/

/-- A transparent reference to the parameter `x`. -/
def rowAlias (x : Ident) : Algorithm := .alias none [] [] (.param x) none true

def collecting (name : Ident) : List CallableParameter := [{ name := name, kind := .collecting }]

def callF (f : Ident) (args : List Expr) : Expr := .call (.resolve f) args

/-- `G(*xs) = { R = xs; b(R) }`, run on `G(1, 2, 3)`: one hop, from `R`'s cell to the collector. -/
def oneHop (b : Ident) (more : List Expr := []) : Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("G", algWithParameters (collecting "xs") [] (propsPrivate [("R", rowAlias "xs")])
      [callF b (.resolve "R" :: more)])]
    [callF "G" [.num 1, .num 2, .num 3]])

/-- `H(y) = { S = y; b(S) }`, `G(*xs) = { R = xs; H(R) }`, run on `G(1, 2, 3)`: two hops, `S`'s cell to `R`'s cell
    to the collector. -/
def twoHop (b : Ident) (more : List Expr := []) : Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("H", alg ["y"] [] (propsPrivate [("S", rowAlias "y")]) [callF b (.resolve "S" :: more)]),
    ("G", algWithParameters (collecting "xs") [] (propsPrivate [("R", rowAlias "xs")]) [callF "H" [.resolve "R"]])]
    [callF "G" [.num 1, .num 2, .num 3]])

/-- Three hops: `K(z) = { T = z; count(T) }`, `H(y) = { S = y; K(S) }`, `G(*xs) = { R = xs; H(R) }`. -/
def threeHop : Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("K", alg ["z"] [] (propsPrivate [("T", rowAlias "z")]) [callF "count" [.resolve "T"]]),
    ("H", alg ["y"] [] (propsPrivate [("S", rowAlias "y")]) [callF "K" [.resolve "S"]]),
    ("G", algWithParameters (collecting "xs") [] (propsPrivate [("R", rowAlias "xs")]) [callF "H" [.resolve "R"]])]
    [callF "G" [.num 1, .num 2, .num 3]])

/-- A member path: `H(y) = { Box = { A = y }; count(Box.A) }`, `G(*xs) = { R = xs; H(R) }`. -/
def memberPath : Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("H", alg ["y"] [] (propsPrivate [("Box", alg [] [] [publicProp "A" (rowAlias "y")] [])])
      [callF "count" [dotCall (.resolve "Box") "A"]]),
    ("G", algWithParameters (collecting "xs") [] (propsPrivate [("R", rowAlias "xs")]) [callF "H" [.resolve "R"]])]
    [callF "G" [.num 1, .num 2, .num 3]])

-- The probing builtins answer through the retained slice, however many references the walk crosses.
#guard valueIs (runResult (oneHop "count")) (.atom 3)
#guard valueIs (runResult (twoHop "count")) (.atom 3)
#guard valueIs (runResult threeHop) (.atom 3)
#guard valueIs (runResult memberPath) (.atom 3)
#guard valueIs (runResult (twoHop "first")) (.atom 1)
#guard valueIs (runResult (twoHop "last")) (.atom 3)
#guard valueIs (runResult (twoHop "take" [.num 2])) (.listValue [.atom 1, .atom 2])

-- The two-hop heap: the argument cells, the collector at 3, then `R`'s cell and `S`'s cell, each hop one cell down.
#guard (finalState (twoHop "count")).needs.size == 6
#guard match ((finalState (twoHop "count")).needs[3]? : Option NeedCell) with
  | some { suspension := .collector [0, 1, 2], .. } => true
  | _ => false
#guard match ((finalState (twoHop "count")).needs[5]? : Option NeedCell),
    ((finalState (twoHop "count")).needs[4]? : Option NeedCell) with
  | some { suspension := .expression src5 c5 _, .. }, some { suspension := .expression src4 c4 _, .. } =>
      (match ((EvalBody.transparentRetainedCell? (evalFuel 300) src5 c5).runState (finalState (twoHop "count"))).1,
          ((EvalBody.transparentRetainedCell? (evalFuel 300) src4 c4).runState (finalState (twoHop "count"))).1 with
        | .ok (some 4), .ok (some 3) => true
        | _, _ => false)
  | _, _ => false

-- On each final heap the caller-chain check passes, every hop descends, and one and three more fuel agree.
#guard heapChecks 300 (oneHop "count")
#guard heapChecks 300 (twoHop "count")
#guard heapChecks 300 threeHop
#guard heapChecks 300 memberPath
#guard heapChecks 300 (twoHop "first")
#guard heapChecks 300 (twoHop "last")
#guard heapChecks 300 (twoHop "take" [.num 2])

/-- Pin the number of reference hops at a binder the program really reaches, including zero on a terminal miss. -/
def atProbe (hops : Nat) : EvaluatorDialogue.Stop
  | .bindSequenceBuiltinArguments b metadata args _ _, s =>
    match collectSequenceCallableCallItems args with
    | ci :: rest => rest.length == metadata.suffixArgs.length && b.readsRetainedCollector && ci.need?.any fun a =>
      (residual? evalUnbounded hops a s).isSome && (residual? evalUnbounded (hops + 1) a s).isNone
    | [] => false
  | _, _ => false

def reachedProbe (e : Expr) (hops : Nat) (rows : RootRowInputs := []) : Bool :=
  let stops := fun stop =>
    ((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt stop initialFuel) e rows).runState
      EvalState.empty).1.isIncomplete
  stops (atProbe hops) && !stops exhaustedBinder

#guard reachedProbe (oneHop "count") 1
#guard reachedProbe (twoHop "count") 2
#guard reachedProbe threeHop 3
#guard reachedProbe memberPath 2
#guard reachedProbe (twoHop "first") 2
#guard reachedProbe (twoHop "last") 2
#guard reachedProbe (twoHop "take" [.num 2]) 2

def literalCount : Expr := callF "count" [.num 1]
#guard valueIs (runResult literalCount) (.atom 1)
#guard reachedProbe literalCount 0

-- The public row gate runs the independent prefix. Moving the first missing input to row zero removes the probe.
def gatedCount : Expr := .algorithmExpr (alg ["x"] [] [] [literalCount, .param "x"])
#guard reachedProbe gatedCount 0 [[], ["x"]]
#guard !reachedProbe gatedCount 0 [["x"], []]

/-! ## Both sides of an insertion on a real heap -/

def owner : Algorithm := rowAlias "o"

/-- An insertion of one collector at `base`, plan cell 0. -/
def insAt (base : Nat) : Insertion := { base := base, cells := [{ suspension := .collector [7] }], plan := 0 }

def countArgs (a : Nat) : List ResolvedArgumentAlgorithm := [{ need? := some a, algorithm := owner }]

def prodBind (rec : EvalRec) (as : List ResolvedArgumentAlgorithm) (st : EvalState) :
    Except Error BoundSequenceBuiltinArguments × EvalState :=
  (EvalBody.bindSequenceBuiltinArguments rec .countBuiltin ((sequenceBuiltinMetadata? .countBuiltin).getD {}) as
    EvalCtx.empty []).runState st

def planBind (ι : Insertion) (rec : EvalRec) (as : List ResolvedArgumentAlgorithm) (st : EvalState) :
    Except Error BoundSequenceBuiltinArguments × EvalState :=
  (EvalBody.bindSequenceBuiltinArguments rec .countBuiltin ((sequenceBuiltinMetadata? .countBuiltin).getD {})
    (as.map (shiftArgument ι.site)) (shiftCtx ι.site EvalCtx.empty) (shiftValEnv ι.site [])).runState (embed ι st)

/-- The plan side's binder is production's, its binding shifted and its final state embedded. -/
def insertedAt (ι : Insertion) (rec : EvalRec) (as : List ResolvedArgumentAlgorithm) (st : EvalState) : Bool :=
  reprStr (planBind ι rec as st).1 == reprStr (Except.map (shiftBound ι.site) (prodBind rec as st).1) &&
    reprStr (planBind ι rec as st).2 == reprStr (embed ι (prodBind rec as st).2)

def twoHopState : EvalState := finalState (twoHop "count")

-- Production binds the retained slice of the collector from `S`'s cell, two hops down.
#guard match (prodBind (evalFuel 300) (countArgs 5) twoHopState).1 with
  | .ok (.retainedSlice [0, 1, 2] []) => true
  | _ => false
-- An insertion between the collector and the reference cells (base 4), inside the argument slice (base 1) and at the end
-- (base 6): the plan side's walk, fuelled by its larger heap, binds the shifted slice.
#guard match (planBind (insAt 4) (evalFuel 300) (countArgs 5) twoHopState).1 with
  | .ok (.retainedSlice [0, 1, 2] []) => true
  | _ => false
#guard match (planBind (insAt 1) (evalFuel 300) (countArgs 5) twoHopState).1 with
  | .ok (.retainedSlice [0, 2, 3] []) => true
  | _ => false
#guard insertedAt (insAt 4) (evalFuel 300) (countArgs 5) twoHopState
#guard insertedAt (insAt 1) (evalFuel 300) (countArgs 5) twoHopState
#guard insertedAt (insAt 6) (evalFuel 300) (countArgs 5) twoHopState

/-! ## What the born premise excludes -/

/-- An activated level declaring the parameter `x` and the transparent reference `r = x`. -/
def level0 : ScopeCtx := .mk none ["x"] [] [privateProp "r" (rowAlias "x")] [] [] (some 0) none

/-- The caller: an algorithm under that level. The written reference `r` selects `r` structurally. -/
def caller0 : EvalCtx := { callStack := [.mk (some level0) [] [] [] [] none] }

/-- A state whose cell 0 is the reference `r` in `caller0`, with activation 0 binding `x` to `target`. -/
def witness (target : Nat) (more : Array NeedCell) : EvalState :=
  { needs := #[{ suspension := .expression (.resolve "r") caller0 [] }] ++ more,
    lexicalActivations := #[{ values := [], needs := [("x", target)] }] }

def hop0 (s : EvalState) : Except Error (Option Nat) :=
  ((EvalBody.transparentRetainedCell? (evalFuel 50) (.resolve "r") caller0).runState s).1

/-- Cell 0's caller names activation 0, whose snapshot binds `x` to the YOUNGER collector at 1. -/
def climb : EvalState := witness 1 #[{ suspension := .collector [] }]

/-- Activation 0 binds `x` to cell 0 itself. -/
def selfLoop : EvalState := witness 0 #[]

-- Neither state is born.
#guard !bornB climb
#guard !bornB selfLoop
-- Production's hop climbs to cell 1, and the walk binds that collector's slice.
#guard reprStr (hop0 climb) == reprStr (Except.ok (some 1) : Except Error (Option Nat))
#guard !hopsDescendB (evalFuel 50) climb
#guard reprStr ((EvalBody.retainedSliceAt? (evalFuel 50) 0).runState climb).1 ==
  reprStr (Except.ok (some []) : Except Error (Option (List Nat)))
-- Production's hop loops on cell 0: the walk misses at every fuel tried, so it never settles.
#guard reprStr (hop0 selfLoop) == reprStr (Except.ok (some 0) : Except Error (Option Nat))
#guard (List.range 12).all fun n =>
  reprStr ((EvalBody.retainedCellSlice? (evalFuel 50) n 0).runState selfLoop).1 ==
    reprStr (Except.ok none : Except Error (Option (List Nat)))

-- A cycle reaches the limit, including when its ordinary and extended walks happen to agree.
#guard exhaustedBinder (.bindSequenceBuiltinArguments .countBuiltin {} (countArgs 0) EvalCtx.empty []) selfLoop
-- The same heap behind the binder's arity refusal: it never looks at cell 0.
#guard !exhaustedBinder (.bindSequenceBuiltinArguments .countBuiltin {} (countArgs 0 ++ countArgs 0) EvalCtx.empty []) selfLoop

-- The unrestricted counter oracle takes both available hops. One more inspection at cell 1 finds its collector.
open _root_.KatLang.HeapInsertionBinderExitsGuards (counterRec s0) in
example : residual? counterRec s0.needs.size 0 s0 = some (1, { s0 with nextBindingContext := 3 }) ∧
    (EvalBody.retainedCellSlice? counterRec 1 1).runState { s0 with nextBindingContext := 3 } =
      (.ok (some []), { s0 with nextBindingContext := 3 }) := ⟨rfl, rfl⟩

/-! ## The empty heap: born and fuel-stable, never settled

`EvalState.empty` holds no cell, so every cell is born and production's probe is fuel-stable for every extra fuel.
No walk settles within its bound: seeing that an address is absent takes one inspection and the heap's size offers
none. `ProbeFuel` is the theorem's scope; `ProbeSettles` is the stronger claim that holds from a live cell. -/

example : CellsBorn EvalState.empty ∧
    (∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded .countBuiltin (countArgs 0) k EvalState.empty) ∧
    ¬ HeapInsertionBinderExits.ProbeSettles evalUnbounded .countBuiltin (countArgs 0) EvalState.empty := by
  refine ⟨cellsBorn_empty, fun k => probeFuel_evalUnbounded cellsBorn_empty _ _ k, fun h => ?_⟩
  obtain ⟨n, hn, hs⟩ := h _ [] 0 rfl rfl rfl
  have h0 : n = 0 := Nat.le_zero.mp hn
  subst h0
  exact not_settles_zero hs

-- The compiled walk from the absent address 0 of the empty heap misses at every fuel tried, in the empty state.
#guard (List.range 6).all fun n =>
  reprStr ((EvalBody.retainedCellSlice? (evalFuel 50) n 0).runState EvalState.empty) ==
    reprStr ((Except.ok none : Except Error (Option (List Nat))), EvalState.empty)

-- A live cell of a born heap settles within the bound: the two-hop heap's outer reference cell, in three inspections.
#guard (residual? (evalFuel 300) 3 5 twoHopState).isNone && (residual? (evalFuel 300) 2 5 twoHopState).isSome

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionProbeSettles.hop_descends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.hop_descends

/-- info: 'KatLang.HeapInsertionProbeSettles.walk_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.walk_settles

/-- info: 'KatLang.HeapInsertionProbeSettles.settles_of_born_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.settles_of_born_live

/-- info: 'KatLang.HeapInsertionProbeSettles.probeFuel_of_born' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.probeFuel_of_born

/-- info: 'KatLang.HeapInsertionProbeSettles.recStatic_evalUnbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.recStatic_evalUnbounded

/-- info: 'KatLang.HeapInsertionProbeSettles.bind_bodyInsertedAt_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.bind_bodyInsertedAt_production

/-- info: 'KatLang.HeapInsertionProbeSettles.public_entry_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.public_entry_settles

/-- info: 'KatLang.HeapInsertionProbeSettles.retained_exit_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.retained_exit_settles

/-- info: 'KatLang.HeapInsertionProbeSettles.fuelStable_at_residual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionProbeSettles.fuelStable_at_residual

end KatLang.HeapInsertionProbeSettlesGuards
