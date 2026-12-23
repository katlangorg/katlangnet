import KatLangArityLaws.HeapInsertionBinderExits

open KatLang KatLang.HeapInsertion
open KatLang.PlanAlgorithmBridge (Simulates)
open KatLang.PlanConservativity (Keeps)

/-!
# Guards: the binder's exits under the heap insertion (ledger E-18.11, E-33)

`HeapInsertionBinderExits.lean` proves the binder `EvalBody.bindSequenceBuiltinArguments` simulates itself
under the insertion on every exit (`sim_body_exact`, `sim_body`, `bind_bodyInsertedAt`), from the states where the
retained-collector probe is fuel-stable (`FuelStable`). These guards cover three things:

* **The fuel witness.** A kernel proof that the fuel premise cannot be dropped. Its pieces:
  * The answer oracle is a COUNTER ORACLE, `counterRec`. Its lexical lookup advances the run's binding-context
    counter, which `embed` keeps. The first answer is the row `x` (cell 0); every later answer is the row `y`
    (cell 1).
  * The production heap is the suspended reference `r` at cell 0 and the collector over `[]` at cell 1. One cell
    is inserted at base 2, with plan cell 0.
  * Production's probe of cell 0, fuelled by its heap's size 2, hops 0 → 0 → 1 and runs out of fuel, so it
    misses. The collection demand then fails with `badArity`.
  * The plan side's probe, fuelled by 3, reaches the collector, so the binder binds the retained slice `[]`.
  * Marking a demand by giving its item a written source makes just that demand incomplete. Mark the collection for
    `count` and only production is incomplete. Mark the control for `take` and only the plan side is incomplete.
  * The answer oracle meets both premises `BodyInsertedAt` makes of the recursive answers. Even so, the binder's
    fragment over every state of `P` FAILS (`not_bodyInsertedAt`), while production's walk is NOT fuel-stable at
    that state (`not_fuelStable`, `not_probeFuel`). The proved fragment's selection excludes this witness.
* **A settled walk.** With an oracle that always answers `y`, the walk settles within the heap (`settles_y`). It is
  then fuel-stable (`fuelStable_y`), and both sides bind the slice. A `take` using production's recursive evaluator
  traverses a member path provided by an `open` and shifts a nonempty slice across the insertion. With a constant
  lookup to `x`, the self-loop misses at every fuel and never satisfies `Settles`.
* **Every other exit**, run on both sides. The argument view is bound or refused. The ordinary preparation shifts
  its items. A missing value is refused with and without an established error. The arity refusal fires. An
  incomplete collection demand or an incomplete probe hop is incomplete on BOTH sides. A failed probe hop misses,
  and the binder continues.

The guard runs compare values and final states by their printed form. `embed` is applied to production's final
state.
-/

namespace KatLang.HeapInsertionBinderExitsGuards

open KatLang.HeapInsertionBinderExits

/-- A transparent reference to the parameter row `x`. It has no parent, so a captured parameter read through it is
    the context's own. -/
def rowAlias (x : Ident) : Algorithm := .alias none [] [] (.param x) none true

def owner : Algorithm := rowAlias "o"

/-- The suspended reference's caller: rows `x` and `y` hold cells 0 and 1. -/
def caller : EvalCtx := { callStack := [owner], needEnv := [("x", 0), ("y", 1)] }

/-- THE COUNTER ORACLE: the lexical lookup advances the binding-context counter and answers the row `x` on its first
    call of the run (the counter's initial value 1), `y` afterwards. A demand for an item with a written source
    runs out of fuel. All remaining requests fail with `badArity`. -/
def counterRec : EvalRec := fun c =>
  match c with
  | .lookupLexicalValueProperty _ _ _ => do
      let s ← get
      set { s with nextBindingContext := s.nextBindingContext + 1 }
      pure (AliasTerminal.runtime (rowAlias (if s.nextBindingContext = 1 then "x" else "y")) false)
  | .demandSequenceBuiltinCallItemValue item _ =>
      if item.source?.isSome then ⟨fun s => (.incomplete, s)⟩ else EvalM.error .badArity
  | _ => EvalM.error .badArity

/-- The production heap: a suspended reference at 0, a collector over `[]` at 1. -/
def s0 : EvalState :=
  { needs := #[{ suspension := .expression (.resolve "r") caller [] }, { suspension := .collector [] }] }

def ins : Insertion := { base := 2, cells := [{ suspension := .collector [7] }], plan := 0 }

/-- `count`'s collection argument is cell 0. -/
def args : List ResolvedArgumentAlgorithm := [{ need := 0 }]

def call : EvalCall := .bindSequenceBuiltinArguments .countBuiltin {} args EvalCtx.empty

/-- The domain of the witness: the insertion site is within the heap. -/
def Big (s : EvalState) : Prop := 2 ≤ s.needs.size

/-! ## The fuel witness (kernel) -/

theorem prod_outcome : ((evalStep counterRec call).runState s0).1 = .error .badArity := by rfl

theorem plan_outcome : ((evalStep counterRec (shiftCall ins.site call)).runState (embed ins s0)).1 =
    .ok (BoundSequenceBuiltinArguments.retainedSlice [] [] : BoundSequenceBuiltinArguments) := by rfl

/-- Production's walk from cell 0 answers differently with one more fuel. -/
theorem not_fuelStable : ¬ FuelStable counterRec 1 0 s0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have e₁ : ((EvalBody.retainedCellSlice? counterRec (s0.needs.size + 1) 0).runState s0).1 = .ok (some []) := by rfl
  have e₂ : ((EvalBody.retainedCellSlice? counterRec s0.needs.size 0).runState s0).1 = .ok none := by rfl
  rw [e₁, e₂] at h1
  nomatch h1

theorem not_probeFuel : ¬ ProbeFuel counterRec .countBuiltin args 1 s0 :=
  fun h => not_fuelStable (h _ [] 0 rfl rfl rfl)

/-- The counter oracle keeps the domain: it writes no cell. -/
theorem counter_keeps (c : EvalCall) : Keeps Big (counterRec c) := by
  intro s hs _
  cases c
  case lookupLexicalValueProperty a name ctx => exact hs
  case demandSequenceBuiltinCallItemValue item ctx =>
    simp only [counterRec]
    split <;> exact hs
  all_goals exact hs

/-- The counter oracle meets `BodyInserted`'s premise on its own answers: a lookup's answer is unshifted
    (`shiftRet`), and `embed` keeps the counter. -/
theorem counter_simulates (c : EvalCall) :
    Simulates Big (embed ins) (fun o₁ o₂ => o₂ = EvalOutcome.map (shiftRet ins.site c) o₁)
      (counterRec (shiftCall ins.site c)) (counterRec c) := by
  cases c
  case lookupLexicalValueProperty a name ctx =>
    intro s _
    exact ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨rfl, rfl⟩⟩
  case demandSequenceBuiltinCallItemValue item ctx =>
    cases hsrc : item.source?.isSome with
    | true =>
      intro s _
      rw [show counterRec (.demandSequenceBuiltinCallItemValue item ctx) = ⟨fun s => (.incomplete, s)⟩ by simp [counterRec, hsrc],
        show counterRec (shiftCall ins.site (.demandSequenceBuiltinCallItemValue item ctx)) = ⟨fun s => (.incomplete, s)⟩ by
          simp [counterRec, shiftCall, shiftItem, hsrc]]
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
    | false =>
      rw [show counterRec (.demandSequenceBuiltinCallItemValue item ctx) = EvalM.error .badArity by simp [counterRec, hsrc],
        show counterRec (shiftCall ins.site (.demandSequenceBuiltinCallItemValue item ctx)) = EvalM.error .badArity by
          simp [counterRec, shiftCall, shiftItem, hsrc]]
      exact (sim_error ins _ .badArity).1
  all_goals exact (sim_error ins _ .badArity).1

/-- **THE FUEL PREMISE CANNOT BE DROPPED.** The binder's fragment of `BodyInserted`, over every state of the domain,
    fails at `count`'s call. -/
theorem not_bodyInsertedAt : ¬ HeapInsertionAllocation.BodyInsertedAt (fun _ => True) Big 2 1 0 call
    (fun _ _ => True) := by
  intro h
  have hrun := (h ins rfl rfl rfl counterRec counterRec (fun c _ => counter_keeps c) (fun c _ => counter_simulates c)
    s0 ⟨show 2 ≤ s0.needs.size by decide, trivial⟩).2 (by rw [prod_outcome]; nofun)
  have e := hrun.1
  rw [prod_outcome, plan_outcome] at e
  nomatch e

/-- Mark the collection's demand. Only the shorter probe misses and reaches it. -/
theorem only_production_incomplete :
    let marked : List ResolvedArgumentAlgorithm := [{ need := 0, source? := some (.resolve "r") }]
    let c := EvalCall.bindSequenceBuiltinArguments .countBuiltin {} marked EvalCtx.empty
    ((evalStep counterRec c).runState s0).1 = .incomplete ∧
      ((evalStep counterRec (shiftCall ins.site c)).runState (embed ins s0)).1 =
        .ok (BoundSequenceBuiltinArguments.retainedSlice [] []) := by
  exact ⟨rfl, rfl⟩

/-- Mark `take`'s control. Only the longer probe finds the slice and reaches that demand. -/
theorem only_plan_incomplete :
    let supplied : List ResolvedArgumentAlgorithm := args ++ [{ need := 0, source? := some (.num 1) }]
    let c := EvalCall.bindSequenceBuiltinArguments .takeBuiltin ((sequenceBuiltinMetadata? .takeBuiltin).getD {})
      supplied EvalCtx.empty
    ((evalStep counterRec c).runState s0).1 = .error .badArity ∧
      ((evalStep counterRec (shiftCall ins.site c)).runState (embed ins s0)).1 = .incomplete := by
  exact ⟨rfl, rfl⟩

/-! ## A settled walk (kernel) -/

/-- An oracle that always answers the same row and changes nothing. -/
def rowRec (name : Ident) : EvalRec := fun c =>
  match c with
  | .lookupLexicalValueProperty _ _ _ => pure (AliasTerminal.runtime (rowAlias name) false)
  | _ => EvalM.error .badArity

abbrev yRec := rowRec "y"

/-- A constant lookup to `x` revisits cell 0. No finite walk settles there. -/
theorem constant_cycle_never_settles : ∀ n, ¬ Settles (rowRec "x") n 0 s0 := by
  intro n
  induction n with
  | zero => intro h; cases h
  | succ n ih =>
    intro h
    cases h with
    | absent hm => cases hm
    | stops hm hstop => cases hm; exact hstop _ _ _ rfl
    | ends hm hsrc hrun hno =>
      cases hm
      cases hsrc
      cases hrun
      exact hno 0 rfl
    | hop hm hsrc hrun htail =>
      cases hm
      cases hsrc
      cases hrun
      exact ih htail

/-- Every finite traversal of that cycle misses and leaves the state intact. -/
theorem constant_cycle_misses (n : Nat) :
    (EvalBody.retainedCellSlice? (rowRec "x") n 0).runState s0 = (.ok none, s0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem settles_y : Settles yRec 2 0 s0 :=
  .hop (c := { suspension := .expression (.resolve "r") caller [] }) rfl rfl (t := s0) rfl
    (.stops (c := { suspension := .collector [] }) rfl (fun _ _ _ h => nomatch h))

theorem fuelStable_y : FuelStable yRec 1 0 s0 := fuelStable_of_settles settles_y (by decide) 1

/-! ## Both sides on concrete runs -/

def prodBind (rec : EvalRec) (b : Builtin) (as : List ResolvedArgumentAlgorithm) (st : EvalState) :
    EvalOutcome BoundSequenceBuiltinArguments × EvalState :=
  (EvalBody.bindSequenceBuiltinArguments rec b ((sequenceBuiltinMetadata? b).getD {}) as EvalCtx.empty).runState st

def planBind (rec : EvalRec) (b : Builtin) (as : List ResolvedArgumentAlgorithm) (st : EvalState) :
    EvalOutcome BoundSequenceBuiltinArguments × EvalState :=
  (EvalBody.bindSequenceBuiltinArguments rec b ((sequenceBuiltinMetadata? b).getD {})
    (as.map (shiftArgument ins.site)) (shiftCtx ins.site EvalCtx.empty)).runState
      (embed ins st)

/-- The plan-side run with the plan side's oracle `recp` is production's run with `reco`: its binding shifted, its
    final state embedded. -/
def insertedBind (recp reco : EvalRec) (b : Builtin) (as : List ResolvedArgumentAlgorithm) (st : EvalState) : Bool :=
  reprStr (planBind recp b as st).1 == reprStr (EvalOutcome.map (shiftBound ins.site) (prodBind reco b as st).1) &&
    reprStr (planBind recp b as st).2 == reprStr (embed ins (prodBind reco b as st).2)

-- The witness: production misses and fails, the plan side binds the slice; the walk with one more fuel hits.
#guard reprStr (prodBind counterRec .countBuiltin args s0).1 == reprStr (EvalOutcome.error Error.badArity : EvalOutcome BoundSequenceBuiltinArguments)
#guard reprStr (planBind counterRec .countBuiltin args s0).1 ==
  reprStr (EvalOutcome.ok (.retainedSlice [] []) : EvalOutcome BoundSequenceBuiltinArguments)
#guard !insertedBind counterRec counterRec .countBuiltin args s0
#guard reprStr ((EvalBody.retainedSliceAt? counterRec 0).runState s0).1 == reprStr (EvalOutcome.ok none : EvalOutcome (Option (List Nat)))
#guard reprStr ((retainedSliceWith counterRec 1 0).runState s0).1 == reprStr (EvalOutcome.ok (some []) : EvalOutcome (Option (List Nat)))

-- The settled walk: both sides bind the retained slice, for every probing builtin without a control.
#guard reprStr (prodBind yRec .countBuiltin args s0).1 ==
  reprStr (EvalOutcome.ok (.retainedSlice [] []) : EvalOutcome BoundSequenceBuiltinArguments)
#guard insertedBind yRec yRec .countBuiltin args s0
#guard insertedBind yRec yRec .firstBuiltin args s0
#guard insertedBind yRec yRec .lastBuiltin args s0
-- A builtin that does not probe demands the collection (refused by this oracle) on both sides.
#guard reprStr (prodBind yRec .distinctBuiltin args s0).1 == reprStr (EvalOutcome.error Error.badArity : EvalOutcome BoundSequenceBuiltinArguments)
#guard insertedBind yRec yRec .distinctBuiltin args s0

/-- A name-headed member path through an inline open. The selected `Box.A` aliases row `y`, which
    names collector 3. Its slice straddles the insertion and repeats cell 2. Cell 5 is the control. -/
private def pathHeap : EvalState :=
  let box := alg [] [] [publicProp "A" (rowAlias "y")] []
  let provider := alg [] [] [publicProp "Box" box] []
  let site := alg [] [.algorithmExpr provider] [] []
  let ctx : EvalCtx := { callStack := [site], needEnv := [("y", 3)] }
  { needs := #[{ suspension := .ready (.atom 10, 1) }, { suspension := .ready (.atom 0, 1) },
      { suspension := .ready (.atom 20, 1) }, { suspension := .collector [0, 2, 2] },
      { suspension := .expression (.dotCall (.resolve "Box") "A" none) ctx [] },
      { suspension := .ready (.atom 1, 1) }] }

private def pathArgs : List ResolvedArgumentAlgorithm :=
  [{ need := 4 }, { need := 5 }]

#guard match (prodBind (evalFuel 40) .takeBuiltin pathArgs pathHeap).1 with
  | .ok (.retainedSlice [0, 2, 2] [.wholeNumber 1]) => true
  | _ => false
#guard match (planBind (evalFuel 40) .takeBuiltin pathArgs pathHeap).1 with
  | .ok (.retainedSlice [0, 3, 3] [.wholeNumber 1]) => true
  | _ => false
#guard insertedBind (evalFuel 40) (evalFuel 40) .takeBuiltin pathArgs pathHeap

/-- An oracle whose collection demand answers the value `v` and the established error `e`; every other request is
    refused. Its plan-side twin answers the shifted value. -/
def valueRec (v : Option Result) (e : Option Error) : EvalRec := fun c =>
  match c with
  | .demandSequenceBuiltinCallItemValue item _ => pure { item with value? := v, error? := e }
  | _ => EvalM.error .badArity

def valueRecP (v : Option Result) (e : Option Error) : EvalRec := valueRec (v.map (shiftResult ins.site)) e

/-- The witness heap with one more cell, a Ready value: the probe passes over it. -/
def s1 : EvalState := { s0 with needs := s0.needs.push { suspension := .ready (.atom 0, 1) } }

/-- A collection argument that the probe misses: the Ready cell 2, above the insertion base. -/
def args1 : List ResolvedArgumentAlgorithm := [{ need := 2 }]

def valueCase (v : Option Result) (e : Option Error) (b : Builtin) (as : List ResolvedArgumentAlgorithm) : Bool :=
  insertedBind (valueRecP v e) (valueRec v e) b as s1

-- The argument view: `count` binds it (cell 5 becomes 6); `distinct` refuses it.
#guard reprStr (planBind (valueRecP (some (.argView 5)) none) .countBuiltin args1 s1).1 ==
  reprStr (EvalOutcome.ok (.argumentView 6) : EvalOutcome BoundSequenceBuiltinArguments)
#guard valueCase (some (.argView 5)) none .countBuiltin args1
#guard match (prodBind (valueRec (some (.argView 5)) none) .distinctBuiltin args1 s1).1 with
  | .error (.typeMismatch msg) => msg == argumentViewUnsupportedMessage (builtinDisplayName .distinctBuiltin)
  | _ => false
#guard valueCase (some (.argView 5)) none .distinctBuiltin args1
-- The ordinary preparation: the call reference 3 becomes 4.
#guard reprStr (planBind (valueRecP (some (.sequenceValue [.atom 1, .callRef 3])) none) .countBuiltin args1 s1).1 ==
  reprStr (EvalOutcome.ok (.ordinary { items := [.atom 1, .callRef 4] } []) : EvalOutcome BoundSequenceBuiltinArguments)
#guard valueCase (some (.sequenceValue [.atom 1, .callRef 3])) none .countBuiltin args1
#guard valueCase (some (.sequenceValue [.atom 1, .callRef 3])) none .distinctBuiltin args1
-- A missing value: the established error, else the binder's own refusal.
#guard match (prodBind (valueRec none (some (.unknownName "q"))) .countBuiltin args1 s1).1 with
  | .error (.unknownName "q") => true
  | _ => false
#guard match (prodBind (valueRec none none) .countBuiltin args1 s1).1 with
  | .error .badArity => true
  | _ => false
#guard valueCase none (some (.unknownName "q")) .countBuiltin args1
#guard valueCase none none .countBuiltin args1
-- The arity refusal.
#guard reprStr (prodBind (valueRec (some (.atom 4)) none) .countBuiltin (args1 ++ args1) s1).1 ==
  reprStr (EvalOutcome.error (Error.arityMismatch 1 2) : EvalOutcome BoundSequenceBuiltinArguments)
#guard valueCase (some (.atom 4)) none .countBuiltin (args1 ++ args1)

/-- An oracle whose every request is incomplete and keeps the state it was asked in. -/
def fuelRec : EvalRec := fun _ => ⟨fun s => (.incomplete, s)⟩

-- An incomplete collection demand, and an incomplete probe hop (`evalAttempt` keeps it incomplete): incomplete on
-- BOTH sides.
#guard reprStr (prodBind fuelRec .distinctBuiltin args1 s1).1 == reprStr (.incomplete : EvalOutcome BoundSequenceBuiltinArguments)
#guard insertedBind fuelRec fuelRec .distinctBuiltin args1 s1
#guard reprStr (prodBind fuelRec .countBuiltin args s0).1 == reprStr (.incomplete : EvalOutcome BoundSequenceBuiltinArguments)
#guard reprStr (planBind fuelRec .countBuiltin args s0).1 == reprStr (.incomplete : EvalOutcome BoundSequenceBuiltinArguments)

-- A FAILED probe hop (`valueRec` refuses the lookup) misses, and the binder demands the collection.
#guard reprStr (prodBind (valueRec (some (.argView 5)) none) .countBuiltin args s0).1 ==
  reprStr (EvalOutcome.ok (.argumentView 5) : EvalOutcome BoundSequenceBuiltinArguments)
#guard insertedBind (valueRecP (some (.argView 5)) none) (valueRec (some (.argView 5)) none) .countBuiltin args s0

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionBinderExits.sim_body_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionBinderExits.sim_body_exact

/-- info: 'KatLang.HeapInsertionBinderExits.sim_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionBinderExits.sim_body

/-- info: 'KatLang.HeapInsertionBinderExits.bind_bodyInsertedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionBinderExits.bind_bodyInsertedAt

/-- info: 'KatLang.HeapInsertionBinderExits.sim_retainedSliceWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionBinderExits.sim_retainedSliceWith

/-- info: 'KatLang.HeapInsertionBinderExits.fuelStable_of_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionBinderExits.fuelStable_of_settles

/-- info: 'KatLang.HeapInsertionBinderExitsGuards.not_bodyInsertedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionBinderExitsGuards.not_bodyInsertedAt

end KatLang.HeapInsertionBinderExitsGuards
