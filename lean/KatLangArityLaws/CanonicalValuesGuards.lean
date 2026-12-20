import KatLangArityLaws.CanonicalValuesProduction
import CoreTests.Common

open KatLang KatLang.CanonicalValues

/-!
# Q-50 (VAL-03) guards: the canonical-value invariant

Two kinds of evidence, complementing (never replacing) the universal theorems of
`CanonicalValues*.lean`:

* **Necessity counterexamples** (kernel theorems, `cbv`). A one-item sequence
  `Result.sequenceValue [7]` is a TERM of the model (`orphan`, not canonical). The production
  evaluator returns it unchanged when it is INJECTED: as the Ready payload of an entry state
  (`injected_state_demand`), as a completed cell's memoized outcome
  (`injected_memo_demand`), or as a value of the entry environment
  (`injected_environment_read`). So the unconditional statement "every successful production
  demand returns a canonical value" is FALSE for arbitrary entry states and environments
  (`demand_contract_needs_cinv`, `eval_contract_needs_canonical_environment`): the premises
  `CInv` and `CallPreC` of `production_canonical` are needed, and the public entry discharges
  them (`cinv_empty`, the empty environment).
* **Production guards** (`#guard`, executed). The public entry `runResult` reaches the
  kernel-opaque layout of `reprStr` in its validation prefix, so whole public runs are evidence
  by execution: each program below returns the expected value, the value passes `orphanFreeResult`
  and the FINAL STATE passes `cinvOk`, the clause-by-clause executable reading of `CInv`.

The programs are host-built trees of the shapes the Q-50 decision names: a capture of a variable
number of items (`CaptureItems(items) = (items*)`), a collecting parameter (`Gather(*items) =
items`), a one-row table held as a capture and as a list, and a failing list element
that prevents selection. The canonical surface programs are three cases of
`conformance/features/sequence-construction.json` (`captured-supply-of-one-item-is-that-item`,
`collecting-parameter-receives-a-list-at-every-length`,
`one-row-capture-is-the-row-and-a-list-keeps-it`), whose generated Lean guards are in
`LanguageSpecCases.lean`.
-/

namespace KatLang.CanonicalValuesGuards

/-! ## Necessity of the premises (kernel theorems) -/

/-- A one-item sequence: a term of the model, not a canonical value. -/
def orphan : Result := Result.sequenceValue [Result.atom 7]

theorem orphan_not_canonical : ¬ canon orphan := fun h => canon_seq_length h rfl

example : orphanFreeResult orphan = false := by decide

/-- An entry state whose one cell is Ready with a one-item sequence. -/
def injectedState : EvalState := { needs := #[{ suspension := .ready (orphan, 1) }] }

/-- An entry state whose one cell COMPLETED with a one-item sequence (a memoized outcome). -/
def injectedMemo : EvalState :=
  { needs := #[{ suspension := .collector [], state := .completed (.ok (orphan, 1)) }] }

theorem injectedState_not_cinv : ¬ CInv injectedState := fun h =>
  orphan_not_canonical (h.cells 0 { suspension := .ready (orphan, 1) } rfl).susp.1

theorem injectedMemo_not_cinv : ¬ CInv injectedMemo := fun h =>
  orphan_not_canonical
    (h.cells 0 { suspension := .collector [], state := .completed (.ok (orphan, 1)) } rfl).state.1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The production VALUE demand returns an injected Ready payload unchanged. -/
theorem injected_state_demand :
    ((demandNeedRecursive 0).runState injectedState).1 = .ok (orphan, 1) := by
  cbv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The production VALUE demand returns an injected memoized outcome unchanged. -/
theorem injected_memo_demand :
    ((demandNeedRecursive 0).runState injectedMemo).1 = .ok (orphan, 1) := by
  cbv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The production evaluator returns a value of an injected environment unchanged — from the
    EMPTY state, which satisfies `CInv`. -/
theorem injected_environment_read :
    ((evalCounted (.param "x") { callStack := [preludeAlg] } [("x", orphan)]).runState EvalState.empty).1
      = .ok (orphan, 1) := by
  cbv

/-- **The state premise is needed**: without `CInv` of the entry state, a successful production
    demand is not always canonical. -/
theorem demand_contract_needs_cinv :
    ¬ ∀ (s : EvalState) (a : Nat) (r : CountedResult),
        ((demandNeedRecursive a).runState s).1 = .ok r → canon r :=
  fun h => orphan_not_canonical (h injectedState 0 (orphan, 1) injected_state_demand).1

/-- **The input premise is needed**: from a `CInv` state — the empty one — an evaluation over a
    non-canonical environment is not always canonical. -/
theorem eval_contract_needs_canonical_environment :
    ¬ ∀ (e : Expr) (ctx : EvalCtx) (env : ValEnv) (r : CountedResult),
        ((evalCounted e ctx env).runState EvalState.empty).1 = .ok r → canon r :=
  fun h => orphan_not_canonical
    (h (.param "x") { callStack := [preludeAlg] } [("x", orphan)] (orphan, 1) injected_environment_read).1

/-- Under its premises the same demand is canonical (`demandNeed_canonical`), so the injected
    state is exactly what the premise excludes. -/
example (s : EvalState) (hs : CInv s) (a : Nat) (r : CountedResult)
    (h : ((demandNeedRecursive a).runState s).1 = .ok r) : canon r :=
  (demandNeed_canonical a s hs).2 r h

/-! ## The executable reading of `CInv` -/

def envOk (env : ValEnv) : Bool := env.all fun p => orphanFreeResult p.2

/-- `CellC`: the values a cell's suspension and completed outcome hold. -/
def cellOk (c : NeedCell) : Bool :=
  (match c.suspension with
    | .expression _ _ values => envOk values
    | .collector _ | .viewTarget _ => true
    | .ready v => orphanFreeResult v.1
    | .applied _ _ _ values _ => envOk values) &&
  (match c.state with
    | .completed (.ok v) => orphanFreeResult v.1
    | _ => true)

/-- `CInv`: every cell, every saved activation and every property-cache entry. -/
def cinvOk (s : EvalState) : Bool :=
  s.needs.toList.all cellOk &&
  s.lexicalActivations.toList.all (fun act => envOk act.values) &&
  s.zeroArgPropertyCache.all (fun p => orphanFreeResult p.2.1)

-- The reading rejects the injected states.
#guard !cinvOk injectedState
#guard !cinvOk injectedMemo
#guard cinvOk EvalState.empty

/-! ## Whole public runs (executed) -/

def call (f : Ident) (args : List Expr) : Expr := .call (.resolve f) args

/-- `CaptureItems(items) = (items*)`, `Gather(*items) = items`,
    `Row = ('Ada', 10)`, `Captured = ([Row]*)`, `Rows = [Row]`. -/
def decls : List PropDef :=
  [privateProp "CaptureItems" (alg ["items"] [] [] [.capture [.sequenceSpread (.param "items")]]),
   privateProp "Gather"
     (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"]),
   privateProp "Row" (alg [] [] [] [.capture [.stringLiteral "Ada", .num 10]]),
   privateProp "Captured" (alg [] [] [] [.capture [.sequenceSpread (.listLiteral [.resolve "Row"])]]),
   privateProp "Rows" (alg [] [] [] [.listLiteral [.resolve "Row"]])]

def program (rows : List Expr) : Expr := .algorithmExpr (Algorithm.mk none [] [] decls rows)

/-- The run returns `v`; `v` is orphan-free; the final state passes `cinvOk`. -/
def returns (rows : List Expr) (v : Result) : Bool :=
  match runResultWithState (program rows) with
  | .ok (r, s) => r == v && orphanFreeResult r && cinvOk s
  | _ => false

def seven : Result := .atom 7
def eight : Result := .atom 8
def row : Result := .sequenceValue [.str "Ada", .atom 10]

-- A capture of zero, one and several items: `()`, the item itself, one sequence.
#guard returns [call "CaptureItems" [.listLiteral []]] (.sequenceValue [])
#guard returns [call "CaptureItems" [.listLiteral [.num 7]]] seven
#guard returns [call "CaptureItems" [.listLiteral [.num 7, .num 8]]] (.sequenceValue [seven, eight])
-- A captured one-element list: the list keeps its boundary, the capture does not add one.
#guard returns [call "CaptureItems" [.listLiteral [.listLiteral [.num 7]]]] (.listValue [seven])
-- The rule applies inside a list: the captured element is unwrapped, the list element stays a list.
#guard returns [.listLiteral [call "CaptureItems" [.listLiteral [.num 7]], .listLiteral [.num 7]]]
  (.listValue [seven, .listValue [seven]])

-- A collecting parameter always receives a list: zero, one, several, and one tuple as ONE item.
#guard returns [call "Gather" []] (.listValue [])
#guard returns [call "Gather" [.num 7]] (.listValue [seven])
#guard returns [call "Gather" [.num 7, .num 8]] (.listValue [seven, eight])
#guard returns [call "Gather" [.capture [.num 7, .num 8]]] (.listValue [.sequenceValue [seven, eight]])

-- An observation INSIDE a program: the capture of a one-row table is the row, so position 0 is
-- its first field; the list of one row keeps the row whole.
#guard returns [.index (.resolve "Captured") [.num 0]] (.str "Ada")
#guard returns [.index (.resolve "Rows") [.num 0]] row
#guard returns [.resolve "Captured"] row
#guard returns [.resolve "Rows"] (.listValue [row])

-- The suffix fails before a selection can return the first item.
#guard match runResult (program [.index (.listLiteral [.num 7, .binary .div (.num 1) (.num 0)]) [.num 0]]) with
  | .error e => KatLangTests.innermostIsDivByZero e
  | _ => false


/-! ## The contracts, read out

`canon` is resolved by type, so these readings pin what each contract says in terms of
`Result.normalize` only (each is `Iff.rfl`): no value-bearing position is silently trivial. -/

section Readings
variable (e : Expr) (ctx : EvalCtx) (env : ValEnv) (a : Nat) (alg : Algorithm)

/-- An evaluation's input contract: every value of the environment is canonical. -/
example : CallPreC (.evalCounted e ctx env) ↔ ∀ p ∈ env, True ∧ p.2.normalize = p.2 := Iff.rfl

/-- A counted result: its value is canonical (the count holds no value). -/
example (r : CountedResult) : CallPostC (.evalCounted e ctx env) r ↔ r.1.normalize = r.1 ∧ True := Iff.rfl

/-- A VALUE demand takes no value and returns a canonical one. -/
example : CallPreC (.demandNeedRecursive a) ↔ True := Iff.rfl
example (r : CountedResult) : CallPostC (.demandNeedRecursive a) r ↔ r.1.normalize = r.1 ∧ True := Iff.rfl

/-- The run value. -/
example (r : Result) : CallPostC (.evalRunValue e ctx env) r ↔ r.normalize = r := Iff.rfl

/-- A row supply: every slot. -/
example (rs : List Result) :
    CallPostC (.evalAlgOutputSlots alg ctx env) rs ↔ ∀ r ∈ rs, r.normalize = r := Iff.rfl

/-- A `while` round's verdict: every slot of the next state, when there is one. -/
example (o : Option (List Result)) :
    CallPostC (.whileVerdictSlots alg ctx env) o ↔ ∀ rs, o = some rs → ∀ r ∈ rs, r.normalize = r := Iff.rfl

/-- A prepared output: the counted value and every written slot. -/
example (p : PreparedAlgorithmOutput) :
    CallPostC (.evalAlgOutputPreparedCore alg ctx env) p ↔
      (p.counted.1.normalize = p.counted.1 ∧ True) ∧ ∀ r ∈ p.outputSlots, r.normalize = r := Iff.rfl

/-- A computed spread's items. -/
example (items : List Result) :
    CallPostC (.evalSupplySpread e ctx env) (.items items) ↔ ∀ r ∈ items, r.normalize = r := Iff.rfl

/-- The state invariant at a Ready cell and at a completed cell. -/
example (v : CountedResult) : CellC { suspension := .ready v } ↔ (v.1.normalize = v.1 ∧ True) ∧ True :=
  ⟨fun h => ⟨h.susp, h.state⟩, fun h => ⟨h.1, h.2⟩⟩
example (v : CountedResult) :
    CellC { suspension := .collector [], state := .completed (.ok v) } ↔ True ∧ (v.1.normalize = v.1 ∧ True) :=
  ⟨fun h => ⟨h.susp, h.state⟩, fun h => ⟨h.1, h.2⟩⟩

end Readings

end KatLang.CanonicalValuesGuards
