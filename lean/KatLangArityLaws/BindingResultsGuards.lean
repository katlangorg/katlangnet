import KatLangArityLaws.BindingResults
import KatLangArityLaws.CallbackEvaluationGuards

open KatLang KatLang.CallReferenceGuards KatLang.EvaluatorCore
open KatLang.CallbackEvaluationGuards (Run callF boom pair list trace gives run callees ctx callee failsWith seq)

/-!
# The arity algebra and the production binder: instances and counterexamples (Q-66 item 1)

`BindingResults.lean` proves the correspondence for every ordinary head, supply and entry state. The guards here run
it: they bind with the production binder, read the addresses it RETURNED with the production demand, and compare the
values with ones written out by hand. The algebra's own answer is checked against the same written values. They are
finite evidence, not proofs.

§ 1 and § 2 are CONSTRUCTED: heads and supplies built here, not parsed from source. § 3 runs whole programs, also
constructed as trees, through public evaluation. § 4 instantiates each main theorem with every premise discharged.
§ 5 pins what the principal theorems assume.
-/

namespace KatLang.BindingResultsGuards

open KatLang.BindingResults
open CoreArityAlgebra (Val Pat Supply Env bindArgs)

def a (k : Int) : Val := .atom k
def tuple (xs : List Val) : Val := .seq xs
def lst (xs : List Val) : Val := .list xs
def one (r : Result) : CountedResult := (r, 1)

/-! ## 1. Constructed heads over supplies of values -/

/-- Bind and read the returned environment twice. Both readings and the algebra must give `expected`.
    The guard compares heap traces on reuse. `binding_result_states` proves equality of the states. -/
def binds (ps : List Pat) (xs : Supply) (expected : List (Ident × CountedResult)) (s : EvalState := .empty) : Bool :=
  (bindArgs ps xs).map values == some expected &&
  match (bindReady ps xs).runState s with
  | (.ok (some bound), t) =>
    match (readAll bound).runState t with
    | (.ok got, u) =>
      got == expected && match (readAll bound).runState u with
        | (.ok again, w) => again == expected && trace w == trace u
        | _ => false
    | _ => false
  | _ => false

/-- The algebra binds nothing. The call's binder reports the minimum and the supplied count, the clause's binder a
    non-match, and both leave the supply's cells unread and allocate nothing more. -/
def rejects (ps : List Pat) (xs : Supply) (minimum : Nat) : Bool :=
  let supply := CallbackEvaluation.withReady (xs.map value) .empty
  let unread := fun (t : EvalState) => trace t == xs.map fun _ => "ready"
  (bindArgs ps xs).isNone &&
  (match (bindReady ps xs).runState .empty with
    | (.error (.arityMismatch least count), t) => least == minimum && count == xs.length && unread t
    | _ => false) &&
  match (bindNeedPatterns bindingChannels (head ps) (readyCells xs .empty) true).runState supply with
  | (.ok none, t) => unread t
  | _ => false

def split : List Pat := [.name "a", .collecting "middle", .name "b"]

-- Fixed names only, and the empty head.
#guard binds [.name "x", .name "y"] [a 1, tuple [a 2, a 3]] [("x", one (.atom 1)), ("y", one (pair 2 3))]
#guard binds [] [] []
-- A lone collector: nothing, one value, several.
#guard binds [.collecting "xs"] [] [("xs", one (list []))]
#guard binds [.collecting "xs"] [a 7] [("xs", one (list [.atom 7]))]
#guard binds [.collecting "xs"] [a 1, tuple [a 2, a 3]] [("xs", one (list [.atom 1, pair 2 3]))]
-- The collector first, in the middle and last.
#guard binds [.collecting "xs", .name "b"] [a 1, a 2, a 3] [("xs", one (list [.atom 1, .atom 2])), ("b", one (.atom 3))]
#guard binds split [a 1, a 2, a 3, a 4]
  [("a", one (.atom 1)), ("middle", one (list [.atom 2, .atom 3])), ("b", one (.atom 4))]
#guard binds [.name "a", .collecting "xs"] [a 1, a 2, a 3] [("a", one (.atom 1)), ("xs", one (list [.atom 2, .atom 3]))]
-- The smallest supply: the collector is the empty list.
#guard binds split [a 1, a 4] [("a", one (.atom 1)), ("middle", one (list [])), ("b", one (.atom 4))]
-- A sequence in the middle is ONE collected item.
#guard binds split [a 1, tuple [a 2, a 3], a 4]
  [("a", one (.atom 1)), ("middle", one (list [pair 2 3])), ("b", one (.atom 4))]
-- Exact boundaries: `[5]` is not `5`, `[[5], []]` keeps both inner lists, `()` emits nothing and is still collected.
#guard binds [.name "x", .collecting "xs"] [lst [a 5], lst [a 5], lst [], tuple []]
  [("x", one (list [.atom 5])), ("xs", one (list [list [.atom 5], list [], .sequenceValue []]))]
#guard binds [.name "x"] [tuple []] [("x", (.sequenceValue [], 0))]
-- From a state that already has cells: the supply and the collector follow them.
#guard binds split [a 1, a 4] [("a", one (.atom 1)), ("middle", one (list [])), ("b", one (.atom 4))]
  { EvalState.empty with needs := #[CallbackEvaluation.readyCell (.atom 9, 1)] }
-- A value no run has (one-item sequence): the embedding keeps it as it is, and it is not `5`.
#guard binds [.name "x"] [tuple [a 5]] [("x", one (.sequenceValue [.atom 5]))]

-- Too few and too many. A lone collector rejects nothing.
#guard rejects split [a 1] 2 && rejects split [] 2
#guard rejects [.name "x", .name "y"] [a 1] 2 && rejects [.name "x", .name "y"] [a 1, a 2, a 3] 2
#guard rejects [] [a 1] 0 && rejects [.collecting "xs", .name "b"] [] 1

/-- The returned addresses and the cells, before anything is read and after `middle` alone is read. -/
def addresses (ps : List Pat) (xs : Supply) : Option NeedEnv × List String :=
  match (bindReady ps xs).runState .empty with
  | (.ok bound, t) => (bound, trace t)
  | (_, t) => (none, trace t)
#guard addresses split [a 1, a 2, a 3, a 4] ==
  (some [("a", 0), ("middle", 4), ("b", 3)], ["ready", "ready", "ready", "ready", "collector"])
#guard match (bindReady split [a 1, a 2, a 3, a 4]).runState .empty with
  | (.ok (some bound), t) =>
    let (got, u) := (readNames bound ["middle"]).runState t
    (got matches .ok [(.listValue [.atom 2, .atom 3], 1)]) &&
      trace u == ["ready", "ready: 2", "ready: 3", "ready", "collector: [2, 3]"]
  | _ => false
-- In another order, with a repetition, and a name the head does not bind.
#guard match (bindReady split [a 1, a 2, a 4]).runState .empty with
  | (.ok (some bound), t) =>
    (((readNames bound ["b", "middle", "a", "middle"]).runState t).1 matches
      .ok [(.atom 4, 1), (.listValue [.atom 2], 1), (.atom 1, 1), (.listValue [.atom 2], 1)])
  | _ => false
#guard match (bindReady split [a 1, a 4]).runState .empty with
  | (.ok (some bound), t) => (((readNames bound ["c"]).runState t).1 matches .error (.unknownName "c"))
  | _ => false

/-! ## 2. Constructed supplies that no list of values describes, and the counterexamples -/

/-- The binder over written cells `1 / 0` and over channels that always fail: it still binds, because it asks
    neither. Only reading fails. The algebra has no value for such a cell. -/
def failing : NeedChannels := ⟨fun _ => throw Error.demandCycle, fun _ => throw Error.demandCycle⟩
def divisions : EvalState :=
  { EvalState.empty with needs := #[{ suspension := .expression boom ctx [] }, { suspension := .expression boom ctx [] }] }
#guard ((bindNeedPatterns failing (head split) [0, 1]).runState divisions) matches
  (.ok (some [("a", 0), ("middle", 2), ("b", 1)]), _)
#guard match (bindNeedPatterns bindingChannels (head split) [0, 1]).runState divisions with
  | (.ok (some bound), t) => trace t == ["written", "written", "collector"] &&
      (((readNames bound ["middle"]).runState t).1 matches .ok [(.listValue [], 1)]) &&
      (((readNames bound ["a"]).runState t).1 matches .error .divByZero)
  | _ => false

/-- Address 0 supplies both fixed names and the first middle item. The other middle item is address 1,
    a collector that reads address 0 twice. All uses share the same completion. -/
def shared : EvalState :=
  { EvalState.empty with needs := #[CallbackEvaluation.readyCell (.atom 7, 1), { suspension := .collector [0, 0] }] }
#guard match (bindNeedPatterns bindingChannels (head split) [0, 0, 1, 0]).runState shared with
  | (.ok (some bound), t) =>
    let (got, u) := (readAll bound).runState t
    bound == [("a", 0), ("middle", 2), ("b", 0)] &&
      (got matches .ok [("a", .atom 7, 1), ("middle", .listValue [.atom 7, .listValue [.atom 7, .atom 7]], 1),
        ("b", .atom 7, 1)]) &&
      trace u == ["ready: 7", "collector: [7, 7]", "collector: [7, [7, 7]]"]
  | _ => false

/-- A REPEATED NAME, over two values: what the production binder gives. -/
def twice (v w : Val) : EvalOutcome (Option NeedEnv) × EvalState := (bindReady [.name "x", .name "x"] [v, w]).runState .empty
-- The algebra binds both; production refuses unequal atoms, and leaves one binding for equal ones.
#guard (bindArgs [.name "x", .name "x"] [a 7, a 8]).map values == some [("x", one (.atom 7)), ("x", one (.atom 8))]
#guard match (twice (a 7) (a 8)).1 with
  | .error (.withContext context .badArity) => context == repeatedParameterContext "x"
  | _ => false
#guard (twice (a 7) (a 7)).1 matches .ok (some [("x", 0)])
-- The comparison is of whole values with exact boundaries.
#guard (twice (lst [a 7]) (a 7)).1 matches .error (.withContext _ .badArity)
#guard (twice (lst [tuple [a 1, a 2]]) (lst [tuple [a 1, a 2]])).1 matches .ok (some [("x", 0)])

-- TWO COLLECTORS. The algebra binds nothing, the runtime binder accepts and misallocates (`b` is the raw cell `2`,
-- not a list), and the signature rule refuses such a head before any run.
#guard (bindArgs [.collecting "a", .collecting "b"] [a 0, a 1, a 2]).isNone
#guard match (bindReady [.collecting "a", .collecting "b"] [a 0, a 1, a 2]).runState .empty with
  | (.ok (some bound), t) => (((readAll bound).runState t).1 matches
      .ok [("a", .listValue [.atom 0, .atom 1], 1), ("b", .atom 2, 1)])
  | _ => false
#guard ParameterPattern.signatureViolation? (signature [.collecting "a", .collecting "b"])
  matches some .multipleCollectingAtOneLevel

/-! ## 3. Whole programs -/

/-- `Split(a, *middle, b) = a, middle, b`, `Twin(x, x) = x`, `Inner(x) = Add(x)`, `Lone(*xs) = xs`, `Empty() = 5`,
    `Fails(x) = 1 / 0`. -/
def programs : List (Ident × Algorithm) :=
  callees ++
  [("Split", algWithParameters [{ name := "a" }, { name := "middle", kind := .collecting }, { name := "b" }] [] []
      [.param "a", .param "middle", .param "b"]),
   ("Twin", algWithParameters [{ name := "x" }, { name := "x" }] [] [] [.param "x"]),
   ("Inner", alg ["x"] [] [] [callF "Add" [.param "x"]]),
   ("Lone", algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]),
   ("Empty", alg [] [] [] [.num 5]),
   ("Fails", alg ["x"] [] [] [boom])]
def runs (row : Expr) : EvalOutcome Result := runResult (program programs [row])
def yields (row : Expr) (v : Result) : Bool := valueIs (runs row) v
def failure (row : Expr) : Option Error := match runs row with | .error e => some (innermost e) | _ => none

#guard yields (callF "Split" [.num 1, .num 2, .num 3, .num 4])
  (.sequenceValue [.atom 1, list [.atom 2, .atom 3], .atom 4])
#guard yields (callF "Split" [.num 1, .num 4]) (.sequenceValue [.atom 1, list [], .atom 4])
#guard yields (callF "Split" [.num 1, seq [.num 2, .num 3], .num 4]) (.sequenceValue [.atom 1, list [pair 2 3], .atom 4])
#guard yields (callF "Lone" []) (list []) && yields (callF "Empty" []) (.atom 5)
#guard failure (callF "Split" [.num 1]) matches some (.arityMismatch 2 1)
#guard failure (callF "Empty" [.num 1]) matches some (.arityMismatch 0 1)
-- The rejected count is found first: the failing argument is never evaluated.
#guard failure (callF "Split" [boom]) matches some (.arityMismatch 2 1)
-- The family Sign checks its fixed arity before trying any clause, even with a failing argument.
#guard failure (callF "Sign" [boom, .num 2]) matches some (.arityMismatch 1 2)
-- A failure AFTER a successful binding, one of them an arity mismatch of the body's own call.
#guard failure (callF "Fails" [.num 1]) matches some .divByZero
#guard failure (callF "Inner" [.num 1]) matches some (.arityMismatch 2 1)
-- The repeated name, as a call: unequal values, equal values, and a callable beside a plain value (NEED-04).
#guard failure (callF "Twin" [.num 7, .num 8]) matches some .badArity
#guard yields (callF "Twin" [.num 7, .num 7]) (.atom 7)
#guard failure (callF "Twin" [.resolve "Sq", .num 7]) matches some (.typeMismatch _ none)
#guard failure (callF "Twin" [.num 7, .resolve "Sq"]) matches some (.typeMismatch _ none)
-- Const = 5. The same value agrees after an explicit call, but the callable and 5 conflict in either order.
#guard yields (callF "Twin" [callF "Const" [], .num 5]) (.atom 5)
#guard failure (callF "Twin" [.resolve "Const", .num 5]) matches some (.typeMismatch _ none)
#guard failure (callF "Twin" [.num 5, .resolve "Const"]) matches some (.typeMismatch _ none)

/-! ## 4. Each main theorem at one production instance, with no premise left -/

theorem split_legal : Legal split := ⟨by decide, by decide⟩

/-- The binding result of `Split(1, 2, 3, 4)`, from every entry state. -/
example (s : EvalState) : ∃ bound t u, (bindReady split [a 1, a 2, a 3, a 4]).runState s = (.ok (some bound), t) ∧
    (readAll bound).runState t =
      (.ok [("a", one (.atom 1)), ("middle", one (list [.atom 2, .atom 3])), ("b", one (.atom 4))], u) :=
  (binding_result split_legal [a 1, a 2, a 3, a 4] _ s).mp rfl

/-- ... and no other environment is bound: what production reads determines the algebra's. -/
example (s t u : EvalState) (bound : NeedEnv) (env : Env)
    (h : (bindReady split [a 1, a 4]).runState s = (.ok (some bound), t))
    (hr : (readAll bound).runState t = (.ok (values env), u)) : env = [("a", a 1), ("middle", lst []), ("b", a 4)] :=
  Option.some.inj (((binding_result split_legal [a 1, a 4] env s).mpr ⟨bound, t, u, h, hr⟩).symm.trans rfl)

/-- The empty head, over no arguments and over one. -/
example (s : EvalState) : (bindNeedPatterns bindingChannels (head []) []).runState s = (.ok (some []), s) ∧
    (bindNeedPatterns bindingChannels (head []) [0]).runState s = (.error (.arityMismatch 0 1), s) :=
  ⟨rfl, (binding_rejection bindingChannels (ps := []) ⟨by decide, by decide⟩ [0] [a 1] rfl s).mp rfl⟩

/-- The rejection of `Split(1)` at the evaluator's supplied user call, for every context and state. -/
example (caller : EvalCtx) (env : ValEnv) (s : EvalState) (cell : Nat) :
    (evalNeedUserSupply (.mk none (signature split) [] [] [.param "a"] none) [cell] caller env).runState s =
      (.error (.arityMismatch 2 1), s) :=
  user_call_rejects split_legal rfl [cell] [a 1] rfl rfl caller env s

/-- The same callee as a callback over the values `1, (2, 3), 4`: every premise of `callback_continues` holds. -/
example (caller : EvalCtx) (env : ValEnv) (s : EvalState) :
    ∃ bound t, Related t.needs bound [("a", a 1), ("middle", lst [tuple [a 2, a 3]]), ("b", a 4)] ∧
      bound.map Prod.fst = ["a", "middle", "b"] ∧
      (evalUserCallbackCallCounted (.mk none (signature split) [] [] [.param "a"] none)
          ([a 1, tuple [a 2, a 3], a 4].map value) caller env).runState s =
        match (afterBinding (.mk none (signature split) [] [] [.param "a"] none) bound caller env).runState t with
        | (.error e, u) => (.error e, u)
        | (.ok r, u) => (.ok r, u)
        | (.incomplete, _) => (.incomplete, s) :=
  callback_continues split_legal rfl rfl caller env s

/-- The shared supply of § 2: its cells hold the values `7, 7, [7, 7], 7`, so `binding_related` applies to it. -/
theorem shared_holds : Holds shared.needs [0, 0, 1, 0] [a 7, a 7, lst [a 7, a 7], a 7] := by
  have h0 : Denotes shared.needs 0 (a 7) := .ready (cell := CallbackEvaluation.readyCell (.atom 7, 1)) rfl rfl (.inl rfl)
  have h1 : Denotes shared.needs 1 (lst [a 7, a 7]) :=
    .collector (cell := { suspension := .collector [0, 0] }) [(0, a 7), (0, a 7)] rfl rfl (.inl rfl)
      (by simp) (by simp [h0])
  exact ⟨rfl, by simp [h0, h1]⟩

example : ∃ bound t, (bindNeedPatterns bindingChannels (head split) [0, 0, 1, 0]).runState shared =
    (.ok (some bound), t) ∧ Binds split [0, 0, 1, 0] shared bound t ∧
    Related t.needs bound [("a", a 7), ("middle", lst [a 7, lst [a 7, a 7]]), ("b", a 7)] :=
  binding_related bindingChannels split_legal shared_holds false rfl

/-- The evaluator's read of the parameter `a`, bound to the cell 0 of that heap. -/
example : ∃ t, (evalCounted (.param "a") { callStack := [], needEnv := [("a", 0)] } []).runState shared =
    (.ok (one (.atom 7)), t) ∧ ReadOf 0 (a 7) shared t :=
  parameter_read (v := a 7) rfl rfl (shared_holds.2 (0, a 7) List.mem_cons_self) []

/-- The repeated name, at the values 7 and 8 and from every state. -/
example (s : EvalState) : ((bindReady [.name "x", .name "x"] [a 7, a 8]).runState s).1 =
    .error (.withContext (repeatedParameterContext "x") .badArity) :=
  (repeated_name_counterexample "x" (by intro h; cases h) s).2

/-! ## 5. What the principal theorems assume -/

/-- info: 'KatLang.BindingResults.production_environment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.production_environment
/-- info: 'KatLang.BindingResults.binding_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.binding_related
/-- info: 'KatLang.BindingResults.binding_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.binding_result
/-- info: 'KatLang.BindingResults.binding_result_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.binding_result_states
/-- info: 'KatLang.BindingResults.readNames_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.readNames_related
/-- info: 'KatLang.BindingResults.binding_rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.binding_rejection
/-- info: 'KatLang.BindingResults.user_call_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.user_call_rejects
/-- info: 'KatLang.BindingResults.user_call_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.user_call_continues
/-- info: 'KatLang.BindingResults.callback_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.callback_continues
/-- info: 'KatLang.BindingResults.repeated_name_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.BindingResults.repeated_name_counterexample

end KatLang.BindingResultsGuards
