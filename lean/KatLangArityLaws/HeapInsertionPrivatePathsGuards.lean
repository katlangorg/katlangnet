import KatLangArityLaws.HeapInsertionPrivatePaths
import KatLangArityLaws.PlanAlgorithmBridgeGuards
import KatLangArityLaws.BreakpointReplay
import KatLangArityLaws.AddressInvariantSpecs
import KatLangArityLaws.MaterializerAdmission

open KatLang KatLang.CallPlan KatLang.PlanRouteBridge KatLang.HeapInsertion KatLang.PlanAlgorithmBridge
open KatLang.HeapInsertionPrivatePaths
open KatLang.InvocationRouteGuards (dot algoCall)
open KatLang.PlanConservativityGuards (flight)
open KatLang.PlanRouteBridgeGuards (supplied ctx same receiverParam)
open KatLang.PlanAlgorithmBridgeGuards (frameOk sameOutcome planCalleesOk dotBridgeAt groupedBridgeAt
  paramBridgeAt R callN)
open KatLang.AddressInvariantGuards (invOk)
open KatLang.RecursiveMapWholeRead (matSusp pathValue)

/-!
# Executable comparisons for E-18.11

The guards compare compiled evaluator runs using printed states, as in `PlanAlgorithmBridgeGuards`.
The nested receiver uses explicit expected records. `witnessEntries` observes their allocation
demand and supplied-argument entries. `witnessContracts` checks the receiver read and the tail
independently. `formLocalized` repeats the receiver-read, tail and final comparisons for each of the
four existing checks (dot, grouped, and both over a parameter receiver): the same contextual type error
on both sides, the tail contract, `Frame` at production's final state, and plan cell 10 as the only
differing cell.
`observedPaths` describes a snapshot for the witness and flat control; snapshot recognition supplies
no allocation proof. The history-indexed claims are in
`HeapInsertionPrivatePaths`. The guards also cover raw host-supplied paths, a source/path alias,
the helper on `[999]`, and full-state breakpoint replay. Under option 2 the
public run refuses a program that holds the internal materializer at admission
(`AdmissionViolation.internalMaterializer`): the raw host programs `M([tick()], [k])` and
`F([tick()])` with `F(p) = M(p, p)`, and the `[3]` and `[5]` witnesses as whole programs, are refused
with the exact diagnostic, and their former outcomes are checked through the frozen former run
(`MaterializerAdmission.historicalRunResultM`). The low-level plan and production runs from `ctxM`
bypass admission, so the forged-path discrepancy stays inspectable. Ordinary source (an own
declaration named `M`, the nested comparison and its `.Algorithm(0)` control) and the evaluator's own
numeric paths keep their public results.
-/

namespace KatLang.HeapInsertionPrivatePathsGuards

/-! ## Helpers: the records production's heap holds, and the addresses each component names -/

def lst (xs : List Expr) : Expr := .listLiteral xs
def tick : Expr := .call (.resolve "tick") []
def eqE (a b : Expr) : Expr := .comparison a [{ op := .eq, operand := b }]
/-- `[[tick()]] == [[1]]`: a whole read of a NESTED lazy list (a one-address path). -/
def nestedEq : Expr := eqE (lst [lst [tick]]) (lst [lst [.num 1]])
/-- `[tick()] == [1]`: a whole read of a FLAT lazy list (its path is empty). -/
def flatEq : Expr := eqE (lst [tick]) (lst [.num 1])

/-- Snapshot observation of the three adjacent cells described by `matSusp`. -/
def applications (s : EvalState) : List Nat :=
  (List.range s.needs.size).filter fun i => decide (2 ≤ i) && (match s.needs[i]? with
    | some c => reprStr c.suspension == reprStr (matSusp (i - 2) (i - 1))
    | none => false)

/-- The numbers observed at the path argument of each matching application. -/
def observedPaths (s : EvalState) : List PathCell :=
  (applications s).map fun i =>
    ⟨i - 1, match s.needs[i - 1]? with
      | some c => match c.suspension with
        | .ready (v, _) => materializationPath v
        | _ => []
      | none => []⟩

mutual
  def resultMentions (a : Nat) : Result → Nat
    | .callRef b => if a == b then 1 else 0
    | .argView b => if a == b then 1 else 0
    | .deferred b => if a == b then 1 else 0
    | .pendingList cs => cs.foldl (fun n c => n + (if c.1 == a then 1 else 0) + (if c.2 == a then 1 else 0)) 0
    | .sequenceValue rs => resultsMentions a rs
    | .listValue rs => resultsMentions a rs
    | _ => 0
  def resultsMentions (a : Nat) : List Result → Nat
    | [] => 0
    | r :: rs => resultMentions a r + resultsMentions a rs
end

def countEq (a : Nat) (xs : List Nat) : Nat := (xs.filter (· == a)).length
def envMentions (a : Nat) (env : ValEnv) : Nat := (env.map fun p => resultMentions a p.2).sum
def ctxMentions (a : Nat) (c : EvalCtx) : Nat := countEq a (c.needEnv.map Prod.snd)

def suspMentions (a : Nat) : NeedSuspension → Nat
  | .expression _ c v => ctxMentions a c + envMentions a v
  | .collector slice => countEq a slice
  | .ready v => resultMentions a v.1
  | .applied _ cells c v _ => countEq a (cells.map Prod.fst) + ctxMentions a c + envMentions a v

def cellMentions (a : Nat) (c : NeedCell) : Nat :=
  suspMentions a c.suspension +
  (match c.state with | .completed (.ok v) => resultMentions a v.1 | _ => 0) +
  (match c.plan with | .prepared (.ok cells) => countEq a (cells.map Prod.fst) | _ => 0) +
  (match c.callee with | some b => if a == b then 1 else 0 | none => 0) +
  (match c.receiver with | some b => if a == b then 1 else 0 | none => 0)

/-- How many times a state's address-bearing components name `a`: every cell, every recorded activation, every cached
    value and every alias cell. -/
def stateMentions (a : Nat) (s : EvalState) : Nat :=
  (s.needs.toList.map (cellMentions a)).sum +
  (s.lexicalActivations.toList.map fun act => countEq a (act.needs.map Prod.snd) + envMentions a act.values).sum +
  (s.zeroArgPropertyCache.map fun p => resultMentions a p.2.1).sum +
  countEq a (s.aliasCells.map Prod.snd)

/-- PRIVATE: every record's cell is named exactly once, by its own application. -/
def privateOk (s : EvalState) (expected : List PathCell) : Bool :=
  expected.all fun r => stateMentions r.cell s == 1 &&
    (match s.needs[r.cell + 1]? with
     | some c => cellMentions r.cell c == 1
     | none => false)

/-- The addresses where two heaps differ (by printed form). -/
def differing (p q : EvalState) : List Nat :=
  (List.range (max p.needs.size q.needs.size)).filter fun i => reprStr p.needs[i]? != reprStr q.needs[i]?

/-! ## 1. The witness -/

/-- Expected allocation addresses for the nested receiver, relative to the flight heap size. -/
def nestedRecords (base : Nat) : List PathCell :=
  [⟨base + 3, []⟩, ⟨base + 7, [base]⟩, ⟨base + 10, []⟩]

/-- The flight of `target.Algorithm(0)`, production's run, the plan's run and the final insertion. -/
def runsAt (target : Expr) :
    Option (Nat × NeedPlan.CallShape × EvalState × (Except Error CountedResult × EvalState) ×
      (Except Error CountedResult × EvalState)) :=
  let src := algoCall target [.num 0]
  match supplied src with
  | none => none
  | some (a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      some (a, shape, x, (reCountValueBoundary <$> evalCounted src ctx []).runState x,
        (ordinaryCall productionPlanRoute a shape .algorithm).runState x)
    | _ => none

/-- Production's private paths, their privacy, the former relation's failure, the relation's success and the one
    recovered cell. -/
def witnessChecks : Bool :=
  match runsAt nestedEq with
  | some (a, shape, x, produced, planned) =>
    let σ : Site := ⟨x.needs.size, 2⟩
    let ιf := finalInsertion x a shape nestedEq
    let S := nestedRecords 1
    reprStr (observedPaths produced.2) == reprStr S &&
    applications produced.2 == [5, 9, 12] &&
    privateOk produced.2 S &&
    sameOutcome σ planned produced &&
    !insertedB ιf planned.2 produced.2 &&
    insertedPathsB ιf S planned.2 produced.2 &&
    -- the ONE plan-side cell where the two embeddings differ is the shifted path cell 8
    differing (embedPaths ιf S produced.2) (embed ιf produced.2) == [σ.addr 8] &&
    differing planned.2 (embed ιf produced.2) == [10] &&
    -- there both its Ready payload and its VALUE memo hold the shifted position `[3]`, where `embed` keeps `[1]`
    (match planned.2.needs[10]?, (embed ιf produced.2).needs[10]? with
     | some p, some e =>
       reprStr p.suspension == reprStr (NeedSuspension.ready (pathValue [3], 1)) &&
       reprStr p.state == reprStr (NeedState.completed (.ok (pathValue [3], 1))) &&
       reprStr e.suspension == reprStr (NeedSuspension.ready (pathValue [1], 1)) &&
       reprStr e.state == reprStr (NeedState.completed (.ok (pathValue [1], 1)))
     | _, _ => false)
  | none => false

#guard witnessChecks

/-- Localize the two old contract instances separately at the dot witness. The receiver's answer
    agrees and exactly one cell differs. The tail satisfies its original equation from its own entry. -/
def witnessContracts : Bool :=
  match runsAt nestedEq with
  | some (a, shape, x, _, _) =>
    let k := x.needs.size
    let σ : Site := ⟨k, 2⟩
    let ι := planInsertion k a shape.callee shape.caller shape.values .evaluating
    let read := invocationReceiverValue nestedEq shape.caller shape.values
    let (o, so) := read.runState x
    let (p, sp) := read.runState (embed ι x)
    match o with
    | .ok v =>
      let tailSite := planInsertion k a shape.callee shape.caller shape.values (.completed (receiverMemo σ (.ok v)))
      let tail := (algorithmOfValue v (some shape.args) shape.caller shape.values).runState so
      let shiftedTail := (algorithmOfValue (shiftResult σ v) (some shape.args) shape.caller shape.values).runState
        (embed tailSite so)
      reprStr p == reprStr (Except.ok (shiftResult σ v) : Except Error Result) &&
        differing sp (embed ι so) == [10] && insertedPathsB ι (nestedRecords 1) sp so &&
        same shiftedTail (shiftExcept (shiftCounted σ) tail.1, embed tailSite tail.2)
    | _ => false
  | none => false

#guard witnessContracts

/-- Observe the fixed witness addresses at the recursive entries immediately after allocation and
    inside the owner's dispatch. E-26 observes snapshots on this run. Relating the intervening
    production steps to a single allocation history is the open lifetime obligation. -/
def witnessEntries : Bool :=
  match runsAt nestedEq with
  | some (_, _, x, produced, _) =>
    let call := EvalCall.evalCounted (algoCall nestedEq [.num 0]) ctx []
    let replayAt := fun stop => ((KatLang.BreakpointReplay.openBreakAt stop 100 call).runState x).1
    let stops := fun stop => reprStr (replayAt stop) == reprStr (Except.error Error.fuelExhausted : Except Error CountedResult)
    !stops (fun _ _ => false) && reprStr (replayAt (fun _ _ => false)) == reprStr produced.1 &&
      (nestedRecords 1).all fun r =>
        let matchesAt := fun (s : EvalState) (st : NeedState) =>
          match s.needs[r.cell - 1]?, s.needs[r.cell]?, s.needs[r.cell + 1]? with
          | some source, some path, some app =>
            (match source.suspension with | .ready (v, _) => v.isLazy | _ => false) &&
              s.needs.size == r.cell + 2 && stateMentions r.cell s == 1 &&
              reprStr path == reprStr ({ suspension := .ready (pathValue r.visiting, 1) } : NeedCell) &&
              reprStr app == reprStr ({ suspension := matSusp (r.cell - 1) r.cell, state := st } : NeedCell)
          | _, _, _ => false
        stops (fun c s => match c with
          | .demandNeedRecursive a => a == r.cell + 1 && matchesAt s .suspended
          | _ => false) &&
        stops (fun c s => match c with
          | .evalArgumentValueCounted arg _ _ => arg.need? == some r.cell && matchesAt s .evaluating
          | _ => false)
  | none => false

#guard witnessEntries

/-- DATA IS NOT A PATH, on the witness itself: production cell 2 (the right operand's data list `[1]`) and path cell 8
    have the same VALUE memo `[1]`; on the plan side the data cell keeps `[1]` and the path cell holds `[3]`. -/
def dataMemoEqualsPathMemo : Bool :=
  match runsAt nestedEq with
  | some (_, _, _, produced, planned) =>
    (match produced.2.needs[2]?, produced.2.needs[8]?, planned.2.needs[4]?, planned.2.needs[10]? with
     | some d, some p, some dp, some pp =>
       reprStr d.state == reprStr p.state &&
       reprStr d.state == reprStr (NeedState.completed (.ok (pathValue [1], 1))) &&
       reprStr dp.state == reprStr (NeedState.completed (.ok (pathValue [1], 1))) &&
       reprStr pp.state == reprStr (NeedState.completed (.ok (pathValue [3], 1)))
     | _, _, _, _ => false)
  | none => false

#guard dataMemoEqualsPathMemo

/-- The flat control: every path is empty, so the two relations coincide. -/
def flatControl : Bool :=
  match runsAt flatEq with
  | some (a, shape, x, produced, planned) =>
    let ιf := finalInsertion x a shape flatEq
    let S := observedPaths produced.2
    privateOk produced.2 S && S.all (fun r => r.visiting.isEmpty) &&
    insertedB ιf planned.2 produced.2 && insertedPathsB ιf [] planned.2 produced.2 &&
    reprStr (embedPaths ιf [] produced.2) == reprStr (embed ιf produced.2)
  | none => false

#guard flatControl

/-! ## 2. The bridge deciders with private paths -/

/-- `PlanAlgorithmBridgeGuards.coreAt` using the specified records at the receiver exit, tail and final comparison. -/
def coreAtPaths (S : List PathCell) (a : Nat) (shape : NeedPlan.CallShape) (receiver : Expr) (x : EvalState)
    (produced : Except Error CountedResult × EvalState) : Bool :=
  let k := x.needs.size
  let σ : Site := ⟨k, 2⟩
  let read := (invocationReceiverValue receiver shape.caller shape.values).runState x
  let planned := (ordinaryCall productionPlanRoute a shape .algorithm).runState x
  (match x.needs[a]? with
   | some cell =>
     reprStr (NeedPlan.ofSuspension? cell.suspension) == reprStr (some shape) &&
       cell.route == some .algorithm && cell.callee.isNone
   | none => false) &&
  invOk x && frameOk k a x && planCalleesOk x && frameOk k a read.2 && planCalleesOk read.2 &&
  frameOk k a produced.2 && privateOk produced.2 S &&
  -- the receiver read, from the plan-side state with the receiver cell `evaluating`
  (let ι₃ := planInsertion k a shape.callee shape.caller shape.values .evaluating
   let readPlan := (invocationReceiverValue receiver shape.caller shape.values).runState
     (embedPaths ι₃ [] x)
   reprStr readPlan.1 == reprStr (shiftExcept (shiftResult σ) read.1) &&
     insertedPathsB ι₃ S readPlan.2 read.2) &&
  -- the tail, from the plan-side state of the read's exit with the receiver cell completed
  (match read.1 with
   | .ok v =>
     let ι₅ := planInsertion k a shape.callee shape.caller shape.values (.completed (receiverMemo σ (.ok v)))
     let tail := (algorithmOfValue v (some shape.args) shape.caller shape.values).runState read.2
     let tailPlan := (algorithmOfValue (shiftResult σ v) (some shape.args) shape.caller shape.values).runState
       (embedPaths ι₅ S read.2)
     reprStr tailPlan.1 == reprStr (shiftExcept (shiftCounted σ) tail.1) &&
       insertedPathsB ι₅ S tailPlan.2 tail.2
   | .error _ => true) &&
  -- THE CONCLUSION WITH PRIVATE PATHS
  sameOutcome σ planned produced &&
  insertedPathsB (finalInsertion x a shape receiver) S planned.2 produced.2

def dotBridgePathsAt (target : Expr) (args : List Expr) (S : List PathCell := []) : Bool :=
  let src := algoCall target args
  match supplied src with
  | none => false
  | some (a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      reprStr shape == reprStr (dotShape target (.resolve "Algorithm") args ctx []) &&
      (match (resolveDotReceiver? target ctx).runState x with
       | (.ok alg?, _) =>
         (match selectDotEdge ctx target "Algorithm" alg? with
          | .ok (.miss .algorithm) => true
          | _ => false)
       | _ => false) &&
      coreAtPaths S a shape target x ((reCountValueBoundary <$> evalCounted src ctx []).runState x)
    | _ => false

def groupedBridgePathsAt (receiver : Expr) (args : List Expr) (S : List PathCell := []) (settled : Bool := true) : Bool :=
  let f : Expr := .dotMember receiver "Algorithm" (.resolve "Algorithm") none
  let src : Expr := .call f args
  match supplied src with
  | none => false
  | some (a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      reprStr shape == reprStr (groupedShape receiver (.resolve "Algorithm") args ctx []) &&
      (match (withCtx (CtxMsg.call f) (algorithmIntrinsicRoute receiver ctx)).runState x with
       | (.ok true, x₁) =>
         (reprStr x₁ == reprStr x) == settled &&
         coreAtPaths S a shape receiver x₁ ((reCountValueBoundary <$> evalCallCountedExpr f args ctx []).runState x)
       | _ => false)
    | _ => false

open KatLang.MemberStability (parameterAddressIn)

/-- `PlanAlgorithmBridgeGuards.coreParamAt` with every state comparison made by the relation with private paths. -/
def coreParamAtPaths (S : List PathCell) (a : Nat) (shape : NeedPlan.CallShape) (name : Ident) (x : EvalState)
    (produced : Except Error CountedResult × EvalState) : Bool :=
  let k := x.needs.size
  let σ : Site := ⟨k, 1⟩
  let read := (invocationReceiverValue (.param name) shape.caller shape.values).runState x
  let planned := (ordinaryCall productionPlanRoute a shape .algorithm).runState x
  match parameterAddressIn x.lexicalActivations name shape.caller with
  | none => false
  | some b =>
    let ι := paramInsertion k a shape.callee shape.caller shape.values b
    decide (b < k) &&
    (match x.needs[a]? with
     | some cell =>
       reprStr (NeedPlan.ofSuspension? cell.suspension) == reprStr (some shape) &&
         cell.route == some .algorithm && cell.callee.isNone
     | none => false) &&
    invOk x && frameOk k a x && planCalleesOk x && frameOk k a read.2 && planCalleesOk read.2 &&
    frameOk k a produced.2 && privateOk produced.2 S &&
    (match read.1 with
     | .ok v =>
       (match read.2.needs[b]? with
        | some cell =>
          (match cell.state with
           | .completed (.ok (v', _)) => reprStr v' == reprStr v
           | _ => false)
        | none => false)
     | .error _ => true) &&
    (let readPlan := (invocationReceiverValue (.param name) shape.caller shape.values).runState
       (embedPaths ι [] x)
     reprStr readPlan.1 == reprStr (shiftExcept (shiftResult σ) read.1) &&
       insertedPathsB ι S readPlan.2 read.2) &&
    (match read.1 with
     | .ok v =>
       let tail := (algorithmOfValue v (some shape.args) shape.caller shape.values).runState read.2
       let tailPlan := (algorithmOfValue (shiftResult σ v) (some shape.args) shape.caller shape.values).runState
         (embedPaths ι S read.2)
       reprStr tailPlan.1 == reprStr (shiftExcept (shiftCounted σ) tail.1) &&
         insertedPathsB ι S tailPlan.2 tail.2
     | .error _ => true) &&
    sameOutcome σ planned produced && insertedPathsB ι S planned.2 produced.2

def paramBridgePathsAt (arg : Expr) (groupedForm : Bool := false) (S : List PathCell := []) : Bool :=
  match receiverParam arg with
  | none => false
  | some (c, s₀) =>
    let f : Expr := .dotMember (.param "r") "Algorithm" (.resolve "Algorithm") none
    let src := if groupedForm then Expr.call f [.num 0] else algoCall (.param "r") [.num 0]
    match (supplyNeed src c []).runState s₀ with
    | (.ok a, s) =>
      (match flight s a with
       | some (shape, .algorithm, x) =>
         if groupedForm then
           (match (withCtx (CtxMsg.call f) (algorithmIntrinsicRoute (.param "r") c)).runState x with
            | (.ok true, x₁) =>
              coreParamAtPaths S a shape "r" x₁ ((reCountValueBoundary <$> evalCallCountedExpr f [.num 0] c []).runState x)
            | _ => false)
         else
           (match (resolveDotReceiver? (.param "r") c).runState x with
            | (.ok alg?, _) =>
              (match selectDotEdge c (.param "r") "Algorithm" alg? with
               | .ok (.miss .algorithm) => true
               | _ => false)
            | _ => false) &&
           coreParamAtPaths S a shape "r" x ((reCountValueBoundary <$> evalCounted src c []).runState x)
       | _ => false)
    | _ => false

-- The nested witness: the existing deciders are false, the deciders with private paths true, in every form.
#guard !dotBridgeAt nestedEq [.num 0] && dotBridgePathsAt nestedEq [.num 0] (nestedRecords 1)
#guard !groupedBridgeAt nestedEq [.num 0] && groupedBridgePathsAt nestedEq [.num 0] (nestedRecords 1)
#guard !paramBridgeAt nestedEq && paramBridgePathsAt nestedEq false (nestedRecords 2)
#guard !paramBridgeAt nestedEq true && paramBridgePathsAt nestedEq true (nestedRecords 2)
-- Flat control and a nested receiver made of literals.
#guard dotBridgeAt flatEq [.num 0] && dotBridgePathsAt flatEq [.num 0]
#guard dotBridgePathsAt (eqE (lst [lst [.num 1]]) (lst [lst [.num 1]])) [.num 0]

/-! ### The four existing checks on the witness, localized -/

/-- One of the four checks on the witness: the insertions of its receiver-read contract (`read`), of its tail contract
    for a receiver value (`tail`) and of its conclusion (`final`), the expected records, the comparison state `x` with
    the receiver and the plan cell's call shape, and production's and the plan's runs. -/
structure FormRun where
  read : Insertion
  tail : Result → Insertion
  final : Insertion
  records : List PathCell
  x : EvalState
  receiver : Expr
  shape : NeedPlan.CallShape
  produced : Except Error CountedResult × EvalState
  planned : Except Error CountedResult × EvalState

/-- The four forms of the existing checks: `R.Algorithm(0)`, `(R.Algorithm)(0)` and both over a parameter `r` bound to
    the receiver. -/
inductive Form | dot | grouped | paramDot | paramGrouped
  deriving BEq, Repr

def formRun : Form → Option FormRun
  | .dot =>
    match runsAt nestedEq with
    | some (a, shape, x, produced, planned) =>
      some { read := planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating
             tail := fun v => planInsertion x.needs.size a shape.callee shape.caller shape.values
               (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v)))
             final := finalInsertion x a shape nestedEq, records := nestedRecords 1, x, receiver := nestedEq
             shape, produced, planned }
    | none => none
  | .grouped =>
    let f : Expr := .dotMember nestedEq "Algorithm" (.resolve "Algorithm") none
    let src : Expr := .call f [.num 0]
    match supplied src with
    | none => none
    | some (a, s) =>
      match flight s a with
      | some (shape, .algorithm, x) =>
        match (withCtx (CtxMsg.call f) (algorithmIntrinsicRoute nestedEq ctx)).runState x with
        | (.ok true, x₁) =>
          some { read := planInsertion x₁.needs.size a shape.callee shape.caller shape.values .evaluating
                 tail := fun v => planInsertion x₁.needs.size a shape.callee shape.caller shape.values
                   (.completed (receiverMemo ⟨x₁.needs.size, 2⟩ (.ok v)))
                 final := finalInsertion x₁ a shape nestedEq, records := nestedRecords 1, x := x₁
                 receiver := nestedEq, shape
                 produced := (reCountValueBoundary <$> evalCallCountedExpr f [.num 0] ctx []).runState x
                 planned := (ordinaryCall productionPlanRoute a shape .algorithm).runState x₁ }
        | _ => none
      | _ => none
  | form =>
    let groupedForm := form == .paramGrouped
    match receiverParam nestedEq with
    | none => none
    | some (c, s₀) =>
      let f : Expr := .dotMember (.param "r") "Algorithm" (.resolve "Algorithm") none
      let src := if groupedForm then Expr.call f [.num 0] else algoCall (.param "r") [.num 0]
      match (supplyNeed src c []).runState s₀ with
      | (.ok a, s) =>
        match flight s a with
        | some (shape, .algorithm, x) =>
          let x₁? := if groupedForm then
              (match (withCtx (CtxMsg.call f) (algorithmIntrinsicRoute (.param "r") c)).runState x with
               | (.ok true, x₁) => some x₁
               | _ => none)
            else some x
          match x₁? with
          | none => none
          | some x₁ =>
            match parameterAddressIn x₁.lexicalActivations "r" shape.caller with
            | none => none
            | some b =>
              let ι := paramInsertion x₁.needs.size a shape.callee shape.caller shape.values b
              some { read := ι, tail := fun _ => ι, final := ι, records := nestedRecords 2, x := x₁
                     receiver := .param "r", shape
                     produced := if groupedForm then
                         (reCountValueBoundary <$> evalCallCountedExpr f [.num 0] c []).runState x
                       else (reCountValueBoundary <$> evalCounted src c []).runState x
                     planned := (ordinaryCall productionPlanRoute a shape .algorithm).runState x₁ }
        | _ => none
      | _ => none

/-- The contextual type error each form reports, on both sides. -/
def formError (frame : String) : Error :=
  .withContext frame (.typeMismatch "`Algorithm` requires a call reference, got a Boolean value: true")

-- The public run observes the Boolean receiver and the error on the written witness.
#guard reprStr (KatLang.PlanRouteBridgeGuards.run [nestedEq]) == reprStr (Except.ok (Result.bool true) : Except Error Result)
#guard reprStr (KatLang.PlanRouteBridgeGuards.run [algoCall nestedEq [.num 0]]) ==
  reprStr (Except.error (formError "while evaluating dotCall .Algorithm of (comparison)") : Except Error Result)

/-- The one record whose path names a moved cell, at its plan-side address `cell`, and the comparison of the two heaps
    there: the plan side holds the translated path in its Ready payload and VALUE memo, `embed` the untranslated one. -/
def onlyMovedPath (ι : Insertion) (S : List PathCell) (sp so : EvalState) (cell : Nat) (path : List Nat) : Bool :=
  let σ := ι.site
  match S.filter (fun r => r.visiting.map σ.addr != r.visiting) with
  | [r] =>
    r.visiting == path && σ.addr r.cell == cell &&
    differing sp (embed ι so) == [cell] &&
    (match sp.needs[cell]?, (embed ι so).needs[cell]? with
     | some p, some e =>
       let holds (q : List Nat) (c : NeedCell) : Bool :=
         reprStr c.suspension == reprStr (NeedSuspension.ready (pathValue q, 1)) &&
         reprStr c.state == reprStr (NeedState.completed (.ok (pathValue q, 1)))
       holds (path.map σ.addr) p && holds path e
     | _, _ => false)
  | _ => false

/-- One form localized: the outcomes, the receiver-read comparison, the tail contract, the final comparison. -/
def formLocalized (form : Form) (frame : String) (cell : Nat) (path : List Nat) : Bool :=
  match formRun form with
  | some r =>
    let σ := r.final.site
    let read := (invocationReceiverValue r.receiver r.shape.caller r.shape.values).runState r.x
    let readPlan := (invocationReceiverValue r.receiver r.shape.caller r.shape.values).runState (embed r.read r.x)
    -- the completed outcomes agree: the same contextual type error on each side
    reprStr r.produced.1 == reprStr (Except.error (formError frame) : Except Error CountedResult) &&
    sameOutcome σ r.planned r.produced &&
    -- the receiver-read contract: the outcome agrees, the state comparison fails at the one moved path cell
    reprStr readPlan.1 == reprStr (shiftExcept (shiftResult r.read.site) read.1) &&
    !insertedB r.read readPlan.2 read.2 && onlyMovedPath r.read r.records readPlan.2 read.2 cell path &&
    -- the tail contract holds under ordinary insertion from its own entry
    (match read.1 with
     | .ok v =>
       let ι := r.tail v
       let tail := (algorithmOfValue v (some r.shape.args) r.shape.caller r.shape.values).runState read.2
       same ((algorithmOfValue (shiftResult ι.site v) (some r.shape.args) r.shape.caller r.shape.values).runState
           (embed ι read.2))
         (shiftExcept (shiftCounted ι.site) tail.1, embed ι tail.2)
     | .error _ => false) &&
    -- the final comparison: `Frame` holds, the equation fails at that cell only, the records restore it
    frameOk r.final.base r.final.plan r.produced.2 && !insertedB r.final r.planned.2 r.produced.2 &&
    onlyMovedPath r.final r.records r.planned.2 r.produced.2 cell path &&
    insertedPathsB r.final r.records r.planned.2 r.produced.2
  | none => false

-- The completed outcomes agree in every form, and the failed comparisons differ only at plan cell 10: production's path
-- cell 8 holding `[1]` (two inserted cells), or 9 holding `[2]` for a parameter receiver (one inserted cell).
#guard formLocalized .dot "while evaluating dotCall .Algorithm of (comparison)" 10 [1]
#guard formLocalized .grouped "while evaluating call to (comparison).Algorithm" 10 [1]
#guard formLocalized .paramDot "while evaluating dotCall .Algorithm of r" 10 [2]
#guard formLocalized .paramGrouped "while evaluating call to r.Algorithm" 10 [2]

/-- `Capture(e)` (the corpus helper). -/
def cap (e : Expr) : Expr := KatLang.PlanAlgorithmBridgeGuards.capture e

/-- The corpus of `PlanAlgorithmBridgeGuards`: both deciders agree on every source. -/
def dotCorpus : List (Expr × List Expr) :=
  [(R, [.num 0]), (R, [.num 1]), (.resolve "S", [.num 3]), (.resolve "S", [.num 1, .num 2]), (.resolve "Q", [.num 0]),
   (.resolve "Q", [.num 1]), (.resolve "X", [.num 1]), (.resolve "Empty", [.num 0]),
   (dot (.resolve "Lib") "Sub" none, [.num 0]), (.resolve "Inner", [.num 0]), (.resolve "Seven", [.num 0]),
   (.num 5, [.num 0]), (dot R "Algorithm" none, [.num 0]), (cap (callN "F" [.num 0]), [.num 0]),
   (cap (callN "F" [.num 0]), [.num 1]), (callN "Mk" [.num 1], [.num 5]), (.resolve "RA", [.num 0]),
   (callN "Forced" [.call (.resolve "tick") [], R], [.num 0]), (cap (callN "Mk" [.num 1]), [.num 2])]

def groupedCorpus : List (Expr × List Expr) :=
  [(R, [.num 0]), (R, [.num 1]), (.resolve "Q", [.num 1]), (.resolve "Empty", [.num 0]),
   (cap (callN "F" [.num 0]), [.num 0]), (.resolve "RA", [.num 1]),
   (callN "Forced" [.call (.resolve "tick") [], R], [.num 0]), (cap (callN "Mk" [.num 1]), [.num 2])]

def paramCorpus : List (Expr × Bool) :=
  [(R, false), (R, true), (.resolve "RA", false), (.resolve "RA", true), (.resolve "Empty", false),
   (.resolve "Empty", true), (.num 5, false), (cap (callN "Mk" [.num 1]), false),
   (callN "Forced" [.call (.resolve "tick") [], R], false)]

#guard dotCorpus.all fun (t, args) => dotBridgeAt t args && dotBridgePathsAt t args
#guard groupedCorpus.all fun (t, args) => groupedBridgeAt t args && groupedBridgePathsAt t args
#guard paramCorpus.all fun (t, g) => paramBridgeAt t g && paramBridgePathsAt t g

/-! ## 3. One materialization step over a private path -/

def readyCell (v : Result) : NeedCell := { suspension := .ready (v, Result.valueCount v) }
def cellArg (a : Nat) : ResolvedArgumentAlgorithm := { algorithm := Algorithm.ofExpr (.emptySequence 0), need? := some a }
/-- One production cell below the insertion (the plan cell of the frame), two cells inserted. -/
def ins : Insertion := { base := 1, cells := [readyCell (.atom 99), readyCell (.atom 99)], plan := 0 }

/-- A production-shaped mid-run state: 0 the frame's plan cell, 1 a position A (value 9), 2 an unrelated cell, 3 a
    position B whose value is the list holding A, 4 the step's source (B's value), 5 the step's PRIVATE path, naming
    `onPath`, and 6 its application. -/
def stepState (onPath : Nat) : EvalState :=
  KatLang.RecursiveMapWholeRead.matAlloc
    { needs := #[readyCell (.atom 0), readyCell (.atom 9), readyCell (.atom 99), readyCell (.listValue [.deferred 1])] }
    (.listValue [.deferred 1]) [onPath]

def stepRecords (onPath : Nat) : List PathCell := [⟨5, [onPath]⟩]

def stepRun (s : EvalState) (source path : Nat) : Except Error CountedResult × EvalState :=
  (applyBuiltinCounted .materializedBuiltin [cellArg source, cellArg path] EvalCtx.empty []).runState s

/-- The step over the private path: production from its state, the plan side from the relation's plan-side state with
    the path translated (agreement, and the final states in the relation with the same record), and from `embed`. -/
def stepAgrees (onPath : Nat) (translated : Bool) : Bool :=
  let p := stepRun (stepState onPath) 4 5
  let sp := if translated then embedPaths ins (stepRecords onPath) (stepState onPath) else embed ins (stepState onPath)
  let q := stepRun sp (ins.site.addr 4) (ins.site.addr 5)
  privateOk (stepState onPath) (stepRecords onPath) &&
  reprStr q.1 == reprStr (shiftExcept (shiftCounted ins.site) p.1) &&
  (!translated || insertedPathsB ins (stepRecords onPath) q.2 p.2)

-- A path naming B (the position holding A): production reads A; translated, the plan side does too; under `embed` the
-- plan side's untranslated `[3]` names its own position of A and reports a cycle production does not have.
#guard reprStr (stepRun (stepState 3) 4 5).1 == reprStr (Except.ok (Result.listValue [.atom 9], 1) : Except Error CountedResult)
#guard stepAgrees 3 true && !stepAgrees 3 false
-- A path naming A itself: production reports the value's own cycle; translated, the plan side does too; under `embed`
-- it misses it.
#guard reprStr (stepRun (stepState 1) 4 5).1 == reprStr (Except.error Error.demandCycle : Except Error CountedResult)
#guard stepAgrees 1 true && !stepAgrees 1 false

/-! ## 4. Data is not a path -/

/-- One DATA cell (2), shaped like a path cell, read as both the source and the path of the internal materializer. -/
def aliasState : EvalState :=
  { needs := #[readyCell (.atom 0), readyCell (.atom 9), { suspension := .ready (pathValue [3], 1) }] }

def aliasChecks : Bool :=
  let p := stepRun aliasState 2 2
  let data := stepRun (embed ins aliasState) (ins.site.addr 2) (ins.site.addr 2)
  let recorded := stepRun (embedPaths ins [⟨2, [3]⟩] aliasState) (ins.site.addr 2) (ins.site.addr 2)
  -- the cell HAS the shape of a path cell, and production materializes the list `[3]`
  pathCellB aliasState ⟨2, [3]⟩ &&
  reprStr p.1 == reprStr (Except.ok (Result.listValue [.atom 3], 1) : Except Error CountedResult) &&
  -- kept as data, the two sides agree and the final states are in `HeapInsertion.Inserted`
  reprStr data.1 == reprStr (shiftExcept (shiftCounted ins.site) p.1) && insertedB ins data.2 p.2 &&
  -- recorded as a path, the SOURCE read is translated too, and the materialized value changes
  reprStr recorded.1 == reprStr (Except.ok (Result.listValue [.atom 5], 1) : Except Error CountedResult) &&
  reprStr recorded.1 != reprStr (shiftExcept (shiftCounted ins.site) p.1)

#guard aliasChecks

/-- Cell 2 is already in the host heap. No certified prefix from that entry can translate it. -/
example (events : List PathEvent) (S : List PathCell) (sp so : EvalState) (data : (⟨2, [3]⟩ : PathCell) ∈ S) :
    ¬ PrivateInsertion ins aliasState events S sp so := fun h =>
  (by decide : ¬ aliasState.needs.size < 2) (h.1.entry_bounds.2 _ data)

def program (props : List (String × Algorithm)) (rows : List Expr) : Expr := .algorithmExpr (algPrivate [] [] props rows)

/-- The raw host-built program `M([tick()], [k])` with `M` bound to the internal materializer: its second argument is
    DATA that the materializer would read as a path. -/
def hostMProgram (k : Int) : Expr :=
  program [("M", .builtin .materializedBuiltin)] [.call (.resolve "M") [lst [tick], lst [.num k]]]

/-- `F([tick()])` with `F(p) = M(p, p)`: one list would be both the value and the path. -/
def hostSharedProgram : Expr :=
  program [("M", .builtin .materializedBuiltin), ("F", alg ["p"] [] [] [.call (.resolve "M") [.param "p", .param "p"]])]
    [.call (.resolve "F") [lst [tick]]]

/-- The public run of `M([tick()], [k])`. -/
def hostM (k : Int) : Except Error Result := runResult (hostMProgram k)

/-- The public run of `F([tick()])` with `F(p) = M(p, p)`. -/
def hostShared : Except Error Result := runResult hostSharedProgram

/-- The public run at `a02e20c7`, which accepted the raw host examples below (`MaterializerAdmission.historicalRunResultM`). -/
def formerRun (e : Expr) : Except Error Result :=
  match (KatLang.MaterializerAdmission.historicalRunResultM e).run EvalState.empty with
  | .ok (result, _) => .ok result
  | .error err => .error err

/-- The exact admission refusal of a program that holds the internal materializer. -/
def refusedMaterializer : Except Error Result := .error (.illegalInEval internalMaterializerMessage)

-- THE HOST BOUNDARY: the public run refuses both raw host programs at admission, with the exact diagnostic, whatever
-- number the forged path holds; nothing is evaluated.
#guard [0, 1, 2, 3, 5].all fun k => reprStr (hostM k) == reprStr refusedMaterializer
#guard reprStr hostShared == reprStr refusedMaterializer
#guard reprStr refusedMaterializer == reprStr (Except.error (.illegalInEval
  "a program may not hold the internal list materializer: only the evaluator applies it, when it reads a lazy list whole")
  : Except Error Result)
-- Before that decision the public run admitted them: the number 2 named the tick position cell of that run (a cycle),
-- the others completed with `[1]`, and so did the shared value-and-path call.
#guard reprStr (formerRun (hostMProgram 2)) ==
  reprStr (Except.error (.withContext "while evaluating call to M" .demandCycle) : Except Error Result)
#guard [0, 1, 3, 5].all fun k => reprStr (formerRun (hostMProgram k)) == reprStr (Except.ok (.listValue [.atom 1]) : Except Error Result)
#guard reprStr (formerRun hostSharedProgram) == reprStr (Except.ok (.listValue [.atom 1]) : Except Error Result)
-- The scan matches the builtin, not the name: an ordinary declaration named `M` is admitted and runs.
def ownMProgram : Expr := program [("M", alg ["a", "b"] [] [] [.param "a"])] [.call (.resolve "M") [lst [tick], lst [.num 3]]]
#guard reprStr (runResult ownMProgram) == reprStr (Except.ok (.listValue [.atom 1]) : Except Error Result)

/-- The prelude context over the corpus declarations and the internal materializer `M`. -/
def ctxM : EvalCtx :=
  KatLang.PlanConservativityGuards.preludeCtx
    (algPrivate [] [] (KatLang.PlanRouteBridgeGuards.decls ++ [("M", .builtin .materializedBuiltin)]) [])

/-- At the flight of `(M([tick()], [k]) == [1]).Algorithm(0)`: whether production's and the plan's outcomes agree up to
    the shift. -/
def forgedOutcomes (k : Int) : Option (Except Error CountedResult × Except Error CountedResult × Site) :=
  let target := eqE (.call (.resolve "M") [lst [tick], lst [.num k]]) (lst [.num 1])
  let src := algoCall target [.num 0]
  match (supplyNeed src ctxM []).runState EvalState.empty with
  | (.ok a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      some (((reCountValueBoundary <$> evalCounted src ctxM []).runState x).1,
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x).1, ⟨x.needs.size, 2⟩)
    | _ => none
  | _ => none

def forgedAgrees (k : Int) : Bool :=
  match forgedOutcomes k with
  | some (o, p, σ) => reprStr p == reprStr (shiftExcept (shiftCounted σ) o)
  | none => false

private def cause : Error → Error
  | .withContext _ inner => cause inner
  | e => e

def forgedCycleOn (k : Int) (production : Bool) : Bool :=
  match forgedOutcomes k with
  | some (.error o, .error p, _) =>
    match (if production then cause o else cause p), (if production then cause p else cause o) with
    | .demandCycle, .typeMismatch _ => true
    | _, _ => false
  | _ => false

-- A forged DATA path that names a moved position: production reports the cycle for `k = 3` and the plan side for
-- `k = 5`; no insertion relation relates those runs. Other numbers agree. These low-level runs start from `ctxM`, not
-- from a public run, so the discrepancy stays inspectable after the public boundary refuses the program.
#guard forgedCycleOn 3 true && forgedCycleOn 5 false
#guard [0, 1, 2, 4, 6].all forgedAgrees

/-- The `[k]` witness as a whole host program, `(M([tick()], [k]) == [1]).Algorithm(0)` over the corpus declarations. -/
def forgedProgram (k : Int) : Expr :=
  program (KatLang.PlanRouteBridgeGuards.decls ++ [("M", .builtin .materializedBuiltin)])
    [algoCall (eqE (.call (.resolve "M") [lst [tick], lst [.num k]]) (lst [.num 1])) [.num 0]]

/-- The contextual type error of `.Algorithm(0)` on a Boolean comparison. -/
def algorithmOfBoolean : Except Error Result :=
  .error (.withContext "while evaluating dotCall .Algorithm of (comparison)"
    (.typeMismatch "`Algorithm` requires a call reference, got a Boolean value: true"))

-- At the public boundary the `[3]` and `[5]` witnesses are refused with the exact diagnostic. Before the decision the
-- public run admitted them and followed production's route to the ordinary type error.
#guard [3, 5].all fun k => reprStr (runResult (forgedProgram k)) == reprStr refusedMaterializer
#guard [3, 5].all fun k => reprStr (formerRun (forgedProgram k)) == reprStr algorithmOfBoolean

-- ORDINARY SOURCE is unaffected: the nested-list comparison and its `.Algorithm(0)` control give the results they gave
-- before the decision.
#guard reprStr (runResult (program [] [nestedEq])) == reprStr (Except.ok (Result.bool true) : Except Error Result)
#guard reprStr (runResult (program [] [algoCall nestedEq [.num 0]])) == reprStr algorithmOfBoolean
#guard [program [] [nestedEq], program [] [algoCall nestedEq [.num 0]], program [] [lst [lst [tick]]], ownMProgram].all
  fun e => reprStr (runResult e) == reprStr (formerRun e)

/-- The final state of an admitted public run. -/
def publicFinal (e : Expr) : Option EvalState :=
  match runResultWithState e with
  | .ok (_, s) => some s
  | .error _ => none

-- EVALUATOR-CREATED MATERIALIZATION is unaffected: at the public boundary the run result `[[tick()]]` and the nested
-- comparison materialize through applications the evaluator allocates, each with its numeric visiting path.
#guard reprStr (runResult (program [] [lst [lst [tick]]])) ==
  reprStr (Except.ok (.listValue [.listValue [.atom 1]]) : Except Error Result)
#guard reprStr ((publicFinal (program [] [lst [lst [tick]]])).map observedPaths) ==
  reprStr (some [(⟨2, []⟩ : PathCell), ⟨6, [0]⟩])
#guard reprStr ((publicFinal (program [] [nestedEq])).map observedPaths) ==
  reprStr (some [(⟨3, []⟩ : PathCell), ⟨7, [0]⟩, ⟨10, []⟩])

/-! ## 5. Preserved domains -/

/-- The raw allocation over the arbitrary path `[999]` from the EMPTY heap: three cells, the path stored as the number. -/
def raw999 : EvalState := ((materializeVia (fun _ => pure (.atom 0, 1)) (.pendingList []) [999]).runState EvalState.empty).2

#guard raw999.needs.size == 3 &&
  reprStr (raw999.needs[1]?.map NeedCell.suspension) == reprStr (some (NeedSuspension.ready (pathValue [999], 1)))

open KatLang.AddressInvariant in
/-- The address-validity contract of `materializeVia` still takes ANY visiting list, `[999]` included. -/
example {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult} {value : Result}
    (hd : KatLang.AddressInvariant.DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    SoundI P (materializeVia demand value [999]) (fun r h => RV h r) :=
  materializeVia_spec hd hreq

/-- The birth theorem takes ANY visiting list too: over `[999]` the plan side's path is `[1001]` at two inserted cells
    above a one-cell heap. -/
example (S : List PathCell) (s : EvalState) (v : Result) (hb : ins.base ≤ s.needs.size) (hS : PathCells S s) :
    KatLang.RecursiveMapWholeRead.matAlloc (embedPaths ins S s) (shiftResult ins.site v) ([999].map ins.site.addr) =
      embedPaths ins (S ++ [⟨s.needs.size + 1, [999]⟩]) (KatLang.RecursiveMapWholeRead.matAlloc s v [999]) :=
  matAlloc_inserted ins S s v [999] hb (by decide) hS

example : [999].map ins.site.addr = [1001] := rfl

open KatLang.AddressInvariant KatLang.RecursiveMapWholeRead KatLang.EvaluatorCore in
/-- From a one-cell heap, follow the lazy allocation, the owner's dispatch write, and the actual
    supplied-argument read. The kernel checks its two replies and the retained allocation record. -/
example :
    let s := pushCell EvalState.empty (.ready (.atom 0, 1))
    let v := Result.pendingList []
    let r : PathCell := ⟨2, [999]⟩
    let c := EvalCall.evalArgumentValueCounted (suppliedArg 2 none) EvalCtx.empty []
    let o := (evalUnbounded c).runState (markEvaluating (matAlloc s v [999]) 3)
    let p := (evalUnbounded (shiftCall ins.site c)).runState
      (markEvaluating (matAlloc (embed ins s) (shiftResult ins.site v) [1001]) (ins.site.addr 3))
    o.1 = .ok (pathValue [999], 1) ∧ p.1 = .ok (pathValue [1001], 1) ∧
      PrivateInsertion ins s [.readArgument 2, .enterApplication 2, .allocate s v [999]] [r] p.2 o.2 := by
  intro s v r c o p
  have inv : Inv s := inv_push empty_inv _ (RV.atom 0)
  have valid : RV s.needs v := RV.pendingList (by simp)
  have born := (private_start ins s (by decide)).allocate v [999] rfl inv valid (by simp)
  have member : r ∈ ([] ++ [⟨s.needs.size + 1, [999]⟩] : List PathCell) := List.mem_cons_self
  have entered := born.enter member ⟨_, rfl, rfl, rfl⟩
  exact entered.readArgument member ⟨_, rfl, rfl, rfl⟩

/-- A stop predicate that inspects the FULL state: some application's path cell holds a numeric (`numeric`) or a
    deferred (`!numeric`) first entry. -/
def seesPath (numeric : Bool) (_ : EvalCall) (s : EvalState) : Bool :=
  s.needs.any fun c =>
    match c.suspension with
    | .applied (.builtin .materializedBuiltin) [_, (p, _)] _ _ _ =>
      match s.needs[p]? with
      | some x =>
        match x.suspension with
        | .ready (.listValue (.atom _ :: _), _) => numeric
        | .ready (.listValue (.deferred _ :: _), _) => !numeric
        | _ => false
      | none => false
    | _ => false

def runCall : EvalCall :=
  .evalRunValue ((identifyPropertyExpr (.algorithmExpr (algPrivate [] [] [] [lst [lst [tick]]]))).run' 0)
    { callStack := [preludeAlg] } []

def replay (stop : EvalCall → EvalState → Bool) : Except Error Result :=
  ((KatLang.BreakpointReplay.openBreakAt stop 100 runCall).runState EvalState.empty).1

-- The E-26 replay over the numeric path, unchanged: the numeric-path stop fires, the deferred-path stop never does.
#guard reprStr (replay (seesPath true)) == reprStr (Except.error Error.fuelExhausted : Except Error Result)
#guard reprStr (replay (seesPath false)) ==
  reprStr (Except.ok (.listValue [.listValue [.atom 1]]) : Except Error Result)

/-- On the witness, a full-state predicate — the heap holds the path `[1]` — holds of `embed` of production's final
    state and not of the plan's final state: ordinary and retargeted embeddings produce different observations. -/
def fullStatePredicateNotTransported : Bool :=
  let holdsPathOne (s : EvalState) : Bool :=
    s.needs.any fun c => reprStr c.suspension == reprStr (NeedSuspension.ready (pathValue [1], 1))
  match runsAt nestedEq with
  | some (a, shape, x, produced, planned) =>
    let ιf := finalInsertion x a shape nestedEq
    holdsPathOne produced.2 && holdsPathOne (embed ιf produced.2) && !holdsPathOne planned.2 &&
      !holdsPathOne (embedPaths ιf (nestedRecords 1) produced.2)
  | none => false

#guard fullStatePredicateNotTransported

/-! ## 6. Axiom audit of the principal declarations -/

/-- info: 'KatLang.HeapInsertionPrivatePaths.not_inserted_of_moved_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.not_inserted_of_moved_path

/-- info: 'KatLang.HeapInsertionPrivatePaths.insertedPaths_nil_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.insertedPaths_nil_iff

/-- info: 'KatLang.HeapInsertionPrivatePaths.embedPaths_eq_embed_of_unmoved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.embedPaths_eq_embed_of_unmoved

/-- info: 'KatLang.HeapInsertionPrivatePaths.matAlloc_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.matAlloc_inserted

/-- info: 'KatLang.HeapInsertionPrivatePaths.insertedPaths_matAlloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.insertedPaths_matAlloc

/-- info: 'KatLang.HeapInsertionPrivatePaths.matAlloc_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.matAlloc_private

/-- info: 'KatLang.HeapInsertionPrivatePaths.materializeVia_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.materializeVia_inserted

/-- info: 'KatLang.HeapInsertionPrivatePaths.step_path_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.step_path_inserted

/-- info: 'KatLang.HeapInsertionPrivatePaths.pathRead_body_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.pathRead_body_inserted

/-- info: 'KatLang.HeapInsertionPrivatePaths.pathRead_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.pathRead_production

/-- info: 'KatLang.HeapInsertionPrivatePaths.materializePosition_cycle_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.materializePosition_cycle_inserted

/-- info: 'KatLang.HeapInsertionPrivatePaths.materializePosition_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.materializePosition_inserted

/-- info: 'KatLang.HeapInsertionPrivatePaths.nested_allocation_recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.nested_allocation_recovered

/-- info: 'KatLang.HeapInsertionPrivatePaths.source_kept_path_translated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.source_kept_path_translated

/-- info: 'KatLang.HeapInsertionPrivatePaths.bridgedPaths_nil_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.bridgedPaths_nil_iff

/-- info: 'KatLang.HeapInsertionPrivatePaths.BridgedPaths.bridged_of_unmoved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.BridgedPaths.bridged_of_unmoved

/-- info: 'KatLang.HeapInsertionPrivatePaths.PrivateInsertion.readArgument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.PrivateInsertion.readArgument

/-- info: 'KatLang.HeapInsertionPrivatePaths.PrivateInsertion.positionDemand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePaths.PrivateInsertion.positionDemand

end KatLang.HeapInsertionPrivatePathsGuards
