import KatLangArityLaws.HeapInsertionPrivatePathsReplies
import KatLangArityLaws.HeapInsertionPrivatePathsRunGuards

open KatLang KatLang.CallPlan KatLang.PlanRouteBridge KatLang.HeapInsertion KatLang.PlanAlgorithmBridge
open KatLang.HeapInsertionPrivatePaths KatLang.HeapInsertionPrivatePathsBody KatLang.HeapInsertionPrivatePathsAt
open KatLang.HeapInsertionPrivatePathsRun KatLang.HeapInsertionPrivatePathsReplies
open KatLang.HeapInsertionPrivatePathsGuards (nestedEq observedPaths privateOk resultMentions ins readyCell
  dotCorpus groupedCorpus paramCorpus nestedRecords)
open KatLang.HeapInsertionPrivatePathsRunGuards (discEq deepDiscEq discRecords deepDiscRecords shiftRecords)
open KatLang.PlanAlgorithmBridgeGuards (sameOutcome)
open KatLang.InvocationRouteGuards (algoCall)
open KatLang.PlanRouteBridgeGuards (supplied ctx receiverParam)
open KatLang.PlanConservativityGuards (flight)
open KatLang.AddressInvariantGuards (invOk resultOk)
open KatLang.AddressInvariant (Inv RV Mentions empty_inv inv_push)
open KatLang.MemberStability (parameterAddressIn)
open KatLang.RecursiveMapWholeRead (matAlloc matSusp pathValue)

/-!
# Checks: private paths through foreign replies (E-18.11)

`HeapInsertionPrivatePathsReplies` carries a run history through the replies of the materializer chain and of the
`.Algorithm` bridge. These checks exercise it.

* § 1 NONZERO DEPTH IN THE KERNEL. The chain's steps reach their computations by `Step.congr`, so no tactic cast
  sits in `needs`. A cast reduces only when its two sides agree definitionally; over a SYMBOLIC value they do not,
  and the former `rw` casts stopped the obligations there. Now they reduce for every value of the shape: the
  obligations of a born application at any depth `k + 1` over a list are its positions' (`born_list_needs`), and
  a verdict over a list is the frame (`verdict_list_needs`), both by `Iff.rfl` (both fail with the former casts).
  On the born application of `HeapInsertionPrivatePathsRunGuards.CycleBorn` the depth-1 obligations are the frame
  at the tail's entry (`cycle_needs`), so `born_production_at 0` gives the cycle's reply (`born_cycle_chain`) with
  no hand unfolding. FAILING CONTROL: a source that names the record (`[.deferred 5]`) reduces to the chain's
  request for a cell that no record names, which is false (`named_record_refused`).
* § 2 THE TRACKED DOMAIN IN THE KERNEL. The same birth is tracked from the state before it (`tracked_birth`): the
  record is hidden and holds its installed triple. The born application's VALUE demand is a tracked reply
  (`born_cycle_tracked`), through `born_demand_tracked` and `rest_of_tail_tracked`. FAILING CONTROL: the heap order
  alone does not keep privacy: pushing a cell that names the record extends the heap and un-hides it
  (`extension_unhides`).
* § 3 THE REPLY FORMS ON THE CORPUS. The deciders of `HeapInsertionPrivatePathsGuards` § 2, restated per reply: the
  receiver read from no record and the tail from the read's records each answer production's outcome shifted and
  end in `embedPaths` of production's state over THEIR OWN exit records, which grow; at each exit the records are
  private (`privateOk`), each holds its installed triple, the heap EXTENDS the entry heap, E-5's invariant holds
  and the answer names no record and is address-valid. The 19/8/9 sources of the dot, grouped and parameter-receiver
  corpus pass, and so do the nested receiver and the two nested discoveries in all four forms, with the records
  expected there. FAILING CONTROLS: the wrong records, a record named by a pushed cell, a missing installed source.
* § 4 Axiom audit.
-/

namespace KatLang.HeapInsertionPrivatePathsRepliesGuards

/-! ## 1. Nonzero depth in the kernel -/

namespace DepthOne

/-- **A born application over a list, at every depth.** The obligations of `Nested.prod (k + 1)` for a source list
    `xs` are those of its positions on the path, then the frame and the caller's continuation at the completed
    application. For a SYMBOLIC `xs`: the former `rw [shiftResult_listValue]` cast in `tailWith` had sides that agree
    only for a concrete list, and stopped this reduction. -/
theorem born_list_needs {ι : Insertion} (k n : Nat) (xs : List Result) (vis : List Nat) (K : CountedResult → Domain)
    (S : List PathCell) (t : EvalState) :
    (Nested.prod (ι := ι) (k + 1)).needs n (.listValue xs) vis K S t ↔
      (positionsLoopWith (ι := ι) evalUnbounded evalUnbounded (Nested.prod k) vis xs []).needs
        (fun ys R u => PathsFrame ι R u ∧ completeK (n + 2) K (.listValue ys, 1) R u) S
        (afterSource t n (.listValue xs) vis) :=
  Iff.rfl

/-- **A verdict over a list is a failure**: its obligation is the frame. For a symbolic list the former
    `rw [verdict_shift]` cast had sides that differ in the printed operand, and stopped this reduction. -/
theorem verdict_list_needs {ι : Insertion} (xs : List Result) (K : Bool → Domain) (S : List PathCell)
    (s : EvalState) : (verdictStep (ι := ι) (.listValue xs)).needs K S s ↔ PathsFrame ι S s :=
  Iff.rfl

open KatLang.HeapInsertionPrivatePathsRunGuards.CycleBorn (before value)

/-- **The chain's obligations at depth 1 reduce.** For the born application of `CycleBorn` (source `[.deferred 1]`
    on the path `[1]`), `Nested.prod 1` asks only the records' frame at the tail's entry: the tail is the cycle of
    position 1. -/
theorem cycle_needs (K : CountedResult → Domain) :
    (Nested.prod (ι := ins) 1).needs before.needs.size value [1] K [⟨5, [1]⟩] (matAlloc before value [1]) ↔
      PathsFrame ins [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1]) :=
  Iff.rfl

theorem frame_after : PathsFrame ins [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1]) :=
  ⟨by decide, fun _ hr => List.mem_singleton.1 hr ▸ ⟨_, rfl, rfl, Or.inr rfl⟩⟩

theorem frame_before : PathsFrame ins [] before := ⟨by decide, fun _ h => nomatch h⟩

/-- **A depth-1 instance through the chain.** `born_production_at 0` with the reduced obligation: the cycle's reply,
    which `CycleBorn.born_cycle` derived by unfolding the arm by hand. -/
theorem born_cycle_chain : ReplyAt ins (shiftCounted ins.site)
    (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 6)) (EvalRec.demandNeedRecursive evalUnbounded 6)
    (fun _ _ _ => True) [⟨5, [1]⟩] (matAlloc before value [1]) :=
  born_production_at 0 before value [1] _ [] rfl frame_before ((cycle_needs _).2 frame_after)

/-- A source naming the recorded path cell 5. -/
abbrev naming : Result := .listValue [.deferred 5]

/-- **FAILING CONTROL.** The depth-1 obligations of a source that names the record reduce to the chain's VALUE
    request for cell 5, which asks that no record names it: false. -/
theorem named_record_refused (K : CountedResult → Domain) :
    ¬ (Nested.prod (ι := ins) 1).needs before.needs.size naming [1] K [⟨5, [1]⟩] (matAlloc before naming [1]) :=
  fun h => h.1.2.2 ⟨5, [1]⟩ (List.mem_singleton_self _) rfl

end DepthOne

/-! ## 2. The tracked domain in the kernel -/

namespace TrackedBirth

open KatLang.HeapInsertionPrivatePathsRunGuards.CycleBorn (before value)
open DepthOne (frame_before frame_after)

theorem mentions_one {a : Nat} (m : Mentions (.listValue [.deferred 1]) a) : a = 1 := by
  cases m with
  | list hx hm =>
    obtain rfl := List.mem_singleton.1 hx
    cases hm
    rfl

theorem inv_before : Inv before := by
  have h1 := inv_push empty_inv (.ready (.atom 0, Result.valueCount (.atom 0))) (fun _ m => nomatch m)
  have h2 := inv_push h1 (.ready (.atom 9, Result.valueCount (.atom 9))) (fun _ m => nomatch m)
  have h3 := inv_push h2 (.ready (.atom 99, Result.valueCount (.atom 99))) (fun _ m => nomatch m)
  have h4 := inv_push h3 (.ready (.listValue [.deferred 1], Result.valueCount (.listValue [.deferred 1])))
    (fun a m => by rw [mentions_one m]; simp [EvalState.empty])
  exact h4

theorem rv_value : RV before.needs value := fun a m => by rw [mentions_one m]; decide

/-- **THE BIRTH IS TRACKED** from the state before it. -/
theorem tracked_birth : Tracked before [] [⟨5, [1]⟩] (matAlloc before value [1]) :=
  (tracked_start before).allocate value [1] rfl inv_before rv_value (fun _ h => nomatch h)

/-- Privacy at the birth: only the application names the path cell. -/
theorem birth_hidden : Hidden [⟨5, [1]⟩] (matAlloc before value [1]) := tracked_birth.hidden

/-- Provenance at the birth: source 4, path 5, application 6. -/
theorem birth_installed : Installed (matAlloc before value [1]) ⟨5, [1]⟩ :=
  tracked_birth.installed _ (List.mem_singleton_self _)

/-- The tail at its entry, over the tracked domain: the cycle, on both sides, from any tracked entry. -/
theorem tail_tracked (K : CountedResult → Domain) (past : List RunEvent)
    (htr : RunHistory before past [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1])) :
    ReplyIn (Tracked before past) ins (shiftCounted ins.site)
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) ([1].map ins.site.addr) (shiftResult ins.site value))
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) [1] value) K [⟨5, [1]⟩]
      (afterSource (matAlloc before value [1]) 4 value [1]) := by
  unfold ReplyIn
  have ho : (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) [1] value).runState
      (afterSource (matAlloc before value [1]) 4 value [1]) =
      (.error .demandCycle, afterSource (matAlloc before value [1]) 4 value [1]) := rfl
  have hp : (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) ([1].map ins.site.addr)
      (shiftResult ins.site value)).runState (embedPaths ins [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1])) =
      (.error .demandCycle, embedPaths ins [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1])) := rfl
  rw [ho, hp]
  exact ⟨⟨nofun, nofun⟩, fun _ => ⟨_, Grows.refl _ _, Nat.le_refl _, frame_after, ⟨[], htr⟩, rfl,
    fun _ e => nomatch e⟩⟩

/-- **A TRACKED REPLY AT DEPTH 1.** The born application's VALUE demand, from its birth state, keeps the run
    history from `before` at every completed exit: `born_demand_tracked` over `rest_of_tail_tracked` over the
    tracked tail. -/
theorem born_cycle_tracked : ReplyIn (Tracked before []) ins (shiftCounted ins.site)
    (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 6)) (EvalRec.demandNeedRecursive evalUnbounded 6)
    (fun _ _ _ => True) [⟨5, [1]⟩] (matAlloc before value [1]) :=
  (born_demand_tracked before [] ins [] before value [1] _ frame_before (tracked_start before) rfl inv_before
    rv_value (fun _ h => nomatch h)
    (fun past htr => rest_of_tail_tracked before past ins [] before value [1] _ frame_before (fun _ h => nomatch h)
      rv_value (fun _ h => nomatch h) ⟨[], htr⟩ (tail_tracked _))).2

/-- A cell naming the record. -/
def unhiding : NeedCell := readyCell (.deferred 5)

/-- The provenance pass's invariant allows this push whenever it holds at the birth state. -/
theorem extension_keeps_inv (h : VerdictProvenance.Inv (matAlloc before value [1])) :
    VerdictProvenance.Inv
      { matAlloc before value [1] with needs := (matAlloc before value [1]).needs.push unhiding } := by
  apply VerdictProvenance.inv_push h
  exact ⟨fun _ m => by cases m; decide, fun _ m => nomatch m⟩

/-- **FAILING CONTROL: THE HEAP ORDER DOES NOT KEEP PRIVACY.** From the hidden birth state, pushing a cell that names
    the record EXTENDS the heap (`VerdictProvenance.HeapExt`: every cell keeps its suspension) and keeps every
    installed triple, yet the record is no longer hidden. Neither `HeapExt` nor E-24 (viii)'s invariant excludes
    such a step; the tracked domain asks privacy of every step. -/
theorem extension_unhides :
    Hidden [⟨5, [1]⟩] (matAlloc before value [1]) ∧
    VerdictProvenance.HeapExt (matAlloc before value [1]).needs ((matAlloc before value [1]).needs.push unhiding) ∧
    ¬ Hidden [⟨5, [1]⟩] { matAlloc before value [1] with needs := (matAlloc before value [1]).needs.push unhiding } := by
  refine ⟨birth_hidden, VerdictProvenance.HeapExt.push _ _, fun h => ?_⟩
  have e := (h ⟨5, [1]⟩ (List.mem_singleton_self _)).1 7 unhiding rfl (Or.inl (Mentions.deferred 5))
  exact absurd e (by decide)

end TrackedBirth

/-! ## 3. The reply forms on the corpus -/

/-- The records observed at `s` that were born at or above `k`. -/
def bornAbove (k : Nat) (s : EvalState) : List PathCell := (observedPaths s).filter fun r => decide (k ≤ r.cell)

/-- `Installed`, decided by printed form: a Ready source before the record, the Ready path at it, the materializer
    over both after it. -/
def installedB (s : EvalState) (r : PathCell) : Bool :=
  decide (1 ≤ r.cell) &&
  (match s.needs[r.cell - 1]? with
   | some c => (match c.suspension with
     | .ready (v, n) => n == Result.valueCount v
     | _ => false)
   | none => false) &&
  (match s.needs[r.cell]? with
   | some c => reprStr c.suspension == reprStr (NeedSuspension.ready (pathValue r.visiting, 1))
   | none => false) &&
  (match s.needs[r.cell + 1]? with
   | some c => reprStr c.suspension == reprStr (matSusp (r.cell - 1) r.cell)
   | none => false)

/-- `HeapExt`, decided by printed form: every cell of `p` keeps its suspension in `q`. -/
def extendsB (p q : EvalState) : Bool :=
  decide (p.needs.size ≤ q.needs.size) && (List.range p.needs.size).all fun i =>
    reprStr ((p.needs[i]?).map (·.suspension)) == reprStr ((q.needs[i]?).map (·.suspension))

/-- `ValuePrivate`, decided. -/
def valuePrivateB (S : List PathCell) (v : Result) : Bool := S.all fun r => resultMentions r.cell v == 0

/-- A TRACKED EXIT from `prev`: records born at or above `k`, private, each with its installed triple, the heap
    extended, E-5's invariant. -/
def trackedExitB (k : Nat) (S : List PathCell) (prev s : EvalState) : Bool :=
  S.all (fun r => decide (k ≤ r.cell)) && privateOk s S && S.all (installedB s) && extendsB prev s && invOk s

/-- A completed answer at a tracked exit. A successful answer is private and address-valid. -/
def answerB {α : Type} (S : List PathCell) (s : EvalState) (o : EvalOutcome α) (val : α → Result) : Bool :=
  match o with
  | .ok v => valuePrivateB S (val v) && resultOk s.needs.size (val v)
  | .incomplete => false
  | .error _ => true

/-- The two replies of the bridge at the insertions `ιr` (read) and `ιt v` (tail), site `σ`, each over its own
    exit records, and the final comparison at `ιf`. `expected` pins the final records when given. -/
def repliesAt (ιr : Insertion) (ιt : Result → Insertion) (ιf : Insertion) (σ : Site) (read : EvalM Result)
    (tail : Result → EvalM CountedResult) (tailPlan : Result → EvalM CountedResult) (x : EvalState)
    (planned produced : EvalOutcome CountedResult × EvalState) (expected : Option (List PathCell)) : Bool :=
  let k := x.needs.size
  let r := read.runState x
  let rp := read.runState (embedPaths ιr [] x)
  let R₁ := bornAbove k r.2
  let R := bornAbove k produced.2
  invOk x &&
  -- the receiver read's reply, from no record
  reprStr rp.1 == reprStr (shiftOutcome (shiftResult σ) r.1) && insertedPathsB ιr R₁ rp.2 r.2 &&
    trackedExitB k R₁ x r.2 && answerB R₁ r.2 r.1 id &&
  -- the tail's reply, from the read's records
  (match r.1 with
   | .ok v =>
     let t := (tail v).runState r.2
     let tp := (tailPlan v).runState (embedPaths (ιt v) R₁ r.2)
     let R₂ := bornAbove k t.2
     R₁.isPrefixOf R₂ && reprStr R₂ == reprStr R && reprStr tp.1 == reprStr (shiftOutcome (shiftCounted σ) t.1) &&
       insertedPathsB (ιt v) R₂ tp.2 t.2 && trackedExitB k R₂ r.2 t.2 && answerB R₂ t.2 t.1 Prod.fst
   | .error _ => reprStr R₁ == reprStr R
   | .incomplete => false) &&
  -- the bridge's conclusion over the final records, tracked from the flight
  sameOutcome σ planned produced && insertedPathsB ιf R planned.2 produced.2 && trackedExitB k R x produced.2 &&
  answerB R produced.2 produced.1 Prod.fst &&
  (match expected with
   | some S => reprStr R == reprStr S
   | none => true)

def coreReplies (a : Nat) (shape : NeedPlan.CallShape) (receiver : Expr) (x : EvalState)
    (produced : EvalOutcome CountedResult × EvalState) (expected : Option (List PathCell)) : Bool :=
  let k := x.needs.size
  let σ : Site := ⟨k, 2⟩
  repliesAt (planInsertion k a shape.callee shape.caller shape.values .evaluating)
    (fun v => planInsertion k a shape.callee shape.caller shape.values (.completed (receiverMemo σ (.ok v))))
    (finalInsertion x a shape receiver) σ (invocationReceiverValue receiver shape.caller shape.values)
    (fun v => algorithmOfValue v (some shape.args) shape.caller shape.values)
    (fun v => algorithmOfValue (shiftResult σ v) (some shape.args) shape.caller shape.values) x
    ((ordinaryCall productionPlanRoute a shape .algorithm).runState x) produced expected

def coreParamReplies (a : Nat) (shape : NeedPlan.CallShape) (name : Ident) (x : EvalState)
    (produced : EvalOutcome CountedResult × EvalState) (expected : Option (List PathCell)) : Bool :=
  let k := x.needs.size
  let σ : Site := ⟨k, 1⟩
  match parameterAddressIn x.lexicalActivations name shape.caller with
  | none => false
  | some b =>
    let ι := paramInsertion k a shape.callee shape.caller shape.values b
    decide (b < k) &&
    repliesAt ι (fun _ => ι) ι σ (invocationReceiverValue (.param name) shape.caller shape.values)
      (fun v => algorithmOfValue v (some shape.args) shape.caller shape.values)
      (fun v => algorithmOfValue (shiftResult σ v) (some shape.args) shape.caller shape.values) x
      ((ordinaryCall productionPlanRoute a shape .algorithm).runState x) produced expected

/-- `algorithm_bridge_dot_of_repliesIn`'s replies on `target.Algorithm(args)`. -/
def dotReplies (target : Expr) (args : List Expr) (expected : Option (List PathCell) := none) : Bool :=
  let src := algoCall target args
  match supplied src with
  | none => false
  | some (a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      (match (resolveDotReceiver? target ctx).runState x with
       | (.ok alg?, _) =>
         (match selectDotEdge ctx target "Algorithm" alg? with
          | .ok (.miss .algorithm) => true
          | _ => false)
       | _ => false) &&
      coreReplies a shape target x ((reCountValueBoundary <$> evalCounted src ctx []).runState x) expected
    | _ => false

/-- `algorithm_bridge_grouped_of_repliesIn`'s replies on `(receiver.Algorithm)(args)`. -/
def groupedReplies (receiver : Expr) (args : List Expr) (expected : Option (List PathCell) := none) : Bool :=
  let f : Expr := .dotMember receiver "Algorithm" (.resolve "Algorithm") none
  let src : Expr := .call f args
  match supplied src with
  | none => false
  | some (a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      (match (withCtx (CtxMsg.call f) (algorithmIntrinsicRoute receiver ctx)).runState x with
       | (.ok true, x₁) =>
         coreReplies a shape receiver x₁ ((reCountValueBoundary <$> evalCallCountedExpr f args ctx []).runState x)
           expected
       | _ => false)
    | _ => false

/-- The parameter-receiver forms' replies (`algorithm_bridge_dot_param_of_repliesIn`,
    `algorithm_bridge_grouped_param_of_repliesIn`) on `r.Algorithm(0)` and `(r.Algorithm)(0)` with `r := arg`. -/
def paramReplies (arg : Expr) (groupedForm : Bool := false) (expected : Option (List PathCell) := none) : Bool :=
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
              coreParamReplies a shape "r" x₁
                ((reCountValueBoundary <$> evalCallCountedExpr f [.num 0] c []).runState x) expected
            | _ => false)
         else
           (match (resolveDotReceiver? (.param "r") c).runState x with
            | (.ok alg?, _) =>
              (match selectDotEdge c (.param "r") "Algorithm" alg? with
               | .ok (.miss .algorithm) => true
               | _ => false)
            | _ => false) &&
           coreParamReplies a shape "r" x ((reCountValueBoundary <$> evalCounted src c []).runState x) expected
       | _ => false)
    | _ => false

-- The corpus of `HeapInsertionPrivatePathsGuards`: 19 dot, 8 grouped and 9 parameter-receiver sources.
#guard dotCorpus.length == 19 && groupedCorpus.length == 8 && paramCorpus.length == 9
#guard dotCorpus.all fun (t, args) => dotReplies t args
#guard groupedCorpus.all fun (t, args) => groupedReplies t args
#guard paramCorpus.all fun (t, g) => paramReplies t g

-- The nested receiver and the two nested discoveries, in all four forms, with the records expected there.
#guard dotReplies nestedEq [.num 0] (some (nestedRecords 1)) && groupedReplies nestedEq [.num 0] (some (nestedRecords 1))
#guard paramReplies nestedEq false (some (nestedRecords 2)) && paramReplies nestedEq true (some (nestedRecords 2))
#guard dotReplies discEq [.num 0] (some discRecords) && groupedReplies discEq [.num 0] (some discRecords)
#guard paramReplies discEq false (some (shiftRecords 1 discRecords)) &&
  paramReplies discEq true (some (shiftRecords 1 discRecords))
#guard dotReplies deepDiscEq [.num 0] (some deepDiscRecords) && groupedReplies deepDiscEq [.num 0] (some deepDiscRecords)
#guard paramReplies deepDiscEq false (some (shiftRecords 1 deepDiscRecords)) &&
  paramReplies deepDiscEq true (some (shiftRecords 1 deepDiscRecords))

-- FAILING CONTROLS. The wrong records fail.
#guard !dotReplies deepDiscEq [.num 0] (some (deepDiscRecords.filter fun r => r.visiting.length < 2))
-- An unfinished reply is outside the completed-run decider.
#guard !answerB [] EvalState.empty (.incomplete) (id : Result → Result)
-- A pushed cell naming a record breaks privacy at the same heap order; a lost source breaks the installed triple.
open KatLang.HeapInsertionPrivatePathsRunGuards.CycleBorn (before value) in
#guard
  let born := matAlloc before value [1]
  let pushed : EvalState := { born with needs := born.needs.push TrackedBirth.unhiding }
  let lost : EvalState := { born with needs := born.needs.set! 4 { suspension := .collector [] } }
  trackedExitB 4 [⟨5, [1]⟩] before born && extendsB born pushed && !trackedExitB 4 [⟨5, [1]⟩] before pushed &&
    installedB born ⟨5, [1]⟩ && !installedB lost ⟨5, [1]⟩

/-! ## 4. Axiom audit -/

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.RunHistory.ofPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.RunHistory.ofPath

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.RunHistory.facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.RunHistory.facts

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.born_demand_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.born_demand_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.rest_of_tail_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.rest_of_tail_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.demandReq_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.demandReq_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.sourceReq_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.sourceReq_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.algorithm_core_bridge_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.algorithm_core_bridge_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_dot_of_replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_dot_of_replies

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_grouped_of_replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_grouped_of_replies

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.algorithm_core_bridge_param_of_replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.algorithm_core_bridge_param_of_replies

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_dot_param_of_replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_dot_param_of_replies

/-- info: 'KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_grouped_param_of_replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsReplies.algorithm_bridge_grouped_param_of_replies

/-- info: 'KatLang.HeapInsertionPrivatePathsRepliesGuards.DepthOne.born_cycle_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms DepthOne.born_cycle_chain

/-- info: 'KatLang.HeapInsertionPrivatePathsRepliesGuards.DepthOne.named_record_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms DepthOne.named_record_refused

/-- info: 'KatLang.HeapInsertionPrivatePathsRepliesGuards.TrackedBirth.born_cycle_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TrackedBirth.born_cycle_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsRepliesGuards.TrackedBirth.extension_unhides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TrackedBirth.extension_unhides

end KatLang.HeapInsertionPrivatePathsRepliesGuards
