import KatLangArityLaws.LazyStepVerdicts

open KatLang

/-!
# Guards: the producer's filter marker forms and the verdict law (ledger E-24 (viii))

`LazyStepVerdicts.lean` proves that a completed `keptBuiltin` or `takenBuiltin` step is a Boolean at count one for
every recursive answer. These guards run the compiled evaluator:

* THE PRODUCER CENSUS. Public runs (`runResultWithState`) of four pipelines, read whole: every `keptBuiltin`
  application the run allocated has one of the two marker forms. Over known positions the marker is a Ready number,
  the offset is that same cell and the source is the stage's Ready empty pending list. Over a pending list the marker
  is the verdict cell of the (item, verdict) pair at the recorded offset in the Ready source (a `keptBuiltin`
  application, or a `takenBuiltin` one after `take`). Every completed verdict memo here is a Boolean at count one.
* THE SYNTHETIC BOUNDARY. A host-built heap with the NUMBER 5 in a verdict cell: discovery refuses it as a
  non-Boolean verdict, while a `keptBuiltin` step holding that cell as its marker reads it as a known index and admits
  the candidate. A rejected Boolean marker reads no item. A `takenBuiltin` step refuses the number as its own verdict.
* AN ARBITRARY RECURSIVE ANSWER. Production except that every `evalFilterCounted` answers `(42, 1)`: the verdict is
  still a Boolean at count one, and its content differs from production's.

The census observes these four runs; `LazyVerdictReachable` proves the heap-level statement for every reachable
state, and `LazyVerdictReachableGuards` runs its executable form on more programs.
-/

namespace KatLang.LazyStepVerdictsGuards

def lst (xs : List Expr) : Expr := .listLiteral xs
def dot (target : Expr) (name : String) (args : Option (List Expr) := none) : Expr := .dotCall target name args
/-- `{n => body}`. -/
def block (body : Expr) : Expr := .algorithmExpr (alg ["n"] [] [] [body])
def n : Expr := .param "n"
def gt (a b : Expr) : Expr := .comparison a [{ op := .gt, operand := b }]
def lt (a b : Expr) : Expr := .comparison a [{ op := .lt, operand := b }]
def times10 : Expr := block (.binary .mul n (.num 10))
def oneTwoThree : Expr := lst [.num 1, .num 2, .num 3]

/-! ## The producer census -/

/-- The marker form of one `keptBuiltin` application. -/
inductive MarkerForm
  /-- A Ready number, the offset the same cell, the source the Ready empty pending list. -/
  | known (index : Nat)
  /-- The source candidate at this offset supplies its `keptBuiltin` verdict cell. -/
  | pendingKept (offset : Nat)
  /-- The same with a `takenBuiltin` verdict cell. -/
  | pendingTaken (offset : Nat)
  | other
  deriving BEq, Repr

def suspensionAt (s : EvalState) (i : Nat) : Option NeedSuspension := (s.needs[i]?).map (·.suspension)

def readyIndex? (s : EvalState) (i : Nat) : Option Nat :=
  match suspensionAt s i with
  | some (.ready (.atom (.ofNat index), 1)) => some index
  | _ => none

def readyCandidates (s : EvalState) (i : Nat) : Option (List (Nat × Nat)) :=
  match suspensionAt s i with
  | some (.ready (.pendingList cs, 1)) => some cs
  | _ => none

def markerForm (s : EvalState) : NeedSuspension → Option MarkerForm
  | .applied (.builtin .keptBuiltin) [_, (item, _), (marker, _), (source, _), (offset, _)] _ _ _ =>
    some <| match readyCandidates s source, readyIndex? s offset with
      | some [], some i => if offset == marker then .known i else .other
      | some cs, some i =>
        if cs[i]? != some (item, marker) then .other
        else match suspensionAt s marker with
        | some (.applied (.builtin .keptBuiltin) _ _ _ _) => .pendingKept i
        | some (.applied (.builtin .takenBuiltin) _ _ _ _) => .pendingTaken i
        | _ => .other
      | _, _ => .other
  | .applied (.builtin .keptBuiltin) _ _ _ _ => some .other
  | _ => none

/-- The marker forms of a heap's `keptBuiltin` applications, in address order. -/
def forms (s : EvalState) : List MarkerForm := s.needs.toList.filterMap fun c => markerForm s c.suspension

/-- The completed outcomes of a heap's `keptBuiltin` and `takenBuiltin` applications. -/
def verdictMemos (s : EvalState) : List (Except Error CountedResult) :=
  s.needs.toList.filterMap fun c =>
    match c.suspension, c.state with
    | .applied (.builtin .keptBuiltin) _ _ _ _, .completed o => some o
    | .applied (.builtin .takenBuiltin) _ _ _ _, .completed o => some o
    | _, _ => none

def isVerdict : Except Error CountedResult → Bool
  | .ok (.bool _, 1) => true
  | _ => false

/-- One public run read whole: its value, its marker forms, and its completed verdicts, all Booleans at count one. -/
def census (row : Expr) (value : Result) (expected : List MarkerForm) (completed : Nat) : Bool :=
  match runResultWithState (.algorithmExpr (algPrivate [] [] [] [row])) with
  | .ok (v, s) =>
    v == value && forms s == expected && (verdictMemos s).length == completed && (verdictMemos s).all isVerdict
  | _ => false

def atoms (xs : List Int) : Result := .listValue (xs.map Result.atom)

-- `[1, 2, 3].filter{n > 1}.filter{n < 3}`: three numeric markers, then three source verdict cells.
#guard census (dot (dot oneTwoThree "filter" (some [block (gt n (.num 1))])) "filter" (some [block (lt n (.num 3))]))
  (atoms [2]) [.known 0, .known 1, .known 2, .pendingKept 0, .pendingKept 1, .pendingKept 2] 6
-- `[1, 2, 3].filter{n > 1}.map{n * 10}.filter{n < 30}`: `map` keeps the source verdict cells.
#guard census (dot (dot (dot oneTwoThree "filter" (some [block (gt n (.num 1))])) "map" (some [times10])) "filter"
    (some [block (lt n (.num 30))]))
  (atoms [20]) [.known 0, .known 1, .known 2, .pendingKept 0, .pendingKept 1, .pendingKept 2] 6
-- `[1, 2, 3].filter{n > 1}.take(1).filter{n > 0}`: the markers are `take` verdict cells; the full quota leaves the
-- last source verdict undemanded (8 of 9 verdicts complete).
#guard census (dot (dot (dot oneTwoThree "filter" (some [block (gt n (.num 1))])) "take" (some [.num 1])) "filter"
    (some [block (gt n (.num 0))]))
  (atoms [2]) [.known 0, .known 1, .known 2, .pendingTaken 0, .pendingTaken 1, .pendingTaken 2] 8
-- `[1, 2, 3].map{n * 10}.filter{n > 10}`: a `map` over known positions keeps them known.
#guard census (dot (dot oneTwoThree "map" (some [times10])) "filter" (some [block (gt n (.num 10))]))
  (atoms [20, 30]) [.known 0, .known 1, .known 2] 3

/-! ## The synthetic boundary: a number in a verdict cell -/

def readyCell (v : Result) : NeedCell := { suspension := .ready (v, Result.valueCount v) }
def cellArg (a : Nat) : ResolvedArgumentAlgorithm := { need := a }
def blockCell (a : Algorithm) : NeedCell := { suspension := .expression (.algorithmExpr a) EvalCtx.empty [] }

/-- 0 an item `7`, 1 the NUMBER `5` where a verdict belongs, 2 the verdict `false`, 3 an empty pending source, 4 an
    item whose VALUE fails (`1 / 0`), 5 the number `1`, 6 the predicate `n > 0`, 7 the predicate `n < 0`. -/
def hostHeap : EvalState :=
  { needs := #[readyCell (.atom 7), readyCell (.atom 5), readyCell (.bool false), readyCell (.pendingList []),
      { suspension := .expression (.binary .div (.num 1) (.num 0)) EvalCtx.empty [] }, readyCell (.atom 1),
      blockCell (alg ["n"] [] [] [gt n (.num 0)]), blockCell (alg ["n"] [] [] [lt n (.num 0)])] }

def positive : ResolvedArgumentAlgorithm := cellArg 6
def negative : ResolvedArgumentAlgorithm := cellArg 7

def keptOn (rec : EvalRec) (predicate : ResolvedArgumentAlgorithm) (marker item : Nat) :
    EvalOutcome CountedResult × EvalState :=
  (evalStep rec (.applyBuiltinCounted .keptBuiltin
    [predicate, cellArg item, cellArg marker, cellArg 3, cellArg marker] EvalCtx.empty [])).runState hostHeap

def takenOn (own : Nat) : EvalOutcome CountedResult :=
  ((evalUnbounded (.applyBuiltinCounted .takenBuiltin [cellArg 5, cellArg own, cellArg 3, cellArg 5]
    EvalCtx.empty [])).runState hostHeap).1

def ok (v : CountedResult) : EvalOutcome CountedResult := .ok v

/-- Count the result of applying a real filter to the forged pending source. The filter producer
    uses the source candidate's verdict cell as its marker. -/
def countFilteredHost : EvalM CountedResult := do
  let source ← readyNeed (.pendingList [(0, 1)], 1)
  let predicate ← supplyNeed (block (gt n (.num 0))) EvalCtx.empty []
  let filtered ← applyBuiltinCounted .filterBuiltin [cellArg source, cellArg predicate] EvalCtx.empty []
  let output ← readyNeed filtered
  applyBuiltinCounted .countBuiltin [cellArg output] EvalCtx.empty []

-- Discovery over the candidate `(0, 1)` refuses the number as a verdict.
#guard reprStr ((LazyList.positions (EvalRec.demandNeedRecursive evalUnbounded) none [(0, 1)]).runState hostHeap).1 ==
  reprStr (EvalOutcome.error (.typeMismatch
    "filter predicate result must be a Boolean value (true or false), but was numeric value 5") : EvalOutcome (List Result))
-- As a marker the same cell is a known index: the candidate is admitted, its item read and the predicate invoked.
#guard reprStr (countFilteredHost.runState hostHeap).1 == reprStr (ok (.atom 1, 1))
#guard reprStr (keptOn evalUnbounded positive 1 4).1 == reprStr (EvalOutcome.error .divByZero : EvalOutcome CountedResult)
-- A rejected Boolean marker reads no item: the failing item cell stays suspended.
#guard reprStr (keptOn evalUnbounded positive 2 4).1 == reprStr (ok (.bool false, 1)) &&
  reprStr (((keptOn evalUnbounded positive 2 4).2.needs[4]?).map (·.state)) == reprStr (some NeedState.suspended)
-- A `take` step refuses the number as its own verdict and passes a Boolean on below the quota.
#guard reprStr (takenOn 1) == reprStr (EvalOutcome.error (.typeMismatch
  "filter predicate result must be a Boolean value (true or false), but was numeric value 5") : EvalOutcome CountedResult)
#guard reprStr (takenOn 2) == reprStr (ok (.bool false, 1))

/-! ## An arbitrary recursive answer -/

/-- Production, except that every filter callback run answers the number `42`. -/
def oddRec : EvalRec := fun c =>
  match c with
  | .evalFilterCounted _ _ _ _ _ => (pure (Result.atom 42, 1) : EvalM CountedResult)
  | c => evalUnbounded c

-- Still a Boolean at count one; production rejects `7` by `n < 0`, the odd answer is read as "kept".
#guard reprStr (keptOn evalUnbounded negative 1 0).1 == reprStr (ok (.bool false, 1))
#guard reprStr (keptOn oddRec negative 1 0).1 == reprStr (ok (.bool true, 1))

/-! ## Axiom audit -/

/-- info: 'KatLang.LazyStepVerdicts.kept_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyStepVerdicts.kept_verdict

/-- info: 'KatLang.LazyStepVerdicts.taken_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyStepVerdicts.taken_verdict

/-- info: 'KatLang.LazyStepVerdicts.kept_verdict_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyStepVerdicts.kept_verdict_production

/-- info: 'KatLang.LazyStepVerdicts.taken_verdict_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyStepVerdicts.taken_verdict_production

/-- info: 'KatLang.LazyStepVerdicts.kept_verdict_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyStepVerdicts.kept_verdict_fuel

/-- info: 'KatLang.LazyStepVerdicts.taken_verdict_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyStepVerdicts.taken_verdict_fuel

end KatLang.LazyStepVerdictsGuards
