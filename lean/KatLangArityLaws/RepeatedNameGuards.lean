import KatLangArityLaws.RepeatedNameLaws

open KatLang KatLang.RepeatedNameLaws

/-!
# Executable guards for the repeated-name group laws (NEED-04, Option C)

Concrete witnesses for `KatLangArityLaws/RepeatedNameLaws.lean`: structural value equality and
the emitted count, the optional-callable trap, a mixture refused in either order whatever the
VALUEs are, two references to one callable compared by identity alone, first-contribution
selection, the reference-group VALUE boundary of permutation, the failure-category witness, and
the production binder agreeing with the pure fold on real heaps — reference cells included, whose
VALUE the binder never demands. Three LOCAL negative controls (`gfoldMixing`, `gfoldKeepLast`,
`gfoldValueChecked`) are the mutations the laws exclude; each guard below that names one shows the
observable it would change. Executable checks, not theorems.
-/

namespace KatLang.RepeatedNameGuards

/-! ## Value equality is structural and counts the emitted count -/

/-- info: 'KatLang.Result.beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Result.beq

#guard (Result.listValue [.atom 1] == Result.listValue [.atom 1])
#guard !(Result.listValue [.atom 1] == Result.sequenceValue [.atom 1])
#guard !(Result.listValue [] == Result.sequenceValue [])
#guard !(Result.callRef 3 == Result.argView 3)
#guard (Result.sequenceValue [.listValue [.str "a"], .bool true] ==
  Result.sequenceValue [.listValue [.str "a"], .bool true])
#guard !(Result.sequenceValue [.atom 1, .atom 2] == Result.sequenceValue [.atom 2, .atom 1])
-- Equal displayed value, different emitted count: unequal contributions.
#guard !(((Result.atom 1, 1) : CountedResult) == (Result.atom 1, 2))

/-! ## Contributions -/

def mapA : Algorithm := .builtin .mapBuiltin
def filterA : Algorithm := .builtin .filterBuiltin
def one : CountedResult := (.atom 1, 1)
def two : CountedResult := (.atom 2, 1)
def c (a : Nat) (cal : Option Algorithm) (v : CountedResult := one) : Contribution := ⟨a, v, cal⟩

def run (cs : List Contribution) : Except Conflict GState := gfold {} cs

def isCallableConflict : Except Conflict GState → Bool
  | .error .callable => true
  | _ => false

def isValueConflict : Except Conflict GState → Bool
  | .error .value => true
  | _ => false

def isMixedConflict : Except Conflict GState → Bool
  | .error .mixed => true
  | _ => false

def isOk : Except Conflict GState → Bool
  | .ok _ => true
  | _ => false

/-- The representative's address. -/
def repAt : Except Conflict GState → Option Nat
  | .ok g => g.rep.map Contribution.address
  | _ => none

/-- The representative's counted VALUE. -/
def repValue : Except Conflict GState → Option CountedResult
  | .ok g => g.rep.map Contribution.value
  | _ => none

/-! ## The optional-callable trap -/

-- A value-only contribution between two different identities cannot hide their conflict, in any
-- position: the group never binds. Which refusal is reached first follows the written order — the
-- value-only contribution is itself refused by a callable group, and refuses one.
#guard isMixedConflict (run [c 0 (some mapA), c 1 none, c 2 (some filterA)])
#guard isMixedConflict (run [c 1 none, c 0 (some mapA), c 2 (some filterA)])
#guard isCallableConflict (run [c 0 (some mapA), c 2 (some filterA), c 1 none])
-- Nor can it sit between two references to ONE callable.
#guard isMixedConflict (run [c 0 (some mapA), c 1 none, c 2 (some mapA)])

/-! ## A mixture is refused in either order, whatever the VALUEs are -/

/-- NEGATIVE CONTROL: the superseded MIXING rule — a contribution of the opposite kind joins the
    group when its counted VALUE equals the representative's. -/
def gstepMixing (g : GState) (x : Contribution) : Except Conflict GState :=
  match gstep g x with
  | .error .mixed =>
    if (g.rep.map (fun r => r.value == x.value)).getD true then .ok g else .error .value
  | other => other

def gfoldMixing (g : GState) : List Contribution → Except Conflict GState
  | [] => .ok g
  | x :: xs =>
    match gstepMixing g x with
    | .error e => .error e
    | .ok next => gfoldMixing next xs

-- A reference and a value-only contribution of the SAME counted VALUE: the fold refuses the
-- mixture in either order (`gfold_mixture_is_refused`), the mixing rule accepts both.
#guard isMixedConflict (run [c 0 (some mapA) one, c 1 none one])
#guard isMixedConflict (run [c 1 none one, c 0 (some mapA) one])
#guard isOk (gfoldMixing {} [c 0 (some mapA) one, c 1 none one])
#guard isOk (gfoldMixing {} [c 1 none one, c 0 (some mapA) one])
-- …and with different VALUEs the refusal is still the mixture, not a VALUE comparison.
#guard isMixedConflict (run [c 0 (some mapA) one, c 1 none two])
#guard isMixedConflict (run [c 1 none two, c 0 (some mapA) one])
-- At three occurrences the mixture is refused where it is reached, in every position.
#guard isMixedConflict (run [c 0 none one, c 1 none one, c 2 (some mapA) one])
#guard isMixedConflict (run [c 0 (some mapA) one, c 1 (some mapA) one, c 2 none one])
#guard isMixedConflict (run [c 0 none one, c 2 (some mapA) one, c 1 none one])

/-! ## Two references to one callable compare identity alone -/

/-- NEGATIVE CONTROL: a fold that also compares the completed VALUEs of two references to one
    callable. -/
def gstepValueChecked (g : GState) (x : Contribution) : Except Conflict GState :=
  match gstep g x with
  | .ok next =>
    if (g.rep.map (fun r => r.value == x.value)).getD true then .ok next else .error .value
  | other => other

def gfoldValueChecked (g : GState) : List Contribution → Except Conflict GState
  | [] => .ok g
  | x :: xs =>
    match gstepValueChecked g x with
    | .error e => .error e
    | .ok next => gfoldValueChecked next xs

-- Two references of ONE identity with DIFFERENT completed VALUEs (1 and 2): the fold accepts them
-- in either order (`gfold_same_identity_ignores_value`), the VALUE-checking control refuses.
#guard isOk (run [c 0 (some mapA) one, c 1 (some mapA) two])
#guard isOk (run [c 1 (some mapA) two, c 0 (some mapA) one])
#guard isValueConflict (gfoldValueChecked {} [c 0 (some mapA) one, c 1 (some mapA) two])
-- Value-only contributions ARE compared by counted VALUE.
#guard isValueConflict (run [c 0 none one, c 1 none two])
#guard isOk (run [c 0 none one, c 1 none one, c 2 none one])

/-! ## The first contribution is the representative -/

/-- NEGATIVE CONTROL: a fold that keeps the LAST contribution. -/
def gfoldKeepLast (g : GState) : List Contribution → Except Conflict GState
  | [] => .ok g
  | x :: xs =>
    match gstep g x with
    | .error e => .error e
    | .ok next => gfoldKeepLast { next with rep := some x } xs

#guard repAt (run [c 0 (some mapA), c 1 (some mapA), c 2 (some mapA)]) == some 0
#guard repAt (gfoldKeepLast {} [c 0 (some mapA), c 1 (some mapA), c 2 (some mapA)]) == some 2
-- No callable anywhere: the first contribution too.
#guard repAt (run [c 3 none, c 1 none, c 2 none]) == some 3
#guard repAt (gfoldKeepLast {} [c 3 none, c 1 none, c 2 none]) == some 2

/-! ## Permutation of one name's contributions -/

-- The representative's ADDRESS follows the written order.
#guard repAt (run [c 0 none, c 1 none]) == some 0
#guard repAt (run [c 1 none, c 0 none]) == some 1
#guard repAt (run [c 0 (some mapA), c 1 (some mapA)]) == some 0
#guard repAt (run [c 1 (some mapA), c 0 (some mapA)]) == some 1
-- A VALUE group keeps the counted VALUE in every order
-- (`gfold_perm_preserves_value_of_value_group`).
#guard match run [c 0 none, c 1 none, c 2 none], run [c 2 none, c 0 none, c 1 none] with
  | .ok g, .ok g' => repAt (.ok g) == some 0 && repAt (.ok g') == some 2 &&
      repValue (.ok g) == repValue (.ok g')
  | _, _ => false
-- A REFERENCE group need not: one identity, completed VALUEs 1 and 2 — both orders succeed,
-- binding representatives of different VALUEs (the `Coherent` premise is necessary).
#guard repValue (run [c 0 (some mapA) one, c 1 (some mapA) two]) == some one
#guard repValue (run [c 1 (some mapA) two, c 0 (some mapA) one]) == some two
-- Satisfiability is permutation invariant, incompatible combinations included.
#guard isValueConflict (run [c 0 none, c 1 none (.atom 1, 2)])
#guard isValueConflict (run [c 1 none (.atom 1, 2), c 0 none])
#guard isMixedConflict (run [c 0 (some mapA), c 1 none])
#guard isMixedConflict (run [c 1 none, c 0 (some mapA)])

-- FAILURE CATEGORIES ARE NOT: the same contributions reach a different first refusal under
-- permutation (cf. `CoreTests.ModelC.mixedRepeatedConflicts`).
#guard isCallableConflict (run [c 0 (some mapA), c 1 (some filterA), c 2 none two])
#guard isMixedConflict (run [c 2 none two, c 0 (some mapA), c 1 (some filterA)])
#guard isValueConflict (run [c 2 none two, c 3 none one, c 0 (some mapA)])
#guard isMixedConflict (run [c 2 none two, c 0 (some mapA), c 3 none one])

/-! ## The production binder computes the fold (real heaps) -/

def heap (vs : List CountedResult) : EvalState :=
  { needs := (vs.map fun v => ({ suspension := .ready v } : NeedCell)).toArray }

def channels : NeedChannels := ⟨demandNeed, projectNeedCallable⟩

/-- The stable observation of a Ready heap: its counted values, no callable identity. -/
def obsOf (vs : List CountedResult) (a : Nat) : CountedResult × Option Algorithm :=
  ((vs[a]?).getD (.atom 0, 0), none)

def flat (names : List Ident) : List NeedPattern := names.map (fun n => NeedPattern.bind n)

def agrees (names : List Ident) (vs : List CountedResult) : Bool :=
  let cells := List.range vs.length
  let production := ((bindNeedPatterns channels (flat names) cells).runState (heap vs)).1
  let pure := (flatBind (obsOf vs) (needRepeatedNames (flat names)) false {} (names.zip cells)).map
    (Option.map NeedBindState.bound)
  match production, pure with
  | .ok (some e1), .ok (some e2) => e1 == e2
  | .ok none, .ok none => true
  | .error e1, .error e2 => reprStr e1 == reprStr e2
  | _, _ => false

#guard agrees ["x", "y", "x"] [one, two, one]
#guard agrees ["x", "y", "x"] [one, two, (.atom 1, 2)]
#guard agrees ["x", "x", "x"] [one, one, one]
#guard agrees ["x", "y", "y", "x"] [one, two, two, (.atom 3, 1)]
-- …and the production binding of a compatible repeated name keeps its FIRST cell.
#guard match ((bindNeedPatterns channels (flat ["x", "y", "x"]) [0, 1, 2]).runState
    (heap [one, two, one])).1 with
  | .ok (some env) => lookupAssoc "x" env == some 0 && lookupAssoc "y" env == some 1
  | _ => false

/-- A supplied written reference to a builtin (resolved under the prelude, as a run root is), a
    failing computed expression and a Ready number. -/
def preludeCtx : EvalCtx := { callStack := [preludeAlg] }
def refCell (name : String) : NeedCell := { suspension := .expression (.resolve name) preludeCtx [] }
def failingCell : NeedCell := { suspension := .expression (.binary .div (.num 1) (.num 0)) EvalCtx.empty [] }
def readyCell (v : CountedResult) : NeedCell := { suspension := .ready v }
def cellHeap (cells : List NeedCell) : EvalState := { needs := cells.toArray }
def suspendedAt (s : EvalState) (address : Nat) : Bool :=
  match s.needs[address]?.map (·.state) with
  | some NeedState.suspended => true
  | _ => false

def mixMessage : String := "Repeated bind equality cannot mix a callable identity with a value"
def identityMessage : String := "Repeated bind equality requires the same callable identity"

-- A REFERENCE GROUP on a real heap: two supplied references to the same builtin bind by identity
-- alone — neither cell's VALUE is demanded, both stay suspended — and the first one is bound.
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1]).runState (cellHeap [refCell "map", refCell "map"]) with
  | (.ok (some env), s) => lookupAssoc "x" env == some 0 && suspendedAt s 0 && suspendedAt s 1
  | _ => false
-- Different builtin references conflict by identity, before any VALUE demand.
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1]).runState (cellHeap [refCell "map", refCell "filter"]) with
  | (.error (.typeMismatch message), s) => message == identityMessage && suspendedAt s 0 && suspendedAt s 1
  | _ => false
-- A failing computed expression is value-only: its own VALUE is demanded and its failure is final.
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1]).runState (cellHeap [failingCell, failingCell]) with
  | (.error .divByZero, _) => true
  | _ => false
-- A MIXTURE, reference first: the value-only occurrence is refused right after its projection —
-- its failing VALUE is never demanded, and neither is the reference's.
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1]).runState (cellHeap [refCell "map", failingCell]) with
  | (.error (.typeMismatch message), s) => message == mixMessage && suspendedAt s 0 && suspendedAt s 1
  | _ => false
-- A MIXTURE, value first: the first occurrence's VALUE is demanded at its turn (and its failure is
-- final, before the reference is inspected)…
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1]).runState (cellHeap [failingCell, refCell "map"]) with
  | (.error .divByZero, s) => suspendedAt s 1
  | _ => false
-- …and after a successful one, the reference is refused with no VALUE demand of its own.
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1]).runState (cellHeap [readyCell one, refCell "map"]) with
  | (.error (.typeMismatch message), s) => message == mixMessage && suspendedAt s 1
  | _ => false
-- In a clause family a mixture is a non-match, with the same demands.
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1] true).runState (cellHeap [refCell "map", failingCell]) with
  | (.ok none, s) => suspendedAt s 0 && suspendedAt s 1
  | _ => false
#guard match (bindNeedPatterns channels (flat ["x", "x"]) [0, 1] true).runState (cellHeap [readyCell one, refCell "map"]) with
  | (.ok none, s) => suspendedAt s 1
  | _ => false
-- An intervening name does not join the group: `x, y, x` over reference, failing value, reference.
#guard match (bindNeedPatterns channels (flat ["x", "y", "x"]) [0, 1, 2]).runState
    (cellHeap [refCell "map", failingCell, refCell "map"]) with
  | (.ok (some env), s) => lookupAssoc "x" env == some 0 && lookupAssoc "y" env == some 1 &&
      suspendedAt s 0 && suspendedAt s 1 && suspendedAt s 2
  | _ => false

end KatLang.RepeatedNameGuards
