import KatLangArityLaws.CellInputsErasure
import KatLangArityLaws.BreakpointReplay

/-!
# Retained-cell erasure at recursive requests (ledger E-31)

The evaluator's ordered body (`EvaluatorDialogue.body`) is shared. At a request the compatibility
interpreter presents the old record representation to the child, then resumes the continuation with
the erasure of the child's actual answer. At a return it reconstructs the old state. This is the
unique consistent reconstruction: for the frozen record operations, `Corresponds.derived` proves
that it gives the state and outcome of the old operation, including on failure.

The interpreter tests the original breakpoint and records the old entry *before* entering each
body. The correspondence below is an equality of ordered entries and answers for every fuel,
including early stops. Its domain for arbitrary old predicates is consistent states. The shared
body is production code; the comparison of the surrounding body definitions to the historical
revision is the source audit in E-31.
-/

namespace KatLang.CellInputsErasure
open EvaluatorDialogue

structure LegacyEntry where
  fuel : Nat
  call : EvalCall
  state : LegacyEvalState

def deriveEntry (e : Entry) : LegacyEntry := ⟨e.fuel, e.call, withLeastState e.state⟩

structure LegacyHistory (α : Type) where
  entries : List LegacyEntry
  answer : Except Error α × LegacyEvalState

def deriveHistory (h : History α) : LegacyHistory α :=
  ⟨h.entries.map deriveEntry, h.answer.1, withLeastState h.answer.2⟩

/-- Continue only after a completed child. The next request can depend on both its value or
    error and the state it left. -/
def walkLegacy (child : (c : EvalCall) → LegacyEvalState → LegacyHistory c.Ret) :
    Dialogue α → LegacyHistory α
  | .done (o, s) => ⟨[], o, withLeastState s⟩
  | .ask c s k =>
    let h := child c (withLeastState s)
    if h.answer.1.isIncomplete then ⟨h.entries, .error .fuelExhausted, h.answer.2⟩
    else
      let next := walkLegacy child (k (eraseAnswer h.answer))
      ⟨h.entries ++ next.entries, next.answer⟩

private theorem walkLegacy_agrees (d : Dialogue α)
    (old : (c : EvalCall) → LegacyEvalState → LegacyHistory c.Ret)
    (new : (c : EvalCall) → EvalState → History c.Ret)
    (h : ∀ c s, old c (withLeastState s) = deriveHistory (new c s)) :
    walkLegacy old d = deriveHistory (d.walk new) := by
  induction d with
  | done r => cases r; rfl
  | ask c s k ih =>
    simp only [walkLegacy, Dialogue.walk, History.continueWith, h, deriveHistory, eraseAnswer,
      erase_withLeastState]
    split
    · rfl
    · simp only [ih, deriveHistory, List.map_append]

noncomputable def legacyHistory (stop : EvalCall → LegacyEvalState → Bool) :
    (n : Nat) → (c : EvalCall) → LegacyEvalState → LegacyHistory c.Ret
  | 0, _, _ => ⟨[], .error .fuelExhausted, {}⟩
  | Nat.succ n, c, s =>
    let entry : LegacyEntry := ⟨n + 1, c, s⟩
    if stop c s then ⟨[entry], .error .fuelExhausted, {}⟩
    else
      let h := walkLegacy (legacyHistory stop n) (body c s.erase)
      ⟨entry :: h.entries, if h.answer.1.isIncomplete then (.error .fuelExhausted, {}) else h.answer⟩

/-- Recursive calls, their fuel, all entry states, and the final outcome and state correspond
    in order, even when the breakpoint reads the historical minimum. -/
theorem legacyHistory_agrees (stop : EvalCall → LegacyEvalState → Bool) (n : Nat) (c : EvalCall)
    (s : LegacyEvalState) (hs : s.Consistent) :
    legacyHistory stop n c s = deriveHistory (history (translateStop stop) n c s.erase) := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    have child := fun c t => ih c (withLeastState t) (withLeastState_consistent t)
    simp only [erase_withLeastState] at child
    simp only [legacyHistory, history, translateStop_agrees stop c s hs]
    have entry := (consistent_state_iff_derived s).mp hs
    split
    · simp only [deriveHistory, deriveEntry, List.map_cons, List.map_nil, entry]
      rfl
    · rw [walkLegacy_agrees _ _ _ child]
      simp only [deriveHistory, History.enter, deriveEntry, List.map_cons, entry]
      split <;> simp only [*] <;> rfl

/-- The breakpoint evaluator itself returns the old interpreter's erased answer, for success,
    failure, an exhausted budget and the first matching request. -/
theorem legacyReplay_answer (stop : EvalCall → LegacyEvalState → Bool) (n : Nat) (c : EvalCall)
    (s : LegacyEvalState) (hs : s.Consistent) :
    eraseAnswer (legacyHistory stop n c s).answer =
      (BreakpointReplay.openBreakAt (translateStop stop) n c).runState s.erase := by
  rw [legacyHistory_agrees stop n c s hs, ← BreakpointReplay.history_answer]
  simp only [deriveHistory, eraseAnswer, erase_withLeastState]

/-- With no breakpoint, the ordered compatibility interpreter gives the production fuel
    evaluator's value or error and its complete final state under erasure. -/
theorem legacyHistory_evalFuel (n : Nat) (c : EvalCall) (s : LegacyEvalState) (hs : s.Consistent) :
    eraseAnswer (legacyHistory (fun _ _ => false) n c s).answer = (evalFuel n c).runState s.erase := by
  rw [legacyReplay_answer _ n c s hs]
  exact congrArg (fun rec : EvalRec => (rec c).runState s.erase) (BreakpointReplay.openBreakAt_never n)

end KatLang.CellInputsErasure
