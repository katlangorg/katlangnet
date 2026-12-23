import Proofs.EmptyCall

/-! The only two operand shapes. Explicit spreads run the written expression during formation. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

variable (w : Invocation)

def operand (a : syntax.Argument) := termExpr w.text a.expression.term

def writtenSlot (e : Expr) := NeedSupply.slot evalSupplySpread w.caller [] e

inductive Operand (w : Invocation) : Expr → Prop where
  | literal (l : syntax.Literal) : Operand w (atomExpr l)
  | call : Operand w (.call w.fn [])

variable {w} {a : syntax.Argument} {e : Expr} {s t : EvalState} {x : evaluation.Item}

theorem as_operand (mem : a ∈ w.app.arguments.val) :
    w.Operand (w.operand a) := by
  have h := w.ready.source.args a mem
  unfold operand
  cases eq : a.expression.term with
  | Literal l => exact .literal l
  | Nullary n =>
    rw [termExpr,w.ready.closed.nested a mem n eq]
    exact .call
  | Reference _ => rw [eq] at h; exact False.elim h

theorem suspended (mem : a ∈ w.app.arguments.val) :
    ∃ c, evaluation.suspend a = .ok (.Ok c) := by
  have h := w.ready.source.args a mem
  cases e : a.expression.term with
  | Literal l =>
    exact ⟨.Literal (literalItem l),by simp only [evaluation.suspend,e,literal_value,Aeneas.Std.bind_ok]⟩
  | Nullary n => exact ⟨.Call a.expression.span,by simp only [evaluation.suspend,e]⟩
  | Reference _ => rw [e] at h; exact False.elim h

theorem defer (op : w.Operand e) (s : EvalState) :
    (w.writtenSlot e).runState s =
      (.ok [(s.needs.size,some e)],allocate s (.expression e w.caller [])) := by
  cases op with
  | literal l => cases l <;> rfl
  | call => rfl

theorem operand_value (op : w.Operand e)
    (h : (evalCounted e w.caller []).runState s = (.ok (counted (item x)),t)) :
    (evalSequenceSpreadOperandValue e w.caller []).runState s = (.ok (item x),t) := by
  have v : (EvalRec.eval evalUnbounded e w.caller []).runState s = (.ok (item x),t) := by
    change (evalCounted e w.caller [] >>= fun v => pure v.fst).runState s = _
    rw [bind_value h]
    rfl
  apply production_ok (.evalSequenceSpreadOperandValue e w.caller [])
  cases op with
  | literal l =>
    cases l <;> change (evalAttempt (EvalRec.eval evalUnbounded _ _ _) >>= _).runState s = _ <;>
      rw [bind_value (attempt_ok v)] <;> rfl
  | call =>
    change (evalAttempt (EvalRec.eval evalUnbounded _ _ _) >>= _).runState s = _
    rw [bind_value (attempt_ok v)]
    rfl

theorem operand_error
    (h : (evalCounted (.call w.fn []) w.caller []).runState s = (.error w.innerFailure,t)) :
    (evalSequenceSpreadOperandValue (.call w.fn []) w.caller []).runState s =
      (.error w.innerFailure,t) := by
  have bad : (EvalRec.eval evalUnbounded (.call w.fn []) w.caller []).runState s =
      (.error w.innerFailure,t) := bind_failure h (fun v => pure v.fst)
  apply production_error (.evalSequenceSpreadOperandValue (.call w.fn []) w.caller [])
  change (evalAttempt (EvalRec.eval evalUnbounded (.call w.fn []) w.caller []) >>= _).runState s = _
  rw [bind_value (attempt_error bad)]
  rfl

def opens : evaluation.Item → List Result
  | .Boolean b => [.bool b]
  | _ => []

theorem no_slice (op : w.Operand e) (s : EvalState) :
    (EvalBody.transparentCollectorSlice? evalUnbounded (.sequenceSpread e) w.caller).runState s =
      (.ok none,s) := by
  cases op with
  | literal l => cases l <;> rfl
  | call => rfl

theorem peel (op : w.Operand e) :
    peelSequenceSpreadLayers (.sequenceSpread e) 0 = (e,1) := by
  cases op with
  | literal l => cases l <;> rfl
  | call => rfl

theorem open_ok (op : w.Operand e)
    (h : (evalCounted e w.caller []).runState s = (.ok (counted (item x)),t)) :
    (evalSupplySpread (.sequenceSpread e) w.caller []).runState s = (.ok (.items (opens x)),t) := by
  apply production_ok (.evalSupplySpread (.sequenceSpread e) w.caller [])
  rw [evalStep,EvalBody.evalSupplySpread,bind_value (no_slice op s)]
  simp only [peel op]
  change (evalSequenceSpreadOperandValue e w.caller [] >>= _).runState s = _
  rw [bind_value (operand_value op h)]
  cases x with
  | Boolean b =>
    change ((pure (.items [.bool b]) : EvalM SpreadOpening) >>= _).runState t = _
    have eq : spreadSupplyResult [.bool b] = (.bool b,1) := by
      simp [spreadSupplyResult,Result.normalize]
    change ((.ok (.items (countedTopLevelValues (spreadSupplyResult [.bool b]))) :
      EvalOutcome SpreadSupply),t) = _
    rw [eq]; rfl
  | _ => rfl

theorem open_error
    (h : (evalCounted (.call w.fn []) w.caller []).runState s = (.error w.innerFailure,t)) :
    (w.writtenSlot (.sequenceSpread (.call w.fn []))).runState s = (.error w.innerFailure,t) := by
  have bad : (evalSupplySpread (.sequenceSpread (.call w.fn [])) w.caller []).runState s =
      (.error w.innerFailure,t) := by
    apply production_error (.evalSupplySpread (.sequenceSpread (.call w.fn [])) w.caller [])
    rw [evalStep,EvalBody.evalSupplySpread,bind_value (no_slice (.call (w := w)) s)]
    simp only [peel (.call (w := w))]
    exact bind_failure (operand_error h) _
  change (evalSupplySpread (.sequenceSpread (.call w.fn [])) w.caller [] >>= _).runState s = _
  exact bind_failure bad _

theorem written_spread (op : w.Operand e)
    (h : (evalCounted e w.caller []).runState s = (.ok (counted (item x)),t)) :
    (w.writtenSlot (.sequenceSpread e)).runState s =
      match x with
      | .Boolean b => (.ok [(t.needs.size,none)],allocate t (.ready (counted (.bool b))))
      | _ => (.ok [],t) := by
  have none : (spreadCollectorSlice? e w.caller).runState s = (.ok none,s) := by
    cases op with
    | literal l => cases l <;> rfl
    | call => rfl
  rw [writtenSlot,NeedSupply.slot,bind_value none]
  change (evalSupplySpread (.sequenceSpread e) w.caller [] >>= _).runState s = _
  rw [bind_value (open_ok op h)]
  cases x <;> rfl

theorem form_cons {tail : List Expr} {cs ds : List NeedSupply.Sourced} {u : EvalState}
    (head : (w.writtenSlot e).runState s = (.ok cs,t))
    (rest : (w.supply tail).runState t = (.ok ds,u)) :
    (w.supply (e::tail)).runState s = (.ok (cs ++ ds),u) := by
  rw [supply,NeedSupply.form]
  unfold writtenSlot at head
  unfold supply at rest
  rw [bind_value head,bind_value rest]
  rfl

theorem form_later {tail : List Expr} {cs : List NeedSupply.Sourced} {u : EvalState}
    (head : (w.writtenSlot e).runState s = (.ok cs,t))
    (rest : (w.supply tail).runState t = (.error w.innerFailure,u)) :
    (w.supply (e::tail)).runState s = (.error w.innerFailure,u) := by
  rw [supply,NeedSupply.form]
  unfold writtenSlot at head
  rw [bind_value head]
  exact bind_failure rest _

theorem form_now (tail : List Expr) (head : (w.writtenSlot e).runState s = (.error w.innerFailure,t)) :
    (w.supply (e::tail)).runState s = (.error w.innerFailure,t) := by
  rw [supply,NeedSupply.form]
  exact bind_failure head _

end Execution.Invocation
end RustM2
