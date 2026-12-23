import Proofs.Admission

/-! A written non-spread row contributes one slot, including at the empty sequence. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

abbrev counted (v : Result) : CountedResult := (v,v.valueCount)

def Ordinary (e : Expr) := ∀ x, e ≠ .sequenceSpread x

theorem atom_ordinary (l : syntax.Literal) : Ordinary (atomExpr l) := by
  cases l <;> simp [Ordinary,atomExpr]

theorem term_ordinary (t : Text) (e : syntax.Term) : Ordinary (termExpr t e) := by
  cases e with
  | Literal l => exact atom_ordinary l
  | _ => simp [Ordinary,termExpr]

theorem call_ordinary (f : Expr) (args : List Expr) : Ordinary (.call f args) := by
  simp [Ordinary]

variable {α : Type} {s t : EvalState} {m : EvalM α} {x : α} {err : Error}
    {e : Expr} {v : Result} {ctx : EvalCtx} {env : ValEnv}

theorem attempt_ok (h : m.runState s = (.ok x,t)) :
    (evalAttempt m).runState s = (.ok (.ok x),t) := by simp [evalAttempt,h]

theorem attempt_error (h : m.runState s = (.error err,t)) :
    (evalAttempt m).runState s = (.ok (.error err),t) := by simp [evalAttempt,h]

theorem nested_ok (h : m.runState s = (.ok x,t)) :
    (withNestedMissingOutput m).runState s = (.ok x,t) := by
  rw [withNestedMissingOutput,bind_value (attempt_ok h)]
  rfl

theorem nested_error (h : m.runState s = (.error err,t)) :
    (withNestedMissingOutput m).runState s = (.error err.nestMissingOutput,t) := by
  rw [withNestedMissingOutput,bind_value (attempt_error h)]
  rfl

theorem context_ok (frame : String) (h : m.runState s = (.ok x,t)) :
    (withCtx frame m).runState s = (.ok x,t) := by
  rw [withCtx,bind_value (attempt_ok h)]
  rfl

theorem context_error (frame : String) (h : m.runState s = (.error err,t)) :
    (withCtx frame m).runState s = (.error (.withContext frame err),t) := by
  rw [withCtx,bind_value (attempt_error h)]
  rfl

theorem atom_counted (l : syntax.Literal) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalCounted (atomExpr l) ctx env).runState s =
      (.ok (counted (match l with
        | .Boolean b => .bool b
        | .Empty => .sequenceValue [])),s) := by
  apply production_ok (.evalCounted (atomExpr l) ctx env)
  cases l <;> rfl

private theorem slot_count (v : Result) :
    (if v.valueCount = 0 then 1 else v.valueCount) = 1 := by
  cases v with
  | sequenceValue rs => cases rs <;> rfl
  | _ => rfl

theorem row_ok (ordinary : Ordinary e)
    (h : (evalCounted e ctx env).runState s = (.ok (counted v),t)) :
    (evalOutputRowsPreparedCore [e] ctx env).runState s =
      (.ok ⟨(v,1),[v]⟩,t) := by
  apply production_ok (.evalOutputRowsPreparedCore [e] ctx env)
  rw [evalStep,EvalBody.evalOutputRowsPreparedCore,EvalBody.evalOutputRowsPreparedCore.collect]
  change ((withNestedMissingOutput (evalCounted e ctx env)) >>= _).runState s = _
  rw [bind_value (nested_ok h)]
  split
  · exact (ordinary _ rfl).elim
  · simp [slot_count,EvalBody.evalOutputRowsPreparedCore.collect,combineOutputSlots]
    rfl

theorem row_error (h : (evalCounted e ctx env).runState s = (.error err,t)) :
    (evalOutputRowsPreparedCore [e] ctx env).runState s = (.error err.nestMissingOutput,t) := by
  apply production_error (.evalOutputRowsPreparedCore [e] ctx env)
  rw [evalStep,EvalBody.evalOutputRowsPreparedCore,EvalBody.evalOutputRowsPreparedCore.collect]
  exact bind_failure (nested_error h) _

variable {parent : Option ScopeCtx} {qs : List ParameterPattern} {props : List PropDef}
    {id : Option PropertyIdentity} {entered : EvalCtx} {u : EvalState}

abbrev user (parent : Option ScopeCtx) (qs : List ParameterPattern) (props : List PropDef)
    (e : Expr) (id : Option PropertyIdentity) : Algorithm :=
  .mk parent qs [] props [e] id

theorem body_ok (enter : (enterAlgorithmBody (user parent qs props e id) ctx env).runState s =
    (.ok entered,u)) (ordinary : Ordinary e)
    (h : (evalCounted e entered env).runState u = (.ok (counted v),t)) :
    (evalAlgOutputCountedCore (user parent qs props e id) ctx env).runState s = (.ok (v,1),t) := by
  let a := user parent qs props e id
  have prepared : (evalAlgOutputPreparedCore a ctx env).runState s =
      (.ok ⟨(v,1),[v]⟩,t) := by
    apply production_ok (.evalAlgOutputPreparedCore a ctx env)
    change (enterAlgorithmBody (user parent qs props e id) ctx env >>=
      fun next => evalOutputRowsPreparedCore [e] next env).runState s = _
    rw [bind_value enter]
    exact row_ok ordinary h
  apply production_ok (.evalAlgOutputCountedCore a ctx env)
  change (evalAlgOutputPreparedCore a ctx env >>= fun r => pure r.counted).runState s = _
  rw [bind_value prepared]
  rfl

theorem body_error (enter : (enterAlgorithmBody (user parent qs props e id) ctx env).runState s =
    (.ok entered,u)) (h : (evalCounted e entered env).runState u = (.error err,t)) :
    (evalAlgOutputCountedCore (user parent qs props e id) ctx env).runState s =
      (.error err.nestMissingOutput,t) := by
  let a := user parent qs props e id
  have prepared : (evalAlgOutputPreparedCore a ctx env).runState s =
      (.error err.nestMissingOutput,t) := by
    apply production_error (.evalAlgOutputPreparedCore a ctx env)
    change (enterAlgorithmBody (user parent qs props e id) ctx env >>=
      fun next => evalOutputRowsPreparedCore [e] next env).runState s = _
    rw [bind_value enter]
    exact row_error h
  apply production_error (.evalAlgOutputCountedCore a ctx env)
  exact bind_failure prepared (fun r => pure r.counted)

theorem no_items (xs : List evaluation.Item) :
    Result.anyContainsCallRef (xs.map item) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [item,Result.containsCallRef,Result.anyContainsCallRef,ih]

theorem export_ok (v : evaluation.Value) : exportRunValue (value v) = pure (value v) := by
  have h : (value v).containsCallRef = false := by
    cases v with
    | Single x => cases x <;> rfl
    | List xs => exact no_items xs.val
  simp [exportRunValue,requireCallRefFree,h]

end Execution
end RustM2
