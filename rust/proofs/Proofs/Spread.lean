import Proofs.Slots

/-! Formation of an explicit spread, including nested failures and empty openings. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def single : evaluation.Item → Bool
  | .Boolean _ => true
  | _ => false

variable {w : Invocation} {s : EvalState} {r : evaluation.State} {a : syntax.Argument}

theorem run_spread (mem : a ∈ w.app.arguments.val) (explicit : a.spread = true)
    (start : Coherent w r.publication s) (bound : r.events.val.length + 2 ≤ Usize.max)
    (good : success w.zero a) :
    ∃ c ev r' t v, evaluation.suspend a = .ok (.Ok c) ∧
      alloc.vec.Vec.push r.events (.Spread a.expression.span.start) = .ok ev ∧
      evaluation.evaluate w.head c { r with events := ev } = .ok (.Ok v,r') ∧
      r'.events.val = r.events.val ++ visit .Spread w.zero a ∧
      Coherent w r'.publication t ∧ Extends s t ∧
      (evalCounted (w.operand a) w.caller []).runState s = (.ok (counted (item v)),t) ∧
      contributes w.app.body.term a = single v := by
  obtain ⟨vec,pushed,evs⟩ := push r.events (.Spread a.expression.span.start) (by omega)
  cases eq : a.expression.term with
  | Literal l =>
    refine ⟨.Literal (literalItem l),vec,{ r with events := vec },s,literalItem l,?_,pushed,
       rfl,?_,start,.refl s,?_,?_⟩
    · simp only [evaluation.suspend,eq,literal_value,bind_ok]
    · simp [visit,evs,isCall,eq]
    · rw [operand,eq]; exact literal_count l _ _ _
    · cases l <;> simp [contributes,explicit,eq,single,literalItem]
  | Reference _ =>
    have h := w.ready.source.args a mem
    rw [eq] at h; exact False.elim h
  | Nullary n =>
    have hz : w.zero = true := by simpa [success,isCall,eq] using good
    have hr : Coherent w ({ r with events := vec } : evaluation.State).publication s := start
    obtain ⟨r',t,ev,trace,post,ext,run⟩ :=
      call_leaf (r := { r with events := vec }) hr hz (by simp [evs]; omega) a.expression.span
    refine ⟨.Call a.expression.span,vec,r',t,w.zeroItem,?_,pushed,ev,?_,post,ext,?_,?_⟩
    · simp [evaluation.suspend,eq]
    · simp [trace,evs,visit,hz,isCall,eq]
    · rw [operand,eq,termExpr,w.ready.closed.nested a mem n eq]
      exact call_ok (resolved_ok (w.direct_leaf s) run)
    · simp only [contributes,explicit,eq,zeroItem,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      cases w.app.body.term with
      | Literal l => cases l <;> rfl
      | _ => rfl

theorem failed_spread (mem : a ∈ w.app.arguments.val) (explicit : a.spread = true)
    (start : Coherent w r.publication s) (bound : r.events.val.length + 2 ≤ Usize.max)
    (bad : ¬success w.zero a) :
    ∃ c ev t err, evaluation.suspend a = .ok (.Ok c) ∧
      alloc.vec.Vec.push r.events (.Spread a.expression.span.start) = .ok ev ∧
      evaluation.evaluate w.head c { r with events := ev } = .ok (.Err (.Arity err),{ r with events := ev }) ∧
      ev.val = r.events.val ++ [.Spread a.expression.span.start] ∧
      Coherent w r.publication t ∧ Extends s t ∧ Blame w a.expression.span 0 .Nested err ∧
      (w.writtenSlot (slotExpr w.text a)).runState s = (.error w.innerFailure,t) := by
  simp [success] at bad
  obtain ⟨vec,pushed,evs⟩ := push r.events (.Spread a.expression.span.start) (by omega)
  obtain ⟨n,eq⟩ : ∃ n, a.expression.term = .Nullary n := by
    have h := bad.2
    cases e : a.expression.term <;> simp [isCall,e] at h ⊢
  obtain ⟨err,t,ev,blame,post,ext,run⟩ :=
    call_leaf_error (r := { r with events := vec }) (s := s) start bad.1 a.expression.span
  refine ⟨.Call a.expression.span,vec,t,err,by simp [evaluation.suspend,eq],pushed,ev,
    evs,post,ext,blame,?_⟩
  simp only [slotExpr,explicit,eq,termExpr,w.ready.closed.nested a mem n eq,↓reduceIte]
  exact open_error (call_error (resolved_error (w.direct_leaf s) run))

end Execution.Invocation
end RustM2
