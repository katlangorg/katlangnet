import Proofs.Dispatch

/-! A zero-supply invocation publishes on its first success, runs afresh on a hit and leaves errors uncached. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

variable (w : Invocation)

def exported (k : Nat) := { w.caller with bindingContext := k }

def calculation (k : Nat) :=
  EvalBody.zeroArgPropertyCalculation evalUnbounded (.invoke w.id) w.callee (w.exported k) []

def publication (k : Nat) :=
  EvalBody.zeroArgPropertyPublication evalUnbounded w.outer w.decl w.callee (w.exported k) [] (.invoke w.id)

def claim (s : EvalState) := { s with activeZeroArgProperties := [w.key] }

def publish (s : EvalState) (x : evaluation.Item) :=
  { s with activeZeroArgProperties := [], zeroArgPropertyCache := w.entries (some x) }

theorem export_entry (s : EvalState) :
    w.caller.enterExportedCalculation.runState s = (.ok (w.exported s.nextBindingContext),fresh s) := rfl

theorem silent_fresh (s : EvalState) : Silent s (fresh s) :=
  ⟨⟨[],by simp [fresh],rfl⟩,rfl,rfl,rfl,rfl⟩

/-- After binding, both calculations use the *new* context. No alias
view or inherited environment can make either one depend on the reader. -/
theorem exported_invocation (s : EvalState) (k : Nat) (aliases : s.aliasCells = []) :
    (w.calculation k).runState s = (w.invoke []).runState s := by
  change (EvalBody.evalNeedUserSupplyOutput evalUnbounded w.callee [] (w.exported k) []).runState _ = _
  cases hz : needAcceptsCardinality w.ps ([] : List Nat).length with
  | false =>
    rw [refused hz,EvalBody.evalNeedUserSupplyOutput,w.formal_eq]
    exact bind_failure (nested_error (w.bind_rejected s [] hz)) _
  | true =>
    obtain ⟨env,u,bound,effect,_⟩ := w.bind_accepted s [] hz
    have ha := effect.aliases.trans aliases
    rw [invoke_bound bound ha,EvalBody.evalNeedUserSupplyOutput,w.formal_eq,
        bind_value (nested_ok bound)]
    have out : w.callee.output.isEmpty = false := rfl
    have nb : (needBindingContext (w.exported k) env).runState u =
        (.ok (w.next u env),fresh u) := w.next_bound u env
    simp only [out,Bool.false_eq_true,↓reduceIte]
    rw [bind_value nb,bind_value (w.no_view (w.exported k) (fresh u) ha)]
    rfl

theorem key_refl (a : ZeroArgPropertyCacheKey) : (a == a) = true := by
  cases a with
  | mk own h c n alg v b =>
    change (own == own && (h == h && (c == c && (n == n && (alg == alg && (v == v && b == b)))))) = true
    simp

variable {w} {s t : EvalState} {p : Option evaluation.Item} {x : evaluation.Item}

theorem published_hit {v : evaluation.Item} (ok : w.zero = true)
    (h : Coherent w (some v) s) (k : Nat) :
    (w.publication k).runState s = (w.invoke []).runState s := by
  have getState : (get : EvalM EvalState).runState s = (.ok s,s) := rfl
  rw [publication,EvalBody.zeroArgPropertyPublication,w.cacheable,ok,ite_eq_left rfl,
    bind_value getState]
  have found : ZeroArgPropertyCache.lookup s.zeroArgPropertyCache w.key = some (item v,1) := by
    rw [h.cache]
    change ZeroArgPropertyCache.lookup [(w.key,(item v,1))] w.key = _
    rw [ZeroArgPropertyCache.lookup,key_refl,ite_eq_left rfl]
  simp only [w.key_of,found]
  exact w.exported_invocation s k h.aliases

theorem published_miss (ok : w.zero = true) (h : Coherent w none s) (k : Nat)
    (run : (w.invoke []).runState (w.claim s) = (.ok (item x,1),t))
    (quiet : Silent (w.claim s) t) :
    (w.publication k).runState s = (.ok (item x,1),w.publish t x) := by
  have getState (s : EvalState) : (get : EvalM EvalState).runState s = (.ok s,s) := rfl
  have setState (s t : EvalState) : (set t : EvalM PUnit).runState s = (.ok ⟨⟩,t) := rfl
  have doRun := (w.exported_invocation (w.claim s) k h.aliases).trans run
  rw [publication,EvalBody.zeroArgPropertyPublication,w.cacheable,ok,ite_eq_left rfl,
    bind_value (getState s)]
  have found : ZeroArgPropertyCache.lookup s.zeroArgPropertyCache w.key = none := by
    rw [h.cache]; rfl
  simp only [w.key_of,found,h.active,List.contains_nil,Bool.false_eq_true,↓reduceIte]
  change ((set (w.claim s) : EvalM PUnit) >>= _).runState s = _
  rw [bind_value (setState s (w.claim s))]
  change (evalAttempt (w.calculation k) >>= _).runState _ = _
  rw [bind_value (attempt_ok doRun),bind_value (getState t)]
  have empty : t.zeroArgPropertyCache = [] := quiet.cache.trans h.cache
  rw [empty]
  rfl

theorem access_reject (bad : w.zero = false) (aliases : s.aliasCells = []) :
    w.access.runState s = (.error (.arityMismatch w.minimum 0),fresh s) := by
  apply production_error (.evalZeroArgPropertyAccessCounted w.outer w.decl w.callee w.caller [] (.invoke w.id))
  change (w.caller.enterExportedCalculation >>= _).runState s = _
  rw [bind_value (w.export_entry s)]
  change (w.publication s.nextBindingContext).runState _ = _
  rw [publication,EvalBody.zeroArgPropertyPublication,w.cacheable,bad,ite_eq_right (by decide)]
  exact (w.exported_invocation (fresh s) _ aliases).trans (refused (cells := []) bad)

def Publishes (w : Invocation) (x : evaluation.Item) : Prop :=
  ∀ s : EvalState, s.aliasCells = [] →
    ∃ t, (w.invoke []).runState s = (.ok (item x,1),t) ∧ Silent s t

theorem access_success (ok : w.zero = true) (start : Coherent w p s) (h : Publishes w x) :
    ∃ t, w.access.runState s = (.ok (item x,1),t) ∧ Extends s t ∧
        Coherent w (p.or (some x)) t := by
  have pub (t : EvalState)
      (run : (w.publication s.nextBindingContext).runState (fresh s) = (.ok (item x,1),t)) :
      w.access.runState s = (.ok (item x,1),t) := by
    apply production_ok (.evalZeroArgPropertyAccessCounted w.outer w.decl w.callee w.caller [] (.invoke w.id))
    change (w.caller.enterExportedCalculation >>= _).runState s = _
    rw [bind_value (w.export_entry s)]
    exact run
  have before := start.silent (silent_fresh s)
  cases p with
  | none =>
    obtain ⟨t,run,quiet⟩ := h (w.claim (fresh s)) before.aliases
    refine ⟨_,pub _ (published_miss ok before _ run quiet),?_,
      quiet.aliases.trans before.aliases,quiet.tick.trans before.tick,rfl,rfl⟩
    exact quiet.heap
  | some v =>
    obtain ⟨t,run,quiet⟩ := h (fresh s) before.aliases
    exact ⟨t,pub _ ((published_hit ok before _).trans run),quiet.heap,before.silent quiet⟩

end Execution.Invocation
end RustM2
