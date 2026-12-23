import Proofs.Enter

/-! The production dispatcher, including property ownership at empty supply. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

variable (w : Invocation)

def key := zeroArgPropertyCacheKey w.outer w.decl w.caller [] none none

def access := evalZeroArgPropertyAccessCounted w.outer w.decl w.callee w.caller [] (.invoke w.id)

/-- The only possible cache entry has this name, key, payload and row count. -/
def entries (p : Option evaluation.Item) : ZeroArgPropertyCache :=
  p.toList.map (fun v => (w.key,(item v,1)))

structure Coherent (w : Invocation) (p : Option evaluation.Item) (s : EvalState) : Prop where
  aliases : s.aliasCells = []
  tick : s.tickCounter = 0
  active : s.activeZeroArgProperties = []
  cache : s.zeroArgPropertyCache = w.entries p

theorem initial : Coherent w none .empty := ⟨rfl,rfl,rfl,rfl⟩

theorem key_of (s : EvalState) (ctx : EvalCtx) :
    zeroArgPropertyCacheKey w.outer w.decl ctx []
        (propertyOwnerBindingContext w.callee.parent s)
        (propertyOwnerInvocation w.callee.parent s) = w.key := by
  have inv : propertyOwnerInvocation w.callee.parent s = none := by
    change propertyOwnerInvocation (some (scopeInContext w.outer w.caller)) _ = _
    have base : scopeInContext preludeAlg entry = preludeAlg.asScopeCtx := by
      rw [scopeInContext]
      have h : siteScope? entry = some preludeAlg.asScopeCtx := rfl
      rw [h,show preludeAlg.parent = none from rfl,anchorChain]
      change (match activeDeclaration? preludeAlg.asScopeCtx (some preludeAlg.asScopeCtx) with
        | some a => a
        | none => preludeAlg.asScopeCtx) = _
      rw [Algorithm.asScopeCtx,activeDeclaration?,show preludeAlg.parent = none from rfl,activeDeclaration?]
      split_ifs <;> rfl
    have outer : w.outer = user (some preludeAlg.asScopeCtx) [] [w.decl] w.row (some (.syntax 0)) := by
      change user (some (scopeInContext preludeAlg entry)) [] [w.decl] w.row (some (.syntax 0)) = _
      rw [base]
    have siteEq : siteScope? w.caller = some w.outer.asScopeCtx := rfl
    rw [scopeInContext,siteEq,outer]
    have anc : ∀ site, anchorChain site (some preludeAlg.asScopeCtx) = some preludeAlg.asScopeCtx := by
      intro site; rw [Algorithm.asScopeCtx,anchorChain]; rfl
    rw [show (user (some preludeAlg.asScopeCtx) [] [w.decl] w.row (some (.syntax 0))).parent =
          some preludeAlg.asScopeCtx from rfl,anc]
    change propertyOwnerInvocation (some (match activeDeclaration? _ (some
      (.mk (some preludeAlg.asScopeCtx) [] [] [w.decl] [w.row] [] none (some (.syntax 0)))) with
      | some a => a
      | none => ScopeCtx.mk (some preludeAlg.asScopeCtx) [] [] [w.decl] [w.row] [] none
          (some (.syntax 0)))) _ = _
    rw [activeDeclaration?,Algorithm.asScopeCtx.eq_def preludeAlg,activeDeclaration?,show preludeAlg.parent = none from rfl,activeDeclaration?]
    split_ifs <;> rfl
  rw [inv]
  rfl

theorem cacheable : isCacheableZeroArgPropertyAlgorithm w.callee = w.zero := by
  change (ParameterPattern.minimumSuppliedSlots w.form == 0) = w.zero
  have v := w.valid
  unfold RustBinder.Valid ps patterns at v
  unfold form formals ParameterPattern.fromParameters zero ps patterns
  cases ep : w.app.parameters.val with
  | nil => rfl
  | cons p tail =>
    rw [ep] at v
    cases tail with
    | nil => cases h : p.collecting <;> simp [param,ParameterPattern.minimumSuppliedSlots,
        ParameterPattern.hasCollectingCaptureAtCurrentLevel,needAcceptsCardinality,
        needMinimumSuppliedSlots,NeedPattern.isCollecting,h]; rfl
    | cons q qs =>
      rw [ParameterPattern.minimumSuppliedSlots,needAcceptsCardinality,needMinimumSuppliedSlots]
      simp only [List.length_map,List.length_cons]
      have h : ¬ qs.length + 1 + 1 - ((p :: q :: qs).map (fun x =>
          NeedPattern.bind (ident w.text x.name) x.collecting) |>.filter NeedPattern.isCollecting).length ≤ 0 := by omega
      simp only [ge_iff_le,decide_eq_false h,Bool.false_and]
      split <;> simp

variable {w} {p : Option evaluation.Item} {s t : EvalState} {v : Result} {err : Error}
    {cells : List NeedSupply.Sourced} {origin : CalleeOrigin}

theorem Coherent.silent (h : Coherent w p s) (k : Silent s t) : Coherent w p t :=
  ⟨k.aliases.trans h.aliases,k.tick.trans h.tick,k.active.trans h.active,k.cache.trans h.cache⟩

theorem Coherent.observed (h : Coherent w p s) :
    RustM2.cache s = p.toList.map (fun v => (w.id,item v)) := by
  rw [RustM2.cache,h.cache]
  cases p <;> rfl

theorem nonempty_ok (ne : cells ≠ [])
    (h : (w.invoke (cells.map Prod.fst)).runState s = (.ok (v,1),t)) :
    (w.dispatch origin cells).runState s = (.ok (counted v),t) := by
  apply production_ok (.evalSuppliedCallCounted origin w.callee cells w.caller [] w.id)
  cases cells with
  | nil => contradiction
  | cons c cs =>
    apply production_ok (.evalNeedUserSupply w.callee ((c::cs).map Prod.fst) w.caller [])
    change (w.invoke _ >>= fun v => pure (reCountValueBoundary v)).runState s = _
    rw [bind_value h]
    rfl

theorem nonempty_error (ne : cells ≠ [])
    (h : (w.invoke (cells.map Prod.fst)).runState s = (.error err,t)) :
    (w.dispatch origin cells).runState s = (.error err,t) := by
  apply production_error (.evalSuppliedCallCounted origin w.callee cells w.caller [] w.id)
  cases cells with
  | nil => contradiction
  | cons c cs =>
    apply production_error (.evalNeedUserSupply w.callee ((c::cs).map Prod.fst) w.caller [])
    exact bind_failure h (fun v => pure (reCountValueBoundary v))

def Origin (w : Invocation) (origin : CalleeOrigin) (s : EvalState) : Prop :=
  (EvalBody.originBinding? evalUnbounded origin w.caller).runState s =
    (.ok (some (w.outer,w.decl)),s)

theorem direct (w : Invocation) (s : EvalState) : Origin w w.written s := by
  change (EvalBody.writtenCalleeBinding? evalUnbounded w.fn w.caller w.caller).runState s = _
  rw [w.written_origin]
  rfl

theorem empty_ok (o : Origin w origin s)
    (h : w.access.runState s = (.ok (v,1),t)) :
    (w.dispatch origin []).runState s = (.ok (counted v),t) := by
  apply production_ok (.evalSuppliedCallCounted origin w.callee [] w.caller [] w.id)
  change (EvalBody.originBinding? evalUnbounded origin w.caller >>= _).runState s = _
  rw [bind_value o]
  change (w.access >>= fun v => pure (reCountValueBoundary v)).runState _ = _
  rw [bind_value h]
  rfl

theorem empty_error (o : Origin w origin s)
    (h : w.access.runState s = (.error err,t)) :
    (w.dispatch origin []).runState s = (.error err,t) := by
  apply production_error (.evalSuppliedCallCounted origin w.callee [] w.caller [] w.id)
  change (EvalBody.originBinding? evalUnbounded origin w.caller >>= _).runState s = _
  rw [bind_value o]
  exact bind_failure h (fun v => pure (reCountValueBoundary v))

end Execution.Invocation
end RustM2
