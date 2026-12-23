import Proofs.Plain

/-! Activation and the live user-call continuation. Neither step forces an argument. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

variable (w : Invocation)

theorem parameters : w.callee.params = w.ns := by
  change (w.form.flatMap ParameterPattern.captures).map (·.name) = _
  unfold form formals ParameterPattern.fromParameters ns names
  induction w.app.parameters.val with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons,List.flatMap_cons,ParameterPattern.captures,List.singleton_append,ih]
    rfl

theorem ordinary_body : Ordinary w.body := term_ordinary _ _

def invoke (cells : List Nat) :=
  EvalBody.evalNeedUserSupplyOutput evalUnbounded w.callee cells w.caller []

def next (s : EvalState) (b : NeedEnv) : EvalCtx :=
  { w.caller with bindingContext := s.nextBindingContext, needEnv := b }

def fresh (s : EvalState) := { s with nextBindingContext := s.nextBindingContext + 1 }

def entryOf (s : EvalState) (b : NeedEnv) : EvalCtx :=
  { (w.next s b).push w.callee with
    headScope := some (w.callee.asScopeCtx.withActivation s.lexicalActivations.size) }

def activated (s : EvalState) (b : NeedEnv) : EvalState :=
  { fresh s with lexicalActivations := s.lexicalActivations.push {
      needs := b.filter (fun pair => w.callee.params.contains pair.1)
      values := []
      bindingContext := s.nextBindingContext
      ownsInvocation := true } }

theorem next_bound (s : EvalState) (b : NeedEnv) :
    (needBindingContext w.caller b).runState s = (.ok (w.next s b),fresh s) := by
  change ((.ok { w.caller with bindingContext := s.nextBindingContext, needEnv := b ++ [] } :
      EvalOutcome EvalCtx), fresh s) = _
  rw [List.append_nil]
  rfl

theorem activate (s : EvalState) (b : NeedEnv) :
    (enterAlgorithmBody w.callee { w.next s b with enteringInvocation := true } []).runState
        (fresh s) = (.ok (w.entryOf s b),w.activated s b) := rfl

theorem silent_entry (s : EvalState) (b : NeedEnv) : Silent s (w.activated s b) :=
  ⟨⟨[],by simp [activated,fresh],rfl⟩,rfl,rfl,rfl,rfl⟩

theorem no_view (ctx : EvalCtx) (s : EvalState) (aliases : s.aliasCells = []) :
    (valueViewCell? w.callee ctx).runState s = (.ok none,s) := by
  change (valueViewCell? (user (some (scopeInContext w.outer w.caller))
    w.form [] w.body (some (.syntax 2))) ctx).runState s = _
  cases w.form with
  | cons => rfl
  | nil =>
    unfold user valueViewCell?
    simp only
    have getState : (get : EvalM EvalState).runState s = (.ok s,s) := rfl
    rw [bind_value getState,aliases]
    rfl

variable {w} {s u t : EvalState} {cells : List Nat} {b : NeedEnv}

theorem refused (rejected : needAcceptsCardinality w.ps cells.length = false) :
    (w.invoke cells).runState s = (.error (.arityMismatch w.minimum cells.length),s) := by
  rw [invoke,EvalBody.evalNeedUserSupplyOutput,w.formal_eq]
  exact bind_failure (nested_error (w.bind_rejected s cells rejected)) _

theorem invoke_bound (bind : (EvalBody.bindUserHead evalUnbounded w.ps cells).runState s =
    (.ok (some b),u)) (aliases : u.aliasCells = []) :
    (w.invoke cells).runState s =
      (evalAlgOutputCountedCore w.callee { w.next u b with enteringInvocation := true } []).runState
        (fresh u) := by
  rw [invoke,EvalBody.evalNeedUserSupplyOutput,w.formal_eq,bind_value (nested_ok bind)]
  have out : w.callee.output.isEmpty = false := rfl
  simp only [out,Bool.false_eq_true,↓reduceIte]
  rw [bind_value (w.next_bound u b),bind_value (w.no_view w.caller (fresh u) aliases)]
  rfl

theorem own (u : EvalState) (b : NeedEnv) {n : Ident} (mem : n ∈ w.ns) :
    parameterContext n (w.entryOf u b) [] = pure (w.entryOf u b,[]) := by
  have cap : capturedParameter n (w.entryOf u b) = .own := by
    change (if w.callee.params.contains n then CapturedParameter.own else _) = _
    rw [w.parameters,ite_eq_left (List.contains_iff_mem.mpr mem)]
  rw [parameterContext,capturedParameterActivation?,cap]
  rfl

theorem read_ok {n : Ident} (mem : n ∈ w.ns) {a : Nat} {v : CountedResult}
    (look : lookupAssoc n b = some a)
    (h : (demandNeedRecursive a).runState s = (.ok v,t)) :
    (evalCounted (.param n) (w.entryOf u b) []).runState s = (.ok v,t) := by
  apply production_ok (.evalCounted (.param n) (w.entryOf u b) [])
  rw [evalStep,EvalBody.evalCounted,w.own u b mem]
  have pc : (pure (w.entryOf u b,[]) : EvalM (EvalCtx × ValEnv)).runState s =
      (.ok (w.entryOf u b,[]),s) := rfl
  have env : (w.entryOf u b).needEnv = b := rfl
  simp only [bind_value pc,env,look]
  exact h

theorem read_error {n : Ident} (mem : n ∈ w.ns) {a : Nat} {err : Error}
    (look : lookupAssoc n b = some a)
    (h : (demandNeedRecursive a).runState s = (.error err,t)) :
    (evalCounted (.param n) (w.entryOf u b) []).runState s = (.error err,t) := by
  apply production_error (.evalCounted (.param n) (w.entryOf u b) [])
  rw [evalStep,EvalBody.evalCounted,w.own u b mem]
  have pc : (pure (w.entryOf u b,[]) : EvalM (EvalCtx × ValEnv)).runState s =
      (.ok (w.entryOf u b,[]),s) := rfl
  have env : (w.entryOf u b).needEnv = b := rfl
  simp only [bind_value pc,env,look]
  exact h

/-- The projections below are permissions to continue a *particular* accepted
live call. The same addresses and state witness success and failure. -/
structure Entered (w : Invocation) (cells : List Nat) (s t : EvalState) (ctx : EvalCtx) : Prop where
  silent : Silent s t
  source : ∀ n ∈ w.ns, ∀ src, (needLevelSources w.ps cells)[w.ns.idxOf n]? = some src →
    ∃ a, Installs s t a src ∧
      (∀ v u, (demandNeedRecursive a).runState t = (.ok v,u) →
        (evalCounted (.param n) ctx []).runState t = (.ok v,u)) ∧
      (∀ e u, (demandNeedRecursive a).runState t = (.error e,u) →
        (evalCounted (.param n) ctx []).runState t = (.error e,u))
  finish : ∀ v u, (evalCounted w.body ctx []).runState t = (.ok (counted v),u) →
    (w.invoke cells).runState s = (.ok (v,1),u)
  fail : ∀ e u, (evalCounted w.body ctx []).runState t = (.error e,u) →
    (w.invoke cells).runState s = (.error e.nestMissingOutput,u)

theorem enter (accept : needAcceptsCardinality w.ps cells.length = true) (aliases : s.aliasCells = []) :
    ∃ t ctx, Entered w cells s t ctx := by
  obtain ⟨env,u,bound,effect,look⟩ := w.bind_accepted s cells accept
  have invoke_eq := invoke_bound bound (effect.aliases.trans aliases)
  have he := w.activate u env
  let a := user (some (scopeInContext w.outer w.caller)) w.form [] w.body (some (.syntax 2))
  have entered : (enterAlgorithmBody a { w.next u env with enteringInvocation := true } []).runState
        (fresh u) = (.ok (w.entryOf u env),w.activated u env) := he
  refine ⟨_,w.entryOf u env,effect.trans (w.silent_entry u env),?_,?_,?_⟩
  · intro n mem src index
    obtain ⟨i,get,installed⟩ := look n mem src index
    exact ⟨i,installed.after (w.silent_entry u env).heap,
      fun _ _ h => read_ok mem get h,fun _ _ h => read_error mem get h⟩
  · intro v endState h
    exact invoke_eq.trans (body_ok entered w.ordinary_body h)
  · intro e endState h
    exact invoke_eq.trans (body_error entered h)

end Execution.Invocation
end RustM2
