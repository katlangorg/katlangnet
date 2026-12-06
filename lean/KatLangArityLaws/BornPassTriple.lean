import KatLangArityLaws.BornPassAttr
import KatLangArityLaws.HeapInsertionCellsBornBodies

open KatLang KatLang.EvaluatorCore
open KatLang.CallPlan (bind_run map_run get_run pure_run modify_run throw_run lift_run evalAttempt_run)

/-!
# Born-cell pass: the combined triple and its syntax-directed procedure (ledger E-18.11, E-5)

`HeapInsertionCellsBorn.lean` states the combined request contract `bornContract`: a REACHED entry state (E-5's
`AddressInvariant.Inv`, every cell born, every stored cell bounded by the recorded activations) with arguments
valid in its heap (E-5's `CallPre`) and bounded by its recorded activations (`CallPreB`), and the same of the
answer. `HeapInsertionCellsBornBodies.lean` proves its per-body obligation by hand for the bodies of `Covered`.
This module runs E-5's own procedure over the same triple, so that the remaining bodies are proved the way E-5
proved them: by symbolic execution, with one contract per shared operation.

* **State-carried predicates.** Each of E-5's validity predicates is restated over an `EvalState` (its heap);
  the ones whose subject can hold a scope level (`ValidCtx`, `ValidSourced`, `RAV`, `OriginV`, `ItemV`,
  `SuffixV`, `BoundV`, `SupplyV`, `SuspV`, `PlanV`, `CellV`) also bound it by the state's recorded activations
  (`Bd`). All are reducible conjunctions of E-5's predicate and `HeapInsertionCellsBorn.bnd`, so both lemma
  tables keep applying.
* **`CSound P m Q`**: `HeapInsertionCellsBorn.BSound` for a precondition that survives growth of both indexes
  (`GMono`), the form E-5's `SoundI` has. Its combinators are E-5's, one for one.
* **`bp_tac`**: E-5's `ht_tac`, reading the operation contracts registered with `bp_spec`, E-5's validity lemmas
  (`ht_lemmas`, `ht_fwd`) for the address facts and `bp_lemmas`, `bp_fwd` for the activation bounds.

Nothing here edits the evaluator or E-5: both stay as they are.
-/

namespace KatLang.BornPass

open KatLang.HeapInsertionCellsBorn (Reached Grows GMono BSound BSoundAt bnd Bnd CallPreB CallPostB bornContract)
open KatLang.HeapInsertionProbeSettles (CellsBorn BornSusp BExpr BExprs BAlg BCtx BScope BChain BProps boundLevel)

/-! ## State-carried predicates -/

/-- A value bounded by the activations a state has recorded. -/
abbrev Bd {α : Type} [Bnd α] (s : EvalState) (x : α) : Prop := bnd s.lexicalActivations.size x

abbrev RV (s : EvalState) (r : Result) : Prop := AddressInvariant.RV s.needs r
abbrev CRV (s : EvalState) (p : CountedResult) : Prop := AddressInvariant.CRV s.needs p
abbrev RLV (s : EvalState) (xs : List Result) : Prop := AddressInvariant.RLV s.needs xs
abbrev CRLV (s : EvalState) (xs : List CountedResult) : Prop := AddressInvariant.CRLV s.needs xs
abbrev VEV (s : EvalState) (env : ValEnv) : Prop := AddressInvariant.VEV s.needs env
abbrev OptAddr (s : EvalState) (o : Option Nat) : Prop := AddressInvariant.OptAddr s.needs o
abbrev CandV (s : EvalState) (cs : List (Nat × Nat)) : Prop := AddressInvariant.CandV s.needs cs
abbrev PreparedV (s : EvalState) (p : PreparedAlgorithmOutput) : Prop := AddressInvariant.PreparedV s.needs p
abbrev OptRLV (s : EvalState) (o : Option (List Result)) : Prop := AddressInvariant.OptRLV s.needs o
abbrev OptSliceV (s : EvalState) (r : Option (List Nat)) : Prop := AddressInvariant.OptSliceV s.needs r
abbrev OptActV (s : EvalState) (r : Option ParameterActivation) : Prop := AddressInvariant.OptActV s.needs r
abbrev ActV (s : EvalState) (act : ParameterActivation) : Prop := AddressInvariant.ActV s.needs act
abbrev StateV (s : EvalState) (st : NeedState) : Prop := AddressInvariant.StateV s.needs st
abbrev ValidAddresses (s : EvalState) (xs : List Nat) : Prop := HeapAddressValidity.ValidAddresses s.needs xs
abbrev ValidNeedEnv (s : EvalState) (env : NeedEnv) : Prop := HeapAddressValidity.ValidNeedEnv s.needs env

abbrev ValidCtx (s : EvalState) (ctx : EvalCtx) : Prop := HeapAddressValidity.ValidCtx s.needs ctx ∧ Bd s ctx
abbrev ValidSourced (s : EvalState) (xs : List NeedSupply.Sourced) : Prop :=
  HeapAddressValidity.ValidSourced s.needs xs ∧ Bd s xs
abbrev RAV (s : EvalState) (arg : ResolvedArgumentAlgorithm) : Prop := AddressInvariant.RAV s.needs arg ∧ Bd s arg
abbrev RALV (s : EvalState) (args : List ResolvedArgumentAlgorithm) : Prop :=
  AddressInvariant.RALV s.needs args ∧ Bd s args
abbrev OriginV (s : EvalState) (o : CalleeOrigin) : Prop := AddressInvariant.OriginV s.needs o ∧ Bd s o
abbrev ItemV (s : EvalState) (i : CallableCallItem) : Prop := AddressInvariant.ItemV s.needs i ∧ Bd s i
abbrev ItemLV (s : EvalState) (xs : List CallableCallItem) : Prop := AddressInvariant.ItemLV s.needs xs ∧ Bd s xs
abbrev SuffixV (s : EvalState) (x : PreparedSequenceBuiltinSuffixArg) : Prop :=
  AddressInvariant.SuffixV s.needs x ∧ Bd s x
abbrev SuffixLV (s : EvalState) (xs : List PreparedSequenceBuiltinSuffixArg) : Prop :=
  AddressInvariant.SuffixLV s.needs xs ∧ Bd s xs
abbrev BoundV (s : EvalState) (b : BoundSequenceBuiltinArguments) : Prop := AddressInvariant.BoundV s.needs b ∧ Bd s b
abbrev SupplyV (s : EvalState) (x : SpreadSupply) : Prop := AddressInvariant.SupplyV s.needs x ∧ Bd s x
abbrev SuspV (s : EvalState) (x : NeedSuspension) : Prop := AddressInvariant.SuspV s.needs x ∧ Bd s x
abbrev PlanV (s : EvalState) (x : NeedPlanSupply) : Prop := AddressInvariant.PlanV s.needs x ∧ Bd s x
abbrev CellV (s : EvalState) (c : NeedCell) : Prop := AddressInvariant.CellV s.needs c ∧ Bd s c

/-- A written invocation's shape, valid in the heap and bounded by the recorded activations. -/
abbrev ShapeV (s : EvalState) (shape : NeedPlan.CallShape) : Prop :=
  ValidCtx s shape.caller ∧ VEV s shape.values ∧
    HeapInsertionCellsBorn.shapeBnd s.lexicalActivations.size shape

/-- The combined precondition of a request: E-5's, and the activation bound of its arguments. -/
abbrev CallPre (c : EvalCall) (s : EvalState) : Prop :=
  AddressInvariant.CallPre c s.needs ∧ CallPreB s.lexicalActivations.size c

/-- The combined postcondition of a request: E-5's, and the activation bound of its result. -/
abbrev CallPost (c : EvalCall) (x : c.Ret) (s : EvalState) : Prop :=
  AddressInvariant.CallPost c x s.needs ∧ CallPostB s.lexicalActivations.size c x

/-! ## The working triple -/

/-- A result predicate preserved by growth of both indexes. -/
def PMono {α : Type} (Q : α → EvalState → Prop) : Prop := ∀ x, GMono (Q x)

/-- **THE WORKING TRIPLE.** `CSound P m Q`: for a precondition that survives growth, `m` keeps the combined
    triple (`HeapInsertionCellsBorn.BSound`). -/
def CSound {α : Type} (P : EvalState → Prop) (m : EvalM α) (Q : α → EvalState → Prop) : Prop :=
  GMono P → BSound P m Q

theorem CSound.bind {α β : Type} {P : EvalState → Prop} {m : EvalM α} {f : α → EvalM β}
    {Q : α → EvalState → Prop} {R : β → EvalState → Prop}
    (hm : CSound P m Q) (hq : PMono Q) (hf : ∀ a, CSound (fun s => P s ∧ Q a s) (f a) R) :
    CSound P (m >>= f) R :=
  fun hp => BSound.bind (hm hp) hp (fun a => hf a (hp.and (hq a)))

theorem CSound.pure {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop}
    (x : α) (h : ∀ s, P s → Q x s) : CSound P (pure x : EvalM α) Q :=
  fun _ => BSound.pure x h

theorem CSound.weaken {α : Type} {P P' : EvalState → Prop} {m : EvalM α}
    {Q Q' : α → EvalState → Prop} (hm : CSound P m Q)
    (hpp : ∀ s, P' s → P s) (hP : GMono P) (hq : ∀ x s, Q x s → Q' x s) : CSound P' m Q' :=
  fun _ => ((hm hP).weaken hpp).post hq

/-- Weakening of the postcondition only, with the precondition at the final state. -/
theorem CSound.post {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q Q' : α → EvalState → Prop} (hm : CSound P m Q) (hq : ∀ x s, P s → Q x s → Q' x s)
    (hpm : GMono P) : CSound P m Q' := by
  intro hp s vs ps
  obtain ⟨v, g, r⟩ := hm hp s vs ps
  exact ⟨v, g, fun x hx => hq _ _ (hpm _ _ g ps) (r x hx)⟩

theorem CSound.throw {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop}
    (e : Error) : CSound P (throw e : EvalM α) Q :=
  fun _ => BSound.throw e

theorem CSound.error {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop}
    (e : Error) : CSound P (EvalM.error e : EvalM α) Q :=
  fun _ => BSound.error e

/-- A computation that reads the state and never writes it. -/
theorem CSound.of_readonly {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop}
    (h : ∀ s, Reached s → P s → (m.runState s).2 = s ∧
      ∀ x, (m.runState s).1 = .ok x → Q x s) : CSound P m Q := by
  intro _ s vs ps
  obtain ⟨hs, hr⟩ := h s vs ps
  rw [hs]
  exact ⟨vs, Grows.refl _, hr⟩

/-- A computation that writes no state but the input records (ledger R-1). -/
theorem CSound.of_inputsOnly {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} (hq : PMono Q)
    (h : ∀ s, Reached s → P s →
      (m.runState s).2 = { s with cellInputs := (m.runState s).2.cellInputs } ∧
      ∀ x, (m.runState s).1 = .ok x → Q x s) : CSound P m Q := by
  intro _ s vs ps
  obtain ⟨hs, hr⟩ := h s vs ps
  have hg := HeapInsertionCellsBorn.grows_of_inputsOnly hs
  exact ⟨vs.of_inputsOnly hs, hg, fun x hx => hq x _ _ hg (hr x hx)⟩

/-- A computation from a fixed entry state (the continuation of a `get`). -/
abbrev CAt {α : Type} (st : EvalState) (m : EvalM α) (Q : α → EvalState → Prop) : Prop := BSoundAt st m Q

theorem CSound.get_bind {β : Type} {P : EvalState → Prop} {f : EvalState → EvalM β}
    {R : β → EvalState → Prop}
    (h : GMono P → ∀ st, Reached st → P st → CAt st (f st) R) : CSound P (get >>= f) R :=
  fun hp => BSound.get_bind (h hp)

theorem CAt.of_csound {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} {st : EvalState} (hm : CSound P m Q) (hp : GMono P)
    (vs : Reached st) (ps : P st) : CAt st m Q := hm hp st vs ps

theorem CAt.bind {α β : Type} {st : EvalState} {m : EvalM α} {f : α → EvalM β}
    {Q : α → EvalState → Prop} {R : β → EvalState → Prop} {P : EvalState → Prop}
    (hm : CAt st m Q) (hq : PMono Q) (hp : GMono P) (ps : P st)
    (hf : ∀ a, CSound (fun s => P s ∧ Q a s) (f a) R) : CAt st (m >>= f) R := by
  unfold CAt BSoundAt at *
  rw [EvalM.bind_runState]
  obtain ⟨vt, gt, rt⟩ := hm
  cases hr : m.runState st with
  | mk out t =>
    rw [hr] at vt gt rt
    cases out with
    | error e => exact ⟨vt, gt, fun _ h => by cases h⟩
    | ok a =>
      obtain ⟨vu, gu, ru⟩ := hf a (hp.and (hq a)) t vt ⟨hp _ _ gt ps, rt a rfl⟩
      exact ⟨vu, gt.trans gu, ru⟩

theorem CAt.setState {st t : EvalState} (vt : Reached t) (g : Grows st t) :
    CAt st (MonadState.set t : EvalM PUnit) (fun _ _ => True) := ⟨vt, g, fun _ _ => trivial⟩

theorem CAt.set_bind {β : Type} {st t : EvalState} {f : PUnit → EvalM β} {R : β → EvalState → Prop}
    {P : EvalState → Prop} (hp : GMono P) (pt : P t) (vt : Reached t)
    (g : Grows st t) (hf : CSound P (f ⟨⟩) R) : CAt st (MonadState.set t >>= f) R := by
  unfold CAt BSoundAt
  rw [EvalM.bind_runState]
  show Reached ((f ⟨⟩).runState t).2 ∧ _ ∧ _
  obtain ⟨vu, gu, ru⟩ := hf hp t vt pt
  exact ⟨vu, g.trans gu, ru⟩

theorem CAt.pure {α : Type} {st : EvalState} {Q : α → EvalState → Prop} (x : α)
    (vs : Reached st) (h : Q x st) : CAt st (pure x : EvalM α) Q :=
  ⟨vs, Grows.refl _, fun y hy => by cases hy; exact h⟩

theorem CAt.throw {α : Type} {st : EvalState} {Q : α → EvalState → Prop} (e : Error)
    (vs : Reached st) : CAt st (throw e : EvalM α) Q :=
  ⟨vs, Grows.refl _, fun _ h => by cases h⟩

theorem CAt.error {α : Type} {st : EvalState} {Q : α → EvalState → Prop} (e : Error)
    (vs : Reached st) : CAt st (EvalM.error e : EvalM α) Q :=
  ⟨vs, Grows.refl _, fun _ h => by cases h⟩

/-- `mapM` composes, each element run from the state the previous one left. -/
theorem CSound.mapM {α β : Type} {P : EvalState → Prop} {f : α → EvalM β}
    {q : β → EvalState → Prop} (hq : PMono q)
    (xs : List α) (hf : ∀ x ∈ xs, CSound P (f x) q) :
    CSound P (xs.mapM f) (fun ys s => ∀ y ∈ ys, q y s) :=
  fun hp => BSound.mapM hp hq xs (fun x m => hf x m hp)

/-- The postcondition of a captured outcome: a success satisfies `Q`. -/
def ExcS {α : Type} (Q : α → EvalState → Prop) (r : Except Error α) (s : EvalState) : Prop :=
  ∀ x, r = .ok x → Q x s

theorem ExcS.mono {α : Type} {Q : α → EvalState → Prop} (hq : PMono Q) : PMono (ExcS Q) :=
  fun _ _ _ g v x e => hq x _ _ g (v x e)

theorem ExcS.ok {α : Type} {Q : α → EvalState → Prop} {x : α} {s : EvalState}
    (v : ExcS Q (.ok x) s) : Q x s := v x rfl

theorem ExcS.of_eq {α : Type} {Q : α → EvalState → Prop} {r : Except Error α} {x : α}
    {s : EvalState} (v : ExcS Q r s) (e : r = .ok x) : Q x s := v x e

/-- `evalAttempt` turns every ordinary failure into a successful `.error` result, keeping the state it
    reached; the incomplete outcome passes unchanged. -/
theorem CSound.attempt {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} (hm : CSound P m Q) :
    CSound P (evalAttempt m) (ExcS Q) :=
  fun hp => (hm hp).attempt

theorem CSound.withCtx {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} (c : String) (hm : CSound P m Q) (hq : PMono Q) :
    CSound P (withCtx c m) Q := by
  unfold KatLang.withCtx
  refine CSound.bind (CSound.attempt hm) (ExcS.mono hq) ?_
  intro r
  cases r with
  | ok x => exact CSound.pure _ (fun _ h => h.2 x rfl)
  | error e => exact CSound.error _

theorem CSound.withMissingOutputCtx {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} (c : String) (hm : CSound P m Q) (hq : PMono Q) :
    CSound P (withMissingOutputCtx c m) Q := by
  unfold KatLang.withMissingOutputCtx
  refine CSound.bind (CSound.attempt hm) (ExcS.mono hq) ?_
  intro r
  cases r with
  | ok x => exact CSound.pure _ (fun _ h => h.2 x rfl)
  | error e =>
    cases e
    all_goals first
      | exact CSound.error _
      | exact CSound.throw _
      | (rename_i origin; cases origin <;> first | exact CSound.error _ | exact CSound.throw _)

theorem CSound.withNestedMissingOutput {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} (hm : CSound P m Q) (hq : PMono Q) :
    CSound P (withNestedMissingOutput m) Q := by
  unfold KatLang.withNestedMissingOutput
  refine CSound.bind (CSound.attempt hm) (ExcS.mono hq) ?_
  intro r
  cases r with
  | ok x => exact CSound.pure _ (fun _ h => h.2 x rfl)
  | error e => exact CSound.error _

theorem CSound.withMissingOutputNesting {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} (nested : Bool) (hm : CSound P m Q) (hq : PMono Q) :
    CSound P (withMissingOutputNesting nested m) Q := by
  unfold KatLang.withMissingOutputNesting
  refine CSound.bind (CSound.attempt hm) (ExcS.mono hq) ?_
  intro r
  cases r with
  | ok x => exact CSound.pure _ (fun _ h => h.2 x rfl)
  | error e => exact CSound.error _

theorem CSound.of_run {α : Type} {P : EvalState → Prop} {m m' : EvalM α}
    {Q : α → EvalState → Prop} (heq : ∀ s, m.runState s = m'.runState s) (h : CSound P m' Q) :
    CSound P m Q := by
  intro hp s vs ps
  rw [heq s]
  exact h hp s vs ps

theorem CSound.map {α β : Type} {P : EvalState → Prop} {m : EvalM α} (f : α → β)
    {Q : α → EvalState → Prop} {R : β → EvalState → Prop} (hm : CSound P m Q)
    (hq : ∀ x s, Q x s → R (f x) s) : CSound P (f <$> m) R := by
  intro hp s vs ps
  have hrun : (f <$> m).runState s = (match m.runState s with
      | (.ok a, next) => (.ok (f a), next)
      | (.error e, next) => (.error e, next)) := by
    show (m >>= (fun a => Pure.pure (f a))).runState s = _
    rw [EvalM.bind_runState]
    rcases m.runState s with ⟨o, t⟩
    cases o <;> rfl
  rw [hrun]
  obtain ⟨vt, gt, rt⟩ := hm hp s vs ps
  revert vt gt rt
  rcases m.runState s with ⟨o, t⟩
  intro vt gt rt
  cases o with
  | ok x => exact ⟨vt, gt, fun y hy => by cases hy; exact hq _ _ (rt x rfl)⟩
  | error e => exact ⟨vt, gt, fun _ h => by cases h⟩

/-- A rethrowing handler (`tryCatchThe`, `NeedBinder.captureMeta`) keeps the triple. -/
theorem CSound.tryCatch {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {handler : Error → EvalM α} {Q : α → EvalState → Prop}
    (hm : CSound P m Q) (hh : ∀ e, CSound P (handler e) Q) : CSound P (tryCatchThe Error m handler) Q := by
  intro hp s vs ps
  obtain ⟨vt, gt, rt⟩ := hm hp s vs ps
  have hrun : (tryCatchThe Error m handler).runState s =
      (match m.runState s with
        | (.error err, next) =>
            if (Except.error err : Except Error Unit).isIncomplete then (.error err, next)
            else (handler err).runState next
        | (.ok a, next) => (.ok a, next)) := rfl
  rw [hrun]
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at vt gt rt
    cases out with
    | ok a => exact ⟨vt, gt, rt⟩
    | error err =>
      dsimp only
      split
      · exact ⟨vt, gt, fun _ h => by cases h⟩
      · obtain ⟨vu, gu, ru⟩ := hh err hp t vt (hp _ _ gt ps)
        exact ⟨vu, gt.trans gu, ru⟩

/-- `monadLift` of a pure `Except`: its success is the lifted value. -/
theorem CSound.lift {α : Type} {P : EvalState → Prop} (e : Except Error α) :
    CSound P (monadLift e : EvalM α) (fun x _ => e = .ok x) := by
  intro _ s vs _
  cases e with
  | ok x => exact ⟨vs, Grows.refl _, fun y hy => by cases hy; rfl⟩
  | error err => exact ⟨vs, Grows.refl _, fun _ hy => by cases hy⟩

theorem CSound.liftM {α : Type} {P : EvalState → Prop} (e : Except Error α) :
    CSound P (liftM e : EvalM α) (fun x _ => e = .ok x) := CSound.lift e

/-! ## Structural lemmas the procedure applies -/

theorem CSound.pure_bind {α β : Type} {P : EvalState → Prop} {x : α} {f : α → EvalM β}
    {Q : β → EvalState → Prop} (h : CSound P (f x) Q) : CSound P (Pure.pure x >>= f) Q :=
  CSound.of_run (fun s => by rw [EvalM.bind_runState]; rfl) h

theorem CSound.bind_assoc {α β γ : Type} {P : EvalState → Prop} {m : EvalM α} {g : α → EvalM β}
    {f : β → EvalM γ} {Q : γ → EvalState → Prop}
    (h : CSound P (m >>= fun x => g x >>= f) Q) : CSound P ((m >>= g) >>= f) Q := by
  refine CSound.of_run (fun s => ?_) h
  rw [EvalM.bind_runState, EvalM.bind_runState, EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o with
  | error e => rfl
  | ok x => dsimp only; rw [EvalM.bind_runState]

theorem CSound.map_bind {α β γ : Type} {P : EvalState → Prop} {m : EvalM α} {g : α → β}
    {f : β → EvalM γ} {Q : γ → EvalState → Prop}
    (h : CSound P (m >>= fun x => f (g x)) Q) : CSound P ((g <$> m) >>= f) Q := by
  refine CSound.of_run (fun s => ?_) h
  rw [EvalM.bind_runState, map_run, EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o <;> rfl

theorem CSound.map_tail {α β : Type} {P : EvalState → Prop} {m : EvalM α} {g : α → β}
    {Q : β → EvalState → Prop}
    (h : CSound P (m >>= fun x => Pure.pure (g x)) Q) : CSound P (g <$> m) Q := by
  refine CSound.of_run (fun s => ?_) h
  rw [map_run, EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o <;> rfl

theorem CSound.throw_bind {α β : Type} {P : EvalState → Prop} {Q : β → EvalState → Prop}
    (e : Error) (f : α → EvalM β) : CSound P ((MonadExcept.throw e : EvalM α) >>= f) Q := by
  intro _ s vs _
  rw [EvalM.bind_runState]
  exact ⟨vs, Grows.refl _, fun _ h => by cases h⟩

theorem CSound.error_bind {α β : Type} {P : EvalState → Prop} {Q : β → EvalState → Prop}
    (e : Error) (f : α → EvalM β) : CSound P ((EvalM.error e : EvalM α) >>= f) Q := by
  intro _ s vs _
  rw [EvalM.bind_runState]
  exact ⟨vs, Grows.refl _, fun _ h => by cases h⟩

/-- Consequence: an atomic operation's contract at the call site. -/
theorem CSound.conseq {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q R : α → EvalState → Prop} (hm : CSound P m Q) (hq : ∀ x s, P s → Q x s → R x s) :
    CSound P m R := by
  intro hp s vs ps
  obtain ⟨v, g, r⟩ := hm hp s vs ps
  exact ⟨v, g, fun x hx => hq _ _ (hp _ _ g ps) (r x hx)⟩

/-- The answers this pass asks of: those that keep the combined contract. -/
abbrev RecOK (rec : EvalRec) : Prop := bornContract.Rec rec

/-- A recursive call under its contract. -/
theorem CSound.rec_call {rec : EvalRec} (hrec : RecOK rec) {c : EvalCall}
    {P : EvalState → Prop} (hreq : ∀ s, P s → CallPre c s) :
    CSound P (rec c) (CallPost c) :=
  fun _ s hs ps => hrec c s ⟨hs, (hreq s ps).1, (hreq s ps).2⟩

theorem CSound.true_post {α : Type} {P : EvalState → Prop} {m : EvalM α}
    {Q : α → EvalState → Prop} (hm : CSound P m Q) : CSound P m (fun _ _ => True) :=
  CSound.conseq hm (fun _ _ _ _ => trivial)

theorem PMono.true {α : Type} : PMono (fun (_ : α) (_ : EvalState) => True) := fun _ _ _ _ _ => trivial

theorem PMono.lift {α : Type} (e : Except Error α) :
    PMono (fun (x : α) (_ : EvalState) => e = .ok x) := fun _ _ _ _ v => v

theorem callPre_gmono (c : EvalCall) : GMono (CallPre c) := HeapInsertionCellsBorn.gmono_pre c

theorem callPost_pmono (c : EvalCall) : PMono (CallPost c) := fun x => HeapInsertionCellsBorn.gmono_post c x

/-- A local contract hypothesis at a call site. -/
theorem CSound.of_hyp {α : Type} {P R : EvalState → Prop} {m : EvalM α} {Q : α → EvalState → Prop}
    (H : CSound R m Q) (hR : GMono P → GMono R) (hreq : ∀ s, P s → R s) : CSound P m Q :=
  fun hp s vs ps => H (hR hp) s vs (hreq _ ps)

theorem CSound.captureMeta {P : EvalState → Prop} {name : Ident} {m : EvalM Nat}
    {Q : Nat → EvalState → Prop} (hm : CSound P m Q) : CSound P (NeedBinder.captureMeta name m) Q :=
  CSound.tryCatch hm (fun _ => CSound.throw _)

theorem CSound.attempt_true {α : Type} {P : EvalState → Prop} {m : EvalM α}
    (hm : CSound P m (fun _ _ => True)) : CSound P (evalAttempt m) (fun _ _ => True) :=
  CSound.true_post (CSound.attempt hm)
theorem CSound.withCtx_true {α : Type} {P : EvalState → Prop} {m : EvalM α} (c : String)
    (hm : CSound P m (fun _ _ => True)) : CSound P (KatLang.withCtx c m) (fun _ _ => True) :=
  CSound.withCtx c hm PMono.true
theorem CSound.withMissingOutputCtx_true {α : Type} {P : EvalState → Prop} {m : EvalM α} (c : String)
    (hm : CSound P m (fun _ _ => True)) : CSound P (KatLang.withMissingOutputCtx c m) (fun _ _ => True) :=
  CSound.withMissingOutputCtx c hm PMono.true
theorem CSound.withNestedMissingOutput_true {α : Type} {P : EvalState → Prop} {m : EvalM α}
    (hm : CSound P m (fun _ _ => True)) : CSound P (KatLang.withNestedMissingOutput m) (fun _ _ => True) :=
  CSound.withNestedMissingOutput hm PMono.true
theorem CSound.withMissingOutputNesting_true {α : Type} {P : EvalState → Prop} {m : EvalM α} (nested : Bool)
    (hm : CSound P m (fun _ _ => True)) : CSound P (KatLang.withMissingOutputNesting nested m) (fun _ _ => True) :=
  CSound.withMissingOutputNesting nested hm PMono.true

theorem growsHeap {s t : EvalState} (g : Grows s t) : s.needs.size ≤ t.needs.size := g.1
theorem growsActs {s t : EvalState} (g : Grows s t) :
    s.lexicalActivations.size ≤ t.lexicalActivations.size := g.2

/-! ## The state read -/

/-- The `get` contract: the state read is reached, and the current state has grown from it. -/
def GotS (st s : EvalState) : Prop := Reached st ∧ Grows st s

theorem get_spec {P : EvalState → Prop} : CSound P (get : EvalM EvalState) GotS :=
  fun _ s vs _ => ⟨vs, Grows.refl _, fun x hx => by cases hx; exact ⟨vs, Grows.refl _⟩⟩

theorem GotS.mono : PMono GotS := fun _ _ _ g v => ⟨v.1, v.2.trans g⟩

/-- E-5's `get` contract of the same read: every lemma of `AddressInvariant.GotV` applies. -/
theorem GotS.gotV {st s : EvalState} (v : GotS st s) : AddressInvariant.GotV st s.needs := ⟨v.1.inv, v.2.1⟩

/-- A stored cell is bounded by the activations recorded since. -/
theorem GotS.cellB {st s : EvalState} (v : GotS st s) {a : Nat} {c : NeedCell}
    (hc : st.needs[a]? = some c) : bnd s.lexicalActivations.size c :=
  Bnd.mono v.2.2 c (v.1.stored a c hc)


/-! ## The bound of a constructed value: the bounds of its parts -/

section BndParts
variable {n : Nat}

@[bp_simp] theorem bnd_nat (x : Nat) : bnd n x ↔ True := Iff.rfl
@[bp_simp] theorem bnd_string (x : String) : bnd n x ↔ True := Iff.rfl
@[bp_simp] theorem bnd_bool (x : Bool) : bnd n x ↔ True := Iff.rfl
@[bp_simp] theorem bnd_unit (x : Unit) : bnd n x ↔ True := Iff.rfl
@[bp_simp] theorem bnd_result (x : Result) : bnd n x ↔ True := Iff.rfl
@[bp_simp] theorem bnd_prepared (x : PreparedAlgorithmOutput) : bnd n x ↔ True := Iff.rfl
@[bp_simp] theorem bnd_chaseKey (x : AliasChaseKey) : bnd n x ↔ True := Iff.rfl

@[bp_simp] theorem bnd_pair {α β : Type} [Bnd α] [Bnd β] (a : α) (b : β) : bnd n (a, b) ↔ bnd n a ∧ bnd n b :=
  Iff.rfl
@[bp_simp] theorem bnd_nil {α : Type} [Bnd α] : bnd n ([] : List α) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩
@[bp_simp] theorem bnd_cons {α : Type} [Bnd α] (x : α) (xs : List α) : bnd n (x :: xs) ↔ bnd n x ∧ bnd n xs :=
  ⟨fun h => ⟨h x List.mem_cons_self, fun y hy => h y (List.mem_cons_of_mem _ hy)⟩,
   fun h y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact h.2 y hy⟩
@[bp_simp] theorem bnd_append {α : Type} [Bnd α] (xs ys : List α) : bnd n (xs ++ ys) ↔ bnd n xs ∧ bnd n ys :=
  ⟨fun h => ⟨fun y hy => h y (List.mem_append_left _ hy), fun y hy => h y (List.mem_append_right _ hy)⟩,
   fun h y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact h.1 y hy
    · exact h.2 y hy⟩
@[bp_simp] theorem bnd_some {α : Type} [Bnd α] (x : α) : bnd n (some x) ↔ bnd n x :=
  ⟨fun h => h x rfl, fun h y hy => by cases hy; exact h⟩
@[bp_simp] theorem bnd_none {α : Type} [Bnd α] : bnd n (none : Option α) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩
@[bp_simp] theorem bnd_ok {α : Type} [Bnd α] (x : α) : bnd n (Except.ok x : Except Error α) ↔ bnd n x :=
  ⟨fun h => h x rfl, fun h y hy => by cases hy; exact h⟩
@[bp_simp] theorem bnd_error {α : Type} [Bnd α] (e : Error) : bnd n (Except.error e : Except Error α) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩

@[bp_simp] theorem bnd_susp_expression (e : Expr) (c : EvalCtx) (v : ValEnv) :
    bnd n (NeedSuspension.expression e c v) ↔ bnd n e ∧ bnd n c := Iff.rfl
@[bp_simp] theorem bnd_susp_collector (xs : List Nat) : bnd n (NeedSuspension.collector xs) ↔ True := Iff.rfl
@[bp_simp] theorem bnd_susp_ready (v : CountedResult) : bnd n (NeedSuspension.ready v) ↔ True := Iff.rfl
@[bp_simp] theorem bnd_susp_applied (callee : Algorithm) (cells : List (Nat × Option Expr)) (c : EvalCtx)
    (v : ValEnv) (name : String) :
    bnd n (NeedSuspension.applied callee cells c v name) ↔ bnd n callee ∧ bnd n cells ∧ bnd n c := Iff.rfl

@[bp_simp] theorem bnd_callable_projected (o : Except Error (Option Algorithm)) :
    bnd n (NeedCallableState.projected o) ↔ bnd n o := Iff.rfl
@[bp_simp] theorem bnd_callable_unprojected : bnd n NeedCallableState.unprojected ↔ True := Iff.rfl
@[bp_simp] theorem bnd_callable_projecting : bnd n NeedCallableState.projecting ↔ True := Iff.rfl

@[bp_simp] theorem bnd_plan_prepared (o : Except Error (List (Nat × Option Expr))) :
    bnd n (NeedPlanSupply.prepared o) ↔ bnd n o := Iff.rfl
@[bp_simp] theorem bnd_plan_unprepared : bnd n NeedPlanSupply.unprepared ↔ True := Iff.rfl
@[bp_simp] theorem bnd_plan_preparing : bnd n NeedPlanSupply.preparing ↔ True := Iff.rfl

@[bp_simp] theorem bnd_origin_written (e : Expr) (c : EvalCtx) :
    bnd n (CalleeOrigin.written e c) ↔ bnd n e ∧ bnd n c := Iff.rfl
@[bp_simp] theorem bnd_origin_bound (o : Algorithm) (b : PropDef) :
    bnd n (CalleeOrigin.bound o b) ↔ bnd n o ∧ bnd n b := Iff.rfl
@[bp_simp] theorem bnd_origin_cell (a : Nat) : bnd n (CalleeOrigin.cell a) ↔ True := Iff.rfl
@[bp_simp] theorem bnd_origin_none : bnd n CalleeOrigin.none ↔ True := Iff.rfl

@[bp_simp] theorem bnd_spread_items (xs : List Result) : bnd n (SpreadSupply.items xs) ↔ True := Iff.rfl
@[bp_simp] theorem bnd_spread_cells (xs : List NeedSupply.Sourced) : bnd n (SpreadSupply.cells xs) ↔ bnd n xs :=
  Iff.rfl

@[bp_simp] theorem bnd_chase_identity (a : Algorithm) (last : Option (Algorithm × PropDef)) :
    bnd n (AliasChaseEnd.identity a last) ↔ bnd n a ∧ bnd n last := Iff.rfl
@[bp_simp] theorem bnd_chase_valueView (a : Algorithm) : bnd n (AliasChaseEnd.valueView a) ↔ bnd n a := Iff.rfl
@[bp_simp] theorem bnd_chase_runtime (a : Algorithm) : bnd n (AliasChaseEnd.runtime a) ↔ bnd n a := Iff.rfl

@[bp_simp] theorem bnd_terminal_plain (a : Algorithm) (b : Bool) : bnd n (AliasTerminal.plain a b) ↔ bnd n a := Iff.rfl
@[bp_simp] theorem bnd_terminal_binding (o : Algorithm) (p : PropDef) (a : Algorithm) (b : Bool) :
    bnd n (AliasTerminal.binding o p a b) ↔ bnd n o ∧ bnd n p ∧ bnd n a := Iff.rfl
@[bp_simp] theorem bnd_terminal_runtime (a : Algorithm) (b : Bool) : bnd n (AliasTerminal.runtime a b) ↔ bnd n a :=
  Iff.rfl

@[bp_simp] theorem bnd_suffix_algorithm (a : Algorithm) :
    bnd n (PreparedSequenceBuiltinSuffixArg.algorithm a) ↔ bnd n a := Iff.rfl
@[bp_simp] theorem bnd_suffix_deferred (i : CallableCallItem) :
    bnd n (PreparedSequenceBuiltinSuffixArg.deferred i) ↔ bnd n i := Iff.rfl
@[bp_simp] theorem bnd_suffix_need (a : Nat) :
    bnd n (PreparedSequenceBuiltinSuffixArg.needAlgorithm a) ↔ True := Iff.rfl
@[bp_simp] theorem bnd_suffix_value (r : Result) :
    bnd n (PreparedSequenceBuiltinSuffixArg.value r) ↔ True := Iff.rfl
@[bp_simp] theorem bnd_suffix_whole (k : Int) :
    bnd n (PreparedSequenceBuiltinSuffixArg.wholeNumber k) ↔ True := Iff.rfl

@[bp_simp] theorem bnd_bound_ordinary (i : PreparedSequenceBuiltinInput)
    (cs : List PreparedSequenceBuiltinSuffixArg) :
    bnd n (BoundSequenceBuiltinArguments.ordinary i cs) ↔ bnd n cs := Iff.rfl
@[bp_simp] theorem bnd_bound_view (a : Nat) : bnd n (BoundSequenceBuiltinArguments.argumentView a) ↔ True :=
  Iff.rfl
@[bp_simp] theorem bnd_bound_slice (xs : List Nat) (cs : List PreparedSequenceBuiltinSuffixArg) :
    bnd n (BoundSequenceBuiltinArguments.retainedSlice xs cs) ↔ bnd n cs := Iff.rfl
@[bp_simp] theorem bnd_bound_pending (xs : List (Nat × Nat)) (cs : List PreparedSequenceBuiltinSuffixArg) :
    bnd n (BoundSequenceBuiltinArguments.pendingCandidates xs cs) ↔ bnd n cs := Iff.rfl

/-- The recursive conjunction over a list of expressions is the list's bound. -/
@[bp_simp] theorem bExprs_iff : ∀ {xs : List Expr}, BExprs n xs ↔ bnd n xs
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | x :: xs => ⟨fun h y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact (bExprs_iff.1 h.2) y hy,
    fun h => ⟨h x List.mem_cons_self, bExprs_iff.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩⟩

@[bp_simp] theorem bOptExprs_iff : ∀ {xs : Option (List Expr)},
    ActivationChainMinting.deepOptExprs (boundLevel n) xs ↔ bnd n xs
  | none => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | some xs => ⟨fun h y hy => by cases hy; exact bExprs_iff.1 h, fun h => bExprs_iff.2 (h xs rfl)⟩

@[bp_simp] theorem bLinks_iff : ∀ {xs : List ComparisonLink}, ActivationChainMinting.deepLinks (boundLevel n) xs ↔ bnd n xs
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | ⟨_, e⟩ :: xs => ⟨fun h y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact (bLinks_iff.1 h.2) y hy,
    fun h => ⟨h _ List.mem_cons_self, bLinks_iff.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩⟩

@[bp_simp] theorem bProps_iff : ∀ {xs : List PropDef}, BProps n xs ↔ bnd n xs
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | x :: xs => ⟨fun h y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact (bProps_iff.1 h.2) y hy,
    fun h => ⟨h x List.mem_cons_self, bProps_iff.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩⟩

@[bp_simp] theorem bBranches_iff : ∀ {xs : List CondBranch},
    ActivationChainMinting.deepBranches (boundLevel n) xs ↔ bnd n xs
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | x :: xs => ⟨fun h y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact (bBranches_iff.1 h.2) y hy,
    fun h => ⟨h x List.mem_cons_self, bBranches_iff.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩⟩

@[bp_simp] theorem bnd_expr_unary (op : UnaryOp) (a : Expr) : bnd n (Expr.unary op a) ↔ bnd n a := Iff.rfl
@[bp_simp] theorem bnd_expr_binary (op : BinaryOp) (a b : Expr) :
    bnd n (Expr.binary op a b) ↔ bnd n a ∧ bnd n b := Iff.rfl
@[bp_simp] theorem bnd_expr_comparison (f : Expr) (links : List ComparisonLink) :
    bnd n (Expr.comparison f links) ↔ bnd n f ∧ bnd n links :=
  ⟨fun h => ⟨h.1, bLinks_iff.1 h.2⟩, fun h => ⟨h.1, bLinks_iff.2 h.2⟩⟩
@[bp_simp] theorem bnd_expr_index (a : Expr) (bs : List Expr) : bnd n (Expr.index a bs) ↔ bnd n a ∧ bnd n bs :=
  ⟨fun h => ⟨h.1, bExprs_iff.1 h.2⟩, fun h => ⟨h.1, bExprs_iff.2 h.2⟩⟩
@[bp_simp] theorem bnd_expr_sequenceConstruct (a b : Expr) :
    bnd n (Expr.sequenceConstruct a b) ↔ bnd n a ∧ bnd n b := Iff.rfl
@[bp_simp] theorem bnd_expr_sequenceSpread (a : Expr) : bnd n (Expr.sequenceSpread a) ↔ bnd n a := Iff.rfl
@[bp_simp] theorem bnd_expr_listLiteral (xs : List Expr) : bnd n (Expr.listLiteral xs) ↔ bnd n xs := bExprs_iff
@[bp_simp] theorem bnd_expr_algorithmExpr (a : Algorithm) : bnd n (Expr.algorithmExpr a) ↔ bnd n a := Iff.rfl
@[bp_simp] theorem bnd_expr_capture (xs : List Expr) : bnd n (Expr.capture xs) ↔ bnd n xs := bExprs_iff
@[bp_simp] theorem bnd_expr_call (f : Expr) (xs : List Expr) : bnd n (Expr.call f xs) ↔ bnd n f ∧ bnd n xs :=
  ⟨fun h => ⟨h.1, bExprs_iff.1 h.2⟩, fun h => ⟨h.1, bExprs_iff.2 h.2⟩⟩
@[bp_simp] theorem bnd_expr_dotMember (o : Expr) (name : Ident) (fb : Expr) (args : Option (List Expr)) :
    bnd n (Expr.dotMember o name fb args) ↔ bnd n o ∧ bnd n fb ∧ bnd n args :=
  ⟨fun h => ⟨h.1, h.2.1, bOptExprs_iff.1 h.2.2⟩, fun h => ⟨h.1, h.2.1, bOptExprs_iff.2 h.2.2⟩⟩
@[bp_simp] theorem bnd_expr_param (x : Ident) : bnd n (Expr.param x) ↔ True := ⟨fun _ => trivial, fun _ => trivial⟩
@[bp_simp] theorem bnd_expr_resolve (x : Ident) : bnd n (Expr.resolve x) ↔ True :=
  ⟨fun _ => trivial, fun _ => trivial⟩
@[bp_simp] theorem bnd_expr_num (x : Int) : bnd n (Expr.num x) ↔ True := ⟨fun _ => trivial, fun _ => trivial⟩

end BndParts

/-! ## The validity of a result type -/

/-- **THE VALIDITY OF A RESULT TYPE** in a state: its need addresses inside the heap and its scope levels
    bounded by the recorded activations. The procedure gives it to a trailing `pure` whose postcondition is
    still unknown (E-5's `ht_step`, the `pure` case). A bare `Nat` has none: whether it is an address is its
    operation's contract. -/
class Val (α : Type) where
  val : EvalState → α → Prop
  mono : ∀ x, GMono (fun s => val s x)

abbrev valFree (α : Type) : Val α := ⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩
instance : Val Bool := valFree Bool
instance : Val String := valFree String
instance : Val Unit := valFree Unit
instance : Val PUnit := valFree PUnit
instance : Val Int := valFree Int
instance : Val PlanRoute := valFree PlanRoute
instance : Val OpenAdmission := valFree OpenAdmission
instance : Val DotMiss := valFree DotMiss
instance : Val Error := valFree Error

instance instValResult : Val Result := ⟨RV, fun _ _ _ g v => AddressInvariant.RV.mono g.1 v⟩
instance instValCounted : Val (Result × Nat) := ⟨CRV, fun _ _ _ g v => AddressInvariant.CRV.mono g.1 v⟩
instance instValPrepared : Val PreparedAlgorithmOutput :=
  ⟨PreparedV, fun _ _ _ g v => AddressInvariant.PreparedV.mono g.1 v⟩
instance instValAlgorithm : Val Algorithm := ⟨fun s a => Bd s a, fun x _ _ g v => Bnd.mono g.2 x v⟩
instance instValExpr : Val Expr := ⟨fun s a => Bd s a, fun x _ _ g v => Bnd.mono g.2 x v⟩
instance instValPropDef : Val PropDef := ⟨fun s a => Bd s a, fun x _ _ g v => Bnd.mono g.2 x v⟩
instance instValResolved : Val ResolvedProperty := ⟨fun s a => Bd s a, fun x _ _ g v => Bnd.mono g.2 x v⟩
instance instValTerminal : Val AliasTerminal := ⟨fun s a => Bd s a, fun x _ _ g v => Bnd.mono g.2 x v⟩
instance instValChaseEnd : Val AliasChaseEnd := ⟨fun s a => Bd s a, fun x _ _ g v => Bnd.mono g.2 x v⟩
instance instValCtx : Val EvalCtx :=
  ⟨ValidCtx, fun x _ _ g v => ⟨HeapAddressValidity.ValidCtx.mono g.1 v.1, Bnd.mono g.2 x v.2⟩⟩
instance instValItem : Val CallableCallItem :=
  ⟨ItemV, fun x _ _ g v => ⟨AddressInvariant.ItemV.mono g.1 v.1, Bnd.mono g.2 x v.2⟩⟩

/-- A runtime alias step: the identity it continues with. -/
def stepBd (s : EvalState) : RuntimeAliasStep → Prop
  | .terminal => True
  | .continue identity => Bd s identity
instance instValStep : Val RuntimeAliasStep :=
  ⟨stepBd, fun x _ _ g v => by
    cases x with
    | terminal => trivial
    | «continue» a => exact Bnd.mono g.2 a v⟩

/-- A dot selection: the selected member and its owner. -/
def selectionBd (s : EvalState) : DotSelection → Prop
  | .member targetAlg p _ => Bd s targetAlg ∧ Bd s p
  | .miss _ => True
instance instValSelection : Val DotSelection :=
  ⟨selectionBd, fun x _ _ g v => by
    cases x with
    | member a p _ => exact ⟨Bnd.mono g.2 a v.1, Bnd.mono g.2 p v.2⟩
    | miss _ => trivial⟩

instance instValProd {α β : Type} [Val α] [Val β] : Val (α × β) :=
  ⟨fun s p => Val.val s p.1 ∧ Val.val s p.2, fun p _ _ g v => ⟨Val.mono p.1 _ _ g v.1, Val.mono p.2 _ _ g v.2⟩⟩
instance instValList {α : Type} [Val α] : Val (List α) :=
  ⟨fun s xs => ∀ x ∈ xs, Val.val s x, fun _ _ _ g v x hx => Val.mono x _ _ g (v x hx)⟩
instance instValOption {α : Type} [Val α] : Val (Option α) :=
  ⟨fun s o => ∀ x, o = some x → Val.val s x, fun _ _ _ g v x hx => Val.mono x _ _ g (v x hx)⟩
instance instValExcept {α : Type} [Val α] : Val (Except Error α) :=
  ⟨fun s o => ∀ x, o = .ok x → Val.val s x, fun _ _ _ g v x hx => Val.mono x _ _ g (v x hx)⟩

@[bp_simp] theorem val_free {α : Type} (s : EvalState) (x : α) : (valFree α).val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_bool (s : EvalState) (x : Bool) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_string (s : EvalState) (x : String) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_unit (s : EvalState) (x : Unit) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_int (s : EvalState) (x : Int) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_route (s : EvalState) (x : PlanRoute) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_admission (s : EvalState) (x : OpenAdmission) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_miss (s : EvalState) (x : DotMiss) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_error (s : EvalState) (x : Error) : Val.val s x ↔ True := Iff.rfl
@[bp_simp] theorem val_result (s : EvalState) (x : Result) : Val.val s x ↔ AddressInvariant.RV s.needs x := Iff.rfl
@[bp_simp] theorem val_counted (s : EvalState) (x : Result × Nat) :
    Val.val s x ↔ AddressInvariant.CRV s.needs x := Iff.rfl
@[bp_simp] theorem val_prepared (s : EvalState) (x : PreparedAlgorithmOutput) :
    Val.val s x ↔ AddressInvariant.PreparedV s.needs x := Iff.rfl
@[bp_simp] theorem val_algorithm (s : EvalState) (x : Algorithm) :
    Val.val s x ↔ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_expr (s : EvalState) (x : Expr) : Val.val s x ↔ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_propDef (s : EvalState) (x : PropDef) :
    Val.val s x ↔ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_resolved (s : EvalState) (x : ResolvedProperty) :
    Val.val s x ↔ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_terminal (s : EvalState) (x : AliasTerminal) :
    Val.val s x ↔ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_chaseEnd (s : EvalState) (x : AliasChaseEnd) :
    Val.val s x ↔ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_ctx (s : EvalState) (x : EvalCtx) :
    Val.val s x ↔ HeapAddressValidity.ValidCtx s.needs x ∧ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_item (s : EvalState) (x : CallableCallItem) :
    Val.val s x ↔ AddressInvariant.ItemV s.needs x ∧ bnd s.lexicalActivations.size x := Iff.rfl
@[bp_simp] theorem val_step_terminal (s : EvalState) : Val.val s RuntimeAliasStep.terminal ↔ True := Iff.rfl
@[bp_simp] theorem val_step_continue (s : EvalState) (a : Algorithm) :
    Val.val s (RuntimeAliasStep.continue a) ↔ bnd s.lexicalActivations.size a := Iff.rfl
@[bp_simp] theorem val_selection_member (s : EvalState) (a : Algorithm) (p : PropDef) (reads : List Nat) :
    Val.val s (DotSelection.member a p reads) ↔
      bnd s.lexicalActivations.size a ∧ bnd s.lexicalActivations.size p := Iff.rfl
@[bp_simp] theorem val_selection_miss (s : EvalState) (k : DotMiss) : Val.val s (DotSelection.miss k) ↔ True :=
  Iff.rfl
@[bp_simp] theorem val_pair {α β : Type} [Val α] [Val β] (s : EvalState) (a : α) (b : β) :
    Val.val s (a, b) ↔ Val.val s a ∧ Val.val s b := Iff.rfl
@[bp_simp] theorem val_some {α : Type} [Val α] (s : EvalState) (x : α) : Val.val s (some x) ↔ Val.val s x :=
  ⟨fun h => h x rfl, fun h y hy => by cases hy; exact h⟩
@[bp_simp] theorem val_none {α : Type} [Val α] (s : EvalState) : Val.val s (none : Option α) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩
@[bp_simp] theorem val_ok {α : Type} [Val α] (s : EvalState) (x : α) :
    Val.val s (Except.ok x : Except Error α) ↔ Val.val s x :=
  ⟨fun h => h x rfl, fun h y hy => by cases hy; exact h⟩
@[bp_simp] theorem val_err {α : Type} [Val α] (s : EvalState) (e : Error) :
    Val.val s (Except.error e : Except Error α) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩
@[bp_simp] theorem val_nil {α : Type} [Val α] (s : EvalState) : Val.val s ([] : List α) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩
@[bp_simp] theorem val_cons {α : Type} [Val α] (s : EvalState) (x : α) (xs : List α) :
    Val.val s (x :: xs) ↔ Val.val s x ∧ Val.val s xs :=
  ⟨fun h => ⟨h x List.mem_cons_self, fun y hy => h y (List.mem_cons_of_mem _ hy)⟩,
   fun h y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact h.2 y hy⟩

theorem Val.pmono {α : Type} [Val α] : PMono (fun (x : α) s => Val.val s x) := fun x => Val.mono x

/-! ## Cell writes, typed `mapM` rules -/

/-- A same-size cell write that keeps the suspension and whose result is valid in the heap and bounded keeps
    the state reached. -/
theorem reached_cellWrite {s : EvalState} (hs : Reached s) (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ c, s.needs[a]? = some c → (f c).suspension = c.suspension ∧
      AddressInvariant.CellV s.needs (f c) ∧ bnd s.lexicalActivations.size (f c)) :
    Reached { s with needs := s.needs.modify a f } := by
  refine ⟨AddressInvariant.inv_modify hs.inv a f (fun c hc => ⟨(hf c hc).1, (hf c hc).2.1⟩),
    fun b cell hcell => ?_, fun b cell hcell => ?_⟩
  · change (s.needs.modify a f)[b]? = some cell at hcell
    rw [CallPlan.modify_get] at hcell
    split at hcell
    · rename_i hab
      subst hab
      cases hc : s.needs[a]? with
      | none => rw [hc] at hcell; cases hcell
      | some c0 =>
        rw [hc] at hcell
        cases hcell
        rw [(hf c0 hc).1]
        exact hs.born a c0 hc
    · exact hs.born b cell hcell
  · change (s.needs.modify a f)[b]? = some cell at hcell
    rw [CallPlan.modify_get] at hcell
    split at hcell
    · rename_i hab
      subst hab
      cases hc : s.needs[a]? with
      | none => rw [hc] at hcell; cases hcell
      | some c0 =>
        rw [hc] at hcell
        cases hcell
        exact (hf c0 hc).2.2
    · exact hs.stored b cell hcell

theorem CSound.modify_cell {P : EvalState → Prop} {a : Nat} {f : NeedCell → NeedCell}
    (hf : ∀ s, P s → ∀ c, CellV s c → (f c).suspension = c.suspension ∧ CellV s (f c)) :
    CSound P (modify fun s => { s with needs := s.needs.modify a f } : EvalM Unit) (fun _ _ => True) := by
  intro _ s vs ps
  rw [modify_run]
  refine ⟨reached_cellWrite vs a f (fun c hc => ?_), ⟨by simp [Array.size_modify], Nat.le_refl _⟩,
    fun _ _ => trivial⟩
  obtain ⟨h1, h2, h3⟩ := hf s ps c ⟨vs.inv.cells a c hc, vs.stored a c hc⟩
  exact ⟨h1, h2, h3⟩

theorem CSound.mapM_nat {α : Type} {P : EvalState → Prop} {f : α → EvalM Nat} {xs : List α}
    (hf : ∀ x ∈ xs, CSound P (f x) (fun a s => a < s.needs.size)) :
    CSound P (xs.mapM f) (fun ys s => ValidAddresses s ys) :=
  CSound.mapM (q := fun (a : Nat) s => a < s.needs.size) (fun _ _ _ g v => Nat.lt_of_lt_of_le v g.1) xs hf

theorem CSound.mapM_result {α : Type} {P : EvalState → Prop} {f : α → EvalM Result} {xs : List α}
    (hf : ∀ x ∈ xs, CSound P (f x) (fun r s => RV s r)) :
    CSound P (xs.mapM f) (fun ys s => RLV s ys) :=
  CSound.mapM (q := fun r s => RV s r) (fun _ _ _ g v => AddressInvariant.RV.mono g.1 v) xs hf

theorem CSound.mapM_true {α β : Type} {P : EvalState → Prop} {f : α → EvalM β} {xs : List α}
    (hf : ∀ x ∈ xs, CSound P (f x) (fun _ _ => True)) :
    CSound P (xs.mapM f) (fun _ _ => True) :=
  CSound.true_post (CSound.mapM (q := fun _ _ => True) PMono.true xs hf)

theorem CSound.mapM_val {α β : Type} [Val β] {P : EvalState → Prop} {f : α → EvalM β} {xs : List α}
    (hf : ∀ x ∈ xs, CSound P (f x) (fun r s => Val.val s r)) :
    CSound P (xs.mapM f) (fun ys s => Val.val s ys) :=
  CSound.mapM (q := fun r s => Val.val s r) Val.pmono xs hf

theorem CSound.mapM_sourced {α : Type} {P : EvalState → Prop} {f : α → EvalM NeedSupply.Sourced} {xs : List α}
    (hf : ∀ x ∈ xs, CSound P (f x) (fun p s => p.1 < s.needs.size ∧ Bd s p.2)) :
    CSound P (xs.mapM f) (fun ys s => ValidSourced s ys) :=
  CSound.conseq
    (CSound.mapM (q := fun (p : NeedSupply.Sourced) s => p.1 < s.needs.size ∧ Bd s p.2)
      (fun _ _ _ g v => ⟨Nat.lt_of_lt_of_le v.1 g.1, Bnd.mono g.2 _ v.2⟩) xs hf)
    (fun _ _ _ h => ⟨fun p m => (h p m).1, fun p m => ⟨trivial, (h p m).2⟩⟩)

theorem CSound.mapM_cand {α : Type} {P : EvalState → Prop} {f : α → EvalM (Nat × Nat)} {xs : List α}
    (hf : ∀ x ∈ xs, CSound P (f x) (fun c s => c.1 < s.needs.size ∧ c.2 < s.needs.size)) :
    CSound P (xs.mapM f) (fun ys s => CandV s ys) :=
  CSound.mapM (q := fun (c : Nat × Nat) s => c.1 < s.needs.size ∧ c.2 < s.needs.size)
    (fun _ _ _ g v => ⟨Nat.lt_of_lt_of_le v.1 g.1, Nat.lt_of_lt_of_le v.2 g.1⟩) xs hf

attribute [bp_spec] CSound.rec_call get_spec CSound.lift CSound.liftM CSound.attempt CSound.withCtx
  CSound.withMissingOutputCtx CSound.withNestedMissingOutput CSound.withMissingOutputNesting CSound.modify_cell
  CSound.mapM_nat CSound.mapM_result CSound.mapM_sourced CSound.mapM_cand CSound.captureMeta
attribute [bp_spec] CSound.attempt_true CSound.withCtx_true CSound.withMissingOutputCtx_true
  CSound.withNestedMissingOutput_true CSound.withMissingOutputNesting_true

attribute [bp_fwd] GotS.gotV GotS.cellB ExcS.ok ExcS.of_eq
attribute [bp_lemmas] GotS.cellB ExcS.ok

/-! ## The procedure -/

/-- Bind through a REGISTERED atomic operation (extended next to each contract). -/
syntax "bp_bind_spec" : tactic
/-- A registered atomic operation in tail position. -/
syntax "bp_tail_spec" : tactic
/-- Extra leaf-solving steps (extended by later modules). -/
syntax "bp_leaf_ext" : tactic
/-- Callback-contract discharge (extended by later modules). -/
syntax "bp_cb" : tactic

macro_rules | `(tactic| bp_leaf_ext) => `(tactic| fail "no leaf extension")
macro_rules | `(tactic| bp_cb) => `(tactic| fail "no callback contract")
macro_rules | `(tactic| bp_bind_spec) => `(tactic| fail "no registered contract")
macro_rules | `(tactic| bp_tail_spec) => `(tactic| fail "no registered contract")


open Lean Meta Elab Tactic in
/-- Destructs every conjunction hypothesis (recursively), clearing it. A bound of a record (`bnd` at a
    structure instance) is the conjunction of the bounds of its fields. -/
elab "bp_split_ands" : tactic => do
  let rec loop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | Nat.succ fuel =>
      let goal ← getMainGoal
      let found ← goal.withContext do
        for d in (← getLCtx) do
          unless d.isImplementationDetail do
            let t ← withTransparency .instances (whnf (← instantiateMVars d.type))
            if t.isAppOfArity ``And 2 then return some (d.fvarId, t)
        return none
      match found with
      | none => pure ()
      | some (fv, t) =>
        let goal ← goal.replaceLocalDeclDefEq fv t
        let gs ← goal.cases fv
        replaceMainGoal (gs.toList.map (·.mvarId))
        loop fuel
  loop 200

open Lean Meta Elab Tactic in
/-- Forward saturation of a leaf (two rounds): every `bp_fwd` lemma whose explicit premises are
    all matched (with backtracking) by hypotheses adds its conclusion, unless already present. -/
elab "bp_fwd" : tactic => do
  let lemmas := (← Lean.labelled `ht_fwd) ++ (← Lean.labelled `bp_fwd)
  for _ in [0:3] do
    let goal ← getMainGoal
    let g ← goal.withContext do
      let mut g := goal
      let hyps := (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d
      let mut known : Array Lean.Expr := hyps.map (·.type)
      for L in lemmas do
        let c ← mkConstWithFreshMVarLevels L
        let (args, binfos, _) ← forallMetaTelescope (← inferType c)
        let explicit := (List.range args.size).filter (fun i => binfos[i]! == .default)
        -- backtracking assignment of the explicit premises
        let rec search (todo : List Nat) : MetaM (List (Array Lean.Expr)) := do
          match todo with
          | [] =>
            let pf ← instantiateMVars (mkAppN c args)
            if pf.hasExprMVar then return [] else return [#[pf]]
          | i :: rest =>
            let mut out := []
            for d in hyps do
              let saved ← saveState
              if ← withTransparency .instances (isDefEq (← inferType args[i]!) d.type) then
                if ← isDefEq args[i]! d.toExpr then
                  out := out ++ (← search rest)
              restoreState saved
              if out.length > 4 then break
            return out
        let found ← search explicit
        for pfs in found do
          let pf := pfs[0]!
          let ty := (← instantiateMVars (← inferType pf)).headBeta
          let dup ← known.anyM (fun k => withTransparency .instances (isDefEq k ty))
          unless dup do
            let (_, g') ← (← g.assert `fwd ty pf).intro1P
            g := g'
            known := known.push ty
      return g
    replaceMainGoal [g]

set_option hygiene false in
/-- A cell record update whose untouched fields stay valid. -/
macro "bp_cell_upd" : tactic => `(tactic| first
  | (apply KatLang.AddressInvariant.CellV.with_state)
  | (apply KatLang.AddressInvariant.CellV.with_plan)
  | (apply KatLang.AddressInvariant.CellV.with_callee)
  | (apply KatLang.AddressInvariant.CellV.with_receiver)
  | (apply KatLang.AddressInvariant.CellV.with_callable)
  | (apply KatLang.AddressInvariant.CellV.with_route))

/-- The conclusion of a goal after all its binders. -/
def bpConclusion (ty : Lean.Expr) : Lean.Expr :=
  match ty with
  | .forallE _ _ b _ => bpConclusion b
  | e => e

open Lean Meta Elab Tactic in
/-- The head constant of a proposition after reducible unfolding: a bound of a typed value (`bnd`) is indexed
    by its own predicate, so a lemma stated with `BCtx` meets a goal stated with `bnd`. -/
def bpPropHead (t : Lean.Expr) : MetaM (Option Name) := do
  let t ← withTransparency .instances (whnf t.headBeta)
  match t.getAppFn with
  | .const c _ => return some c
  | _ => return none

open Lean Meta Elab Tactic in
/-- Head-indexed backward search: a goal is closed by a hypothesis, or by a `bp_lemmas` lemma
    whose conclusion has the goal's head constant (applied at reducible transparency), its
    premises solved recursively, with backtracking, to depth `d`. -/
partial def bpBwd (lemmas : Array (Name × Option Name)) (d : Nat) (g : MVarId) : MetaM Bool := do
  if ← g.isAssigned then return true
  let ty ← instantiateMVars (← g.getType)
  -- assumption first
  let ok ← g.withContext do
    for decl in (← getLCtx) do
      unless decl.isImplementationDetail do
        let saved ← saveState
        if ← withTransparency .instances (isDefEq decl.type ty) then
          g.assign decl.toExpr
          return true
        restoreState saved
    return false
  if ok then return true
  if ty.isConstOf ``True then g.assign (mkConst ``True.intro); return true
  if d == 0 then return false
  -- a premise whose subject is still unknown is closed by a hypothesis or not at all
  if ty.hasExprMVar then return false
  if ty.isForall then
    let (_, g') ← g.intros
    return ← bpBwd lemmas (d - 1) g'
  let head ← bpPropHead ty
  let head0 : Option Name := match ty.headBeta.getAppFn with | .const c _ => some c | _ => none
  for (L, lh) in lemmas do
    if lh != head && lh != head0 then continue
    let saved ← saveState
    try
      let gs ← g.withContext <| withTransparency .instances (g.apply (← mkConstWithFreshMVarLevels L))
      let mut allOk := true
      for sg in gs do
        unless ← bpBwd lemmas (d - 1) sg do
          allOk := false
          break
      if allOk then return true
      restoreState saved
    catch _ => restoreState saved
  -- a bound of a container (`bnd` at a list or an option) is a quantified fact
  let tyW ← withTransparency .instances (whnf ty)
  if tyW.isForall then
    let g1 ← g.replaceTargetDefEq tyW
    let (_, g') ← g1.intros
    return ← bpBwd lemmas (d - 1) g'
  return false

open Lean Meta Elab Tactic in
/-- The conclusion heads of the `bp_lemmas` lemmas. -/
def bpLemmaHeads : MetaM (Array (Name × Option Name)) := do
  let env ← getEnv
  let ls := (← Lean.labelled `ht_lemmas) ++ (← Lean.labelled `bp_lemmas)
  ls.mapM fun L => do
    match env.find? L with
    | some info => return (L, ← forallTelescope info.type fun _ concl => bpPropHead concl)
    | none => return (L, none)

open Lean Meta Elab Tactic in
/-- The validity lemmas every leaf may use (`bpBwd`, depth 5). -/
elab "bp_sbe" : tactic => do
  let g ← getMainGoal
  let lemmas ← bpLemmaHeads
  if ← bpBwd lemmas 6 g then replaceMainGoal []
  else throwError "bp_sbe: no proof"

open Lean Meta Elab Tactic in
/-- Forward step of a leaf: every hypothesis `∀ s, A s → B s` (a requirement handed down by a
    contract) is instantiated at every state `s` of the context for which `A s` is a hypothesis. -/
elab "bp_specialize_reqs" : tactic => do
  let goal ← getMainGoal
  let g ← goal.withContext do
    let mut g := goal
    let lctx ← getLCtx
    let heaps := lctx.foldl (init := #[]) fun acc d =>
      if !d.isImplementationDetail && d.type.isConstOf ``KatLang.EvalState then acc.push d.toExpr else acc
    for d in lctx do
      unless d.isImplementationDetail do
        let t ← instantiateMVars d.type
        if t.isForall && t.bindingDomain!.isConstOf ``KatLang.EvalState then
          for heap in heaps do
            let t1 ← instantiateForall t #[heap]
            if t1.isForall && !t1.bindingBody!.hasLooseBVars then
              let a := t1.bindingDomain!
              for e in lctx do
                unless e.isImplementationDetail do
                  if ← withTransparency .instances (isDefEq e.type a) then
                    let pf := mkApp2 d.toExpr heap e.toExpr
                    let pty ← inferType pf
                    let (_, g') ← (← g.assert `hreq_inst pty pf).intro1P
                    g := g'
    return g
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- Beta-reduces every hypothesis and the target. -/
elab "bp_beta_all" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let mut g := goal
    for d in (← getLCtx) do
      unless d.isImplementationDetail do
        let t ← instantiateMVars d.type
        let t' := t.headBeta
        if t' != t then
          g ← g.replaceLocalDeclDefEq d.fvarId t'
    let ty ← instantiateMVars (← g.getType)
    g ← g.replaceTargetDefEq (← Core.betaReduce ty)
    replaceMainGoal [g]

set_option hygiene false in
/-- The state-carried predicates as their E-5 and activation-bound atoms. -/
macro "bp_unwrap" : tactic => `(tactic|
    simp only [KatLang.BornPass.Bd, KatLang.BornPass.RV, KatLang.BornPass.CRV, KatLang.BornPass.RLV,
      KatLang.BornPass.CRLV, KatLang.BornPass.VEV, KatLang.BornPass.OptAddr, KatLang.BornPass.CandV,
      KatLang.BornPass.PreparedV, KatLang.BornPass.OptRLV, KatLang.BornPass.OptSliceV, KatLang.BornPass.OptActV,
      KatLang.BornPass.ActV, KatLang.BornPass.StateV, KatLang.BornPass.ValidAddresses,
      KatLang.BornPass.ValidNeedEnv, KatLang.BornPass.ValidCtx, KatLang.BornPass.ValidSourced,
      KatLang.BornPass.RAV, KatLang.BornPass.RALV, KatLang.BornPass.OriginV, KatLang.BornPass.ItemV,
      KatLang.BornPass.ItemLV, KatLang.BornPass.SuffixV, KatLang.BornPass.SuffixLV, KatLang.BornPass.BoundV,
      KatLang.BornPass.SupplyV, KatLang.BornPass.SuspV, KatLang.BornPass.PlanV, KatLang.BornPass.CellV,
      KatLang.BornPass.CallPre, KatLang.BornPass.CallPost, KatLang.BornPass.ShapeV] at *)

set_option hygiene false in
/-- The normal form of a leaf's facts: the state-carried predicates as their E-5 and activation-bound atoms, the
    request contracts by cases, and a bound of a constructed value as the bounds of its parts. -/
macro "bp_norm" : tactic => `(tactic|
    simp only [bp_simp, KatLang.BornPass.Bd, KatLang.BornPass.RV, KatLang.BornPass.CRV, KatLang.BornPass.RLV,
      KatLang.BornPass.CRLV, KatLang.BornPass.VEV, KatLang.BornPass.OptAddr, KatLang.BornPass.CandV,
      KatLang.BornPass.PreparedV, KatLang.BornPass.OptRLV, KatLang.BornPass.OptSliceV, KatLang.BornPass.OptActV,
      KatLang.BornPass.ActV, KatLang.BornPass.StateV, KatLang.BornPass.ValidAddresses,
      KatLang.BornPass.ValidNeedEnv, KatLang.BornPass.ValidCtx, KatLang.BornPass.ValidSourced,
      KatLang.BornPass.RAV, KatLang.BornPass.RALV, KatLang.BornPass.OriginV, KatLang.BornPass.ItemV,
      KatLang.BornPass.ItemLV, KatLang.BornPass.SuffixV, KatLang.BornPass.SuffixLV, KatLang.BornPass.BoundV,
      KatLang.BornPass.SupplyV, KatLang.BornPass.SuspV, KatLang.BornPass.PlanV, KatLang.BornPass.CellV,
      KatLang.BornPass.CallPre, KatLang.BornPass.CallPost, KatLang.BornPass.ShapeV,
      KatLang.AddressInvariant.CallPre, KatLang.AddressInvariant.CallPost,
      KatLang.HeapInsertionCellsBorn.CallPreB, KatLang.HeapInsertionCellsBorn.CallPostB,
      KatLang.AddressInvariant.SuspV, KatLang.AddressInvariant.SupplyV, KatLang.AddressInvariant.OriginV,
      KatLang.AddressInvariant.SuffixV, KatLang.AddressInvariant.StateV, KatLang.AddressInvariant.PlanV,
      and_true, true_and, implies_true, forall_const, imp_and, forall_and] at *)

set_option hygiene false in
/-- A leaf obligation: the accumulated facts imply a requirement or the final postcondition. -/
macro "bp_leaf_core" : tactic => `(tactic| (
    intros
    try bp_split_ands
    try bp_specialize_reqs
    try bp_norm
    try bp_split_ands
    all_goals (try bp_fwd)
    all_goals (try bp_norm)
    all_goals (try bp_split_ands)
    all_goals (try bp_fwd)
    all_goals (try bp_split_ands)
    all_goals repeat' (first
      | exact True.intro
      | assumption
      | rfl
      | bp_leaf_ext
      | (with_reducible_and_instances apply And.intro)
      | bp_cell_upd
      | bp_sbe
      | split)
    done))

open Lean Meta Elab Tactic in
/-- A matched term written back for its pattern in the target: for a hypothesis `t = C xs` with `C` a constructor
    and `t` no variable, the occurrences of `C xs` become `t`, so the lemmas about `t` apply. -/
elab "bp_fold_eqs" : tactic => do
  let goal ← getMainGoal
  let g ← goal.withContext do
    let mut g := goal
    for d in (← getLCtx) do
      unless d.isImplementationDetail do
        let t ← instantiateMVars d.type
        if let some (_, lhs, rhs) := t.eq? then
          if !lhs.isFVar then
            if let some c := rhs.getAppFn.constName? then
              if ((← getEnv).find? c).any (·.isCtor) then
                try
                  let target ← instantiateMVars (← g.getType)
                  let r ← g.rewrite target d.toExpr (symm := true)
                  g ← g.replaceTargetEq r.eNew r.eqProof
                catch _ => pure ()
    return g
  replaceMainGoal [g]

set_option hygiene false in
/-- A leaf, and again with every variable equation substituted when the facts are stated of a matched variable. -/
macro "bp_leaf" : tactic =>
  `(tactic| first | bp_leaf_core | (intros; subst_vars; bp_leaf_core) | (intros; bp_fold_eqs; bp_leaf_core))

/-- One atomic monotonicity step: an E-5 atom over the heap, an activation bound, a request contract. -/
macro "bp_mono_atom" g:term : tactic => `(tactic| with_reducible_and_instances first
  | exact KatLang.HeapAddressValidity.ValidCtx.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.VEV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.RV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.CRV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.RLV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.CRLV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.RAV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.RALV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.ItemV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.ItemLV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.OriginV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.SuffixV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.SuffixLV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.BoundV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.SupplyV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.PreparedV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.OptRLV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.OptAddr.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.HeapAddressValidity.ValidSourced.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.HeapAddressValidity.ValidAddresses.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.HeapAddressValidity.ValidNeedEnv.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact Nat.lt_of_lt_of_le ‹_› (KatLang.BornPass.growsHeap $g)
  | exact Nat.lt_of_lt_of_le ‹_› (KatLang.BornPass.growsActs $g)
  | exact KatLang.AddressInvariant.OptSliceV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.OptActV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.ActV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.CellV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.SuspV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.AddressInvariant.CandV.mono (KatLang.BornPass.growsHeap $g) ‹_›
  | exact KatLang.HeapInsertionCellsBorn.Bnd.mono (KatLang.BornPass.growsActs $g) _ ‹_›
  | exact KatLang.HeapInsertionCellsBorn.shapeBnd_mono (KatLang.BornPass.growsActs $g) ‹_›
  | exact KatLang.HeapInsertionCellsBorn.callPreB_mono (KatLang.BornPass.growsActs $g) _ ‹_›
  | exact KatLang.HeapInsertionCellsBorn.callPostB_mono (KatLang.BornPass.growsActs $g) _ _ ‹_›
  | exact True.intro)

/-- A precondition-monotonicity side goal. -/
syntax "bp_hmono" : tactic
set_option hygiene false in
macro_rules | `(tactic| bp_hmono) => `(tactic| first | assumption | (intro _ _ g v; (try bp_unwrap); bp_split_ands; repeat' (first | (exact ‹GMono _› _ _ g ‹_›) | bp_mono_atom g | (with_reducible_and_instances apply And.intro) | (intro _ _; bp_mono_atom g) | exact ‹_›)))

set_option hygiene false in
/-- A postcondition-monotonicity side goal. -/
syntax "bp_pmono" : tactic
set_option hygiene false in
macro_rules | `(tactic| bp_pmono) => `(tactic| first
  | exact KatLang.BornPass.callPost_pmono _
  | exact KatLang.BornPass.GotS.mono
  | exact KatLang.BornPass.PMono.true
  | (apply KatLang.BornPass.ExcS.mono; bp_pmono)
  | (intro _ _ _ g v; (try bp_unwrap); bp_split_ands
     repeat' (first | bp_mono_atom g | (with_reducible_and_instances apply And.intro) | (intro _ _; bp_mono_atom g) | exact ‹_›)))



macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.BornPass.Val.mono _ _ _ $g ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.AddressInvariant.callPre_mono _ _ _ (KatLang.BornPass.growsHeap $g) ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.AddressInvariant.callPost_mono _ _ _ _ (KatLang.BornPass.growsHeap $g) ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.BornPass.GotS.mono _ _ _ $g ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.BornPass.ExcS.mono (by bp_pmono) _ _ _ $g ‹_›)

/-- The evaluator helpers `rec.f args` are `rec (.f args)`; a DERIVED answer (`rec.eval …`,
    `rec.applyBuiltin …`, `rec.lookupLexical …`: a projection of its twin's answer, or its twin) is
    its definition over its twin (the shared list `evalrec_unfold`, `EvaluatorCore`). Local
    definitions are kept (`zeta := false`): `bp_step` reduces one when it reaches it. -/
macro "bp_unfold_rec" : tactic => `(tactic| evalrec_unfold (config := { proj := false, zeta := false }) [])

open Lean Meta Elab Tactic

/-- The `CSound` components of a goal: `(m, P)`. -/
def bpGoal? (ty : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  if ty.isAppOfArity ``CSound 4 then some (ty.getArg! 2, ty.getArg! 1) else none

/-- What a computation is, for the procedure. -/
inductive BpKind where
  | bind (x : Lean.Expr)
  | pure
  | branch
  | letE
  | map
  | throw
  | fvarApp
  | const (c : Name)
  | other

def bpThrowConsts : List Name :=
  [``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe, ``EvalM.error]

def bpClassify (m : Lean.Expr) : MetaM BpKind := do
  let m := m.headBeta
  if m.isLet then return .letE
  let fn := m.getAppFn
  match fn with
  | .const c _ =>
    if c == ``Bind.bind && m.getAppNumArgs == 6 then return .bind (m.getArg! 4)
    if c == ``Pure.pure then return .pure
    if c == ``Functor.map then return .map
    if c ∈ bpThrowConsts then return .throw
    if c == ``ite || c == ``dite then return .branch
    if (← Lean.Meta.isMatcher c) then return .branch
    return .const c
  | .fvar _ => return .fvarApp
  | _ => return .other

/-- Zeta-reduces the top-level local definitions of the computation (and of a bind head). -/
def bpZeta (m : Lean.Expr) : Lean.Expr := Id.run do
  let mut e := m
  for _ in [0:10000] do
    match e with
    | .letE _ _ v b _ => e := b.instantiate1 v
    | .mdata _ e' => e := e'
    | _ => break
  return e

def bpReplaceComputation (goal : MVarId) (ty m' : Lean.Expr) : MetaM MVarId :=
  goal.replaceTargetDefEq (mkAppN ty.getAppFn #[ty.getArg! 0, ty.getArg! 1, m', ty.getArg! 3])

/-- Unfolds the head constant `c` of `x` (non-recursive definitions only). -/
def bpUnfoldConst (goal : MVarId) (c : Name) : MetaM MVarId := do
  let g' ← Lean.Meta.unfoldTarget goal c
  let ty' ← instantiateMVars (← g'.getType)
  if (ty'.find? (fun e => e.isConstOf c)).isSome then
    throwError "bp: {c} is recursive (register a contract)"
  return g'

/-- A `match` whose discriminants are constructor applications, reduced. -/
def bpReduceMatch (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  match ← Lean.Meta.reduceMatcher? e with
  | .reduced e' => return some e'.headBeta
  | _ => return none


/-- The head key of a contract's computation (`none` for a callback, i.e. a bound variable). -/
def bpSpecKey? (t : Lean.Expr) : Option (Option Name) :=
  let concl := bpConclusion t
  if concl.isAppOfArity ``CSound 4 then
    let m := (concl.getArg! 2).headBeta
    match m.getAppFn with
    | .const c _ => some (some c)
    | .bvar _ => some none
    | _ => none
  else none

/-- The registered contracts whose computation head is `key`. -/
def bpSpecsFor (key : Option Name) : MetaM (List Name) := do
  let all ← Lean.labelled `bp_spec
  let env ← getEnv
  return all.toList.filter fun L =>
    match env.find? L with
    | some info => bpSpecKey? info.type == some key
    | none => false

/-- Applies `L : … → CSound P (op …) Post` to a goal `CSound P x ?Q`; returns its premises,
    those that are hypotheses (callback contracts, the recursive answer's contract) closed. -/
def bpApplySpec (goal : MVarId) (L : Name) : MetaM (List MVarId) := do
  let c ← mkConstWithFreshMVarLevels L
  let gs ← withReducible (goal.apply c)
  let mut rest := []
  for g in gs do
    if ← g.isAssigned then continue
    let closed ← try (withReducible g.assumption); pure true catch _ => pure false
    unless closed do rest := rest ++ [g]
  return rest

/-- Bind (`bind := true`) or tail use of the first registered contract matching the head of the
    computation. -/
def bpTrySpecs (bind : Bool) (key : Option Name) : TacticM Bool := do
  let goal ← getMainGoal
  -- local contract hypotheses first
  let hypOk ← goal.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless (bpConclusion t).isAppOfArity ``CSound 4 do continue
      let saved ← saveState
      try
        let (xs, _, _) ← forallMetaTelescope t
        let happ := mkAppN d.toExpr xs
        -- a hypothesis generalized over its precondition is used at the current one
        let hty := (← instantiateMVars (← inferType happ)).cleanupAnnotations
        let gty0 := (← instantiateMVars (← goal.getType)).cleanupAnnotations
        unless hty.isAppOfArity ``CSound 4 && gty0.isAppOfArity ``CSound 4 do throwError "bp: hypothesis shape"
        if (hty.getArg! 1).getAppFn.isMVar then
          discard <| isDefEq (hty.getArg! 1) (gty0.getArg! 1)
        let ofh ← mkConstWithFreshMVarLevels ``CSound.of_hyp
        let (oargs, _, _) ← forallMetaTelescopeReducing (← inferType ofh) (some 6)
        unless ← isDefEq (← inferType oargs[5]!) (← inferType happ) do throwError "bp: hyp type"
        unless ← isDefEq oargs[5]! happ do throwError "bp: hyp"
        let pf := mkAppN ofh oargs
        let gty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
        let tailMVar := (gty.getArg! 3).getAppFn.isMVar
        let target ← if bind then do
            let gs ← goal.apply (← mkConstWithFreshMVarLevels ``CSound.bind)
            pure (gs.head!, gs.tail)
          else if tailMVar then pure (goal, [])
          else do
            let gs ← goal.apply (← mkConstWithFreshMVarLevels ``CSound.conseq)
            pure (gs.head!, gs.tail)
        let prem ← withReducible (target.1.apply pf)
        -- the hypothesis's own premises become goals
        let mut extra := []
        for x in xs do
          if !(← x.mvarId!.isAssigned) && (← isProp (← inferType x)) then extra := extra ++ [x.mvarId!]
        replaceMainGoal (prem ++ extra ++ target.2)
        return true
      catch _ => restoreState saved
    return false
  if hypOk then return true
  let specs ← bpSpecsFor key
  -- tail use with a concrete postcondition: first every contract whose postcondition matches
  unless bind do
    let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    unless (ty.getArg! 3).getAppFn.isMVar do
      for L in specs do
        let saved ← saveState
        try
          let prem ← bpApplySpec goal L
          replaceMainGoal prem
          return true
        catch _ => restoreState saved
  for L in specs do
    let saved ← saveState
    try
      if bind then
        let gs ← goal.apply (← mkConstWithFreshMVarLevels ``CSound.bind)
        -- goals: hm, hq, hf (implicit mvars are assigned or remain natural)
        match gs with
        | hm :: rest =>
          let prem ← bpApplySpec hm L
          replaceMainGoal (prem ++ rest)
          return true
        | [] => throwError "bp: bind"
      else
        -- an unknown (metavariable) or matching postcondition is the contract's own; otherwise weaken
        let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
        if (ty.getArg! 3).getAppFn.isMVar then
          let prem ← bpApplySpec goal L
          replaceMainGoal prem
          return true
        let gs ← goal.apply (← mkConstWithFreshMVarLevels ``CSound.conseq)
        match gs with
        | hm :: rest =>
          let prem ← bpApplySpec hm L
          replaceMainGoal (prem ++ rest)
          return true
        | [] => throwError "bp: tail"
    catch _ => restoreState saved
  return false

/-- Result types that carry neither a need address nor a scope level (text, flags, routes, …). An
    `OpenAdmission` (ledger R-1, the `open`-target rule) holds lexical-activation serials and an error:
    no need address and no scope chain. -/
partial def bpAddressFree (t : Lean.Expr) : Bool :=
  match t.getAppFn with
  | .const c _ =>
    if c ∈ [``Bool, ``String, ``Unit, ``PUnit, ``Int, ``KatLang.PlanRoute, ``KatLang.OpenAdmission,
        ``KatLang.DotMiss] then true
    else if c == ``Option || c == ``List then
      if t.getAppNumArgs == 1 then bpAddressFree (t.getArg! 0) else false
    else if c == ``Prod then
      t.getAppNumArgs == 2 && bpAddressFree (t.getArg! 0) && bpAddressFree (t.getArg! 1)
    else if c == ``Except then
      t.getAppNumArgs == 2 && bpAddressFree (t.getArg! 1)
    else false
  | _ => false

/-- One step of the procedure on the main goal. -/
elab "bp_step" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  match bpGoal? ty with
  | none =>
    if ty.isAppOf ``PMono then evalTactic (← `(tactic| bp_pmono))
    else if ty.isAppOf ``GMono then evalTactic (← `(tactic| bp_hmono))
    else if ty.isForall && (bpConclusion ty).isAppOf ``GMono then
      evalTactic (← `(tactic| (intro; bp_hmono)))
    else if ty.isForall then
      -- a continuation `∀ a, CSound …` or a leaf
      if (bpGoal? (bpConclusion ty)).isSome then
        evalTactic (← `(tactic| intro_syntactic))
      else evalTactic (← `(tactic| bp_leaf))
    else evalTactic (← `(tactic| bp_leaf))
  | some (m, _) =>
    let m ← instantiateMVars m
    match ← bpClassify m with
    | .letE => replaceMainGoal [← bpReplaceComputation goal ty (bpZeta m)]
    | .pure =>
      -- A trailing `pure` whose postcondition is still UNKNOWN (a metavariable: this computation is
      -- the argument of a wrapper or an attempt, or a bind head, whose contract takes its
      -- postcondition from it) has no postcondition to prove, so it is given the validity of its
      -- result TYPE (`Val`): none for a type that holds neither a need address nor a scope level;
      -- the address validity and the activation bound of every other. The leaf is then the ordinary
      -- one: the accumulated facts imply it.
      if (ty.getArg! 3).getAppFn.isMVar then
        let α ← whnfR (← instantiateMVars (ty.getArg! 0))
        if bpAddressFree α then
          evalTactic (← `(tactic| refine CSound.pure (Q := fun _ _ => True) _ ?_))
        else
          evalTactic (← `(tactic| first
            | refine CSound.pure (Q := fun r h => KatLang.BornPass.Val.val h r) _ ?_
            | fail "bp: a trailing `pure` under an unknown postcondition, at a result type with no registered validity"))
      else evalTactic (← `(tactic| refine CSound.pure _ ?_))
    | .throw => evalTactic (← `(tactic| first | exact CSound.throw _ | exact CSound.error _))
    | .branch =>
      match ← bpReduceMatch m with
      | some m' => replaceMainGoal [← bpReplaceComputation goal ty m']
      | none => evalTactic (← `(tactic| split))
    | .map => evalTactic (← `(tactic| apply CSound.map_tail))
    | .fvarApp =>
      try evalTactic (← `(tactic| bp_tail_spec))
      catch _ =>
        unless ← bpTrySpecs false none do throwError "bp: no contract for the callback {m}"
    | .other =>
      let m' ← whnfCore m
      if m' == m then throwError "bp: stuck on {m}"
      replaceMainGoal [← bpReplaceComputation goal ty m']
    | .const c =>
      if ← bpTrySpecs false (some c) then return
      try evalTactic (← `(tactic| bp_tail_spec))
      catch _ =>
        let m' ← whnfCore m
        if m' != m then replaceMainGoal [← bpReplaceComputation goal ty m']
        else replaceMainGoal [← bpUnfoldConst goal c]
    | .bind x =>
      let x ← instantiateMVars x
      match ← bpClassify x with
      | .pure => evalTactic (← `(tactic| apply CSound.pure_bind))
      | .bind _ => evalTactic (← `(tactic| apply CSound.bind_assoc))
      | .map => evalTactic (← `(tactic| apply CSound.map_bind))
      | .throw => evalTactic (← `(tactic| first | exact CSound.throw_bind _ _ | exact CSound.error_bind _ _))
      | .branch =>
        match ← bpReduceMatch x with
        | some x' =>
          let m' := mkAppN m.getAppFn (m.getAppArgs.set! 4 x')
          replaceMainGoal [← bpReplaceComputation goal ty m']
        | none => evalTactic (← `(tactic| split))
      | .letE =>
        let f := m.getArg! 5
        let m' := mkAppN m.getAppFn (m.getAppArgs.set! 4 (bpZeta x) |>.set! 5 f)
        replaceMainGoal [← bpReplaceComputation goal ty m']
      | .fvarApp =>
        try evalTactic (← `(tactic| bp_bind_spec))
        catch _ =>
          unless ← bpTrySpecs true none do throwError "bp: no contract for the callback {x}"
      | .other =>
        let x' ← whnfCore x
        if x' == x then throwError "bp: stuck on bind head {x}"
        let m' := mkAppN m.getAppFn (m.getAppArgs.set! 4 x')
        replaceMainGoal [← bpReplaceComputation goal ty m']
      | .const c =>
        -- a wrapper binding a value with no address and no scope level: atomize it with the trivial
        -- postcondition
        let α ← whnfR (← instantiateMVars (m.getArg! 2))
        if (c == ``KatLang.withCtx || c == ``KatLang.withMissingOutputCtx ||
            c == ``KatLang.withNestedMissingOutput || c == ``KatLang.withMissingOutputNesting ||
            c == ``KatLang.evalAttempt) &&
            bpAddressFree α then
          evalTactic (← `(tactic| refine CSound.bind (Q := fun _ _ => True) ?_ PMono.true ?_))
          return
        if ← bpTrySpecs true (some c) then return
        try evalTactic (← `(tactic| bp_bind_spec))
        catch _ =>
          let x' ← whnfCore x
          if x' != x then
            let m' := mkAppN m.getAppFn (m.getAppArgs.set! 4 x')
            replaceMainGoal [← bpReplaceComputation goal ty m']
          else
            -- an unregistered helper: when its result type carries no need address and no scope
            -- level, prove it separately with the trivial postcondition; otherwise inline it in place
            let α ← whnfR (← instantiateMVars (m.getArg! 2))
            if bpAddressFree α then
              evalTactic (← `(tactic| refine CSound.bind (Q := fun _ _ => True) ?_ PMono.true ?_))
            else
              match x.getAppFn with
              | .const c _ => replaceMainGoal [← bpUnfoldConst goal c]
              | _ => throwError "bp: stuck on bind head {x}"

/-- The whole procedure. -/
macro "bp_tac" : tactic => `(tactic| without_info_trees ((try bp_unfold_rec) <;> repeat' (first | disc_absurd | (bp_beta_all; bp_step) | bp_step)))



end KatLang.BornPass
