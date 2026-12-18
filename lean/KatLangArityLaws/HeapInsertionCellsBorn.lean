import KatLangArityLaws.HeapInsertionProbeSettles
import KatLangArityLaws.AddressInvariantProduction

open KatLang KatLang.EvaluatorCore

/-!
# Born cells at reached requests (ledger E-18.11, E-5, E-37)

`HeapInsertionProbeSettles.lean` proves the retained-collector probe fuel-stable on every state whose cells are
born (`CellsBorn`, `probeFuel_evalUnbounded`). This module proves where born cells come from along a run. The
evaluator's fuel rule is unchanged: nothing here edits `lean/KatLang.lean`.

* **§1. Request entries from an endpoint contract.** If the postcondition excludes an incomplete answer in some
  state, a body preserving the contract can only ask inside its precondition (`Contract.asks`). Otherwise a
  recursive answer could stop it in the excluded state. If the postcondition also permits an incomplete answer
  in the entry state, every entry in the ordinary fuel history satisfies the precondition (`Contract.history_entries`).
* **§2. The address invariant at every reached request.** E-5's body theorem (`AddressInvariant.evalStep_sound`) is
  such a contract (`history_inv`). In every public run, every request is entered in a state satisfying
  `AddressInvariant.Inv` with arguments valid in its heap (`public_entries_inv`, § 9): the request's caller need
  tier and the need tier of every activation recorded so far lie in the heap at that entry. No premise remains.
* **§3. Activation bounds, by type** (`Bnd`, `CallPreB`, `CallPostB`): E-37's request table
  (`ActivationChainMinting.Minted`, `CallPreM`, `CallPostM`) for the weaker level condition `boundLevel`.
* **§§4–5. Reached states and the combined contract.** `Reached` requires E-5's `Inv`, `CellsBorn` and stored data
  bounded by the recorded activations. The optional `AliasDomain` restricts the declaration and kind of
  every embedded alias and every key in the table (E-20). `bornContract` asks a reached entry with valid
  and bounded arguments and answers with a reached state and a valid and bounded result. `BSound` is its triple.
* **§6. The allocation law and supply formation.** A cell pushed with a suspension that is valid in the heap
  BEFORE the push (`AddressInvariant.allocateAs_spec`'s premise) and bounded by the recorded activations is born
  (`bornSusp_of_valid`, `allocateAs_bsound`: `bornSusp_fresh`'s four premises, then `cellsBorn_push`).
  `supplyNeed` forwards a parameter's existing cell or allocates one such cell (`supply_bsound`), and
  `NeedSupply.form`, the supply former of every call, keeps the state reached (`form_bsound`).
* **§7. The enclosing calls** establish those premises from their own request: `evalResolvedCallCounted`,
  `evalUserCallCounted` and `evalConditionalCallCounted` keep `bornContract` whenever their recursive answer does.
* **§8. The builtin spine.** A builtin call over written arguments reaches its binder in a reached state, for
  every evaluator answer, so production's probe there is fuel-stable for every insertion length
  (`builtin_call_binder_born`). A miss is covered with a hit: nothing is assumed of the binder's state or outcome.
* **§9. Every reached request, given the per-body obligation** (`history_reached`, `public_binders_probeFuel`):
  under `bornContract.Body`, every request of every public run is entered in a reached state, so the probe at
  every reached collection binder is fuel-stable for every insertion length.
* **§10. The other direct allocations of a suspended expression**, each inside its enclosing operation: a link's
  retained receiver from every reached state (`receiverCell_bsound`), a plan's callee link under the evaluator's
  own route classifier (`calleeCell_rec`), and a runtime-target alias's binding cell, whose first use can record an
  activation before it suspends the row (`aliasBindingCell_allowed`, unrestricted `aliasBindingCell_bsound`).
  A stage's callback cell is the one the
  binder's controls supply: reading it allocates nothing (`stageCallback_bsound`).
* **§11. A list literal's deferred elements** (`evalListLiteralCounted_keeps`).
* **§12. The two public root requests.** `evalRunValue_keeps` covers the root and the cells it allocates to
  materialize a lazy result. `evalAlgOutputCountedCore_keeps` covers the counted projection used by the root-row
  gate. `public_binders_probeFuel_of_rest` requires the per-body obligation only outside `Proven`.

A suspended expression is allocated by `supplyNeed` and by two direct `allocateNeedAs` calls (link, receiver);
`supplyNeed` is called by the supply former, the alias binding cell, the list literal, the plan callee and the link
receiver. Each of these is proved here to push only born cells from valid and bounded inputs.

`BornPassProduction.lean` completes `bornContract.Body` for all calls (`BornPass.bornContract_body`)
and proves `CellsBorn` at every request entry of every public run (`BornPass.public_entries_reached`).
Each body must establish the activation bound of what it passes on (`CallPreB` at its requests, `CallPostB`
of its result, bounded stored identities and supplies) and `Reached` across its own writes. The address half is
already at every request (§2). `HeapInsertionCellsBornBodies.lean` extends the proved domain through prepared output, row evaluation,
counted expression dispatch except indexing, the zero-argument heads described by `DirectZero`, both lexical
lookups, the alias chase and its projections, the zero-argument property access, the operators up to a
comparison's link loop, the recursive VALUE demand of every cell and every collection binder.
`HeapInsertionCellsBornPrefix.lean` carries the combined precondition through the first uncovered request.
E-37's `BodyMinted` constrains the mint world at request endpoints. The separate module
`HeapInsertionPublicCount.lean` proves the written-slot path from a public expression root and a
forwarded-slot path from a public algorithm root. It also proves whole-history fuel stability
for two consecutive count calls, including a run whose second demand memoizes an ordinary error.
Every reached request of either program satisfies the combined precondition at every evaluator fuel,
and both exit heaps at fuel 48 satisfy `CellsBorn` (`public_count_pair_reached`).
`public_count_after_property` carries the contract through a property read and its publication to a later
count binder of the same public run.
-/

namespace KatLang.HeapInsertionCellsBorn

open KatLang.EvaluatorDialogue
open KatLang.AddressInvariant (Inv CallPre CallPost)

/-! ## 1. Request entries from an endpoint contract -/

/-- A request contract: what holds at a request's entry, and what its answer satisfies from that entry. -/
structure Contract where
  Pre : EvalCall → EvalState → Prop
  Post : (c : EvalCall) → EvalState → Answer c.Ret → Prop

/-- The answer `rec` keeps the contract. -/
def Contract.Rec (K : Contract) (rec : EvalRec) : Prop :=
  ∀ c s, K.Pre c s → K.Post c s ((rec c).runState s)

/-- **THE PER-BODY OBLIGATION on the calls of `C`**: the body of each keeps the contract whenever its recursive
    answer does. -/
def Contract.BodyAt (K : Contract) (C : EvalCall → Prop) : Prop :=
  ∀ rec : EvalRec, K.Rec rec → ∀ c s, C c → K.Pre c s → K.Post c s ((evalStep rec c).runState s)

/-- The obligation on every call. -/
def Contract.Body (K : Contract) : Prop := K.BodyAt (fun _ => True)

/-- Every request of the dialogue, along the answers of `rec`, is made at an entry satisfying `P`. -/
def Asks (rec : EvalRec) (P : EvalCall → EvalState → Prop) {α : Type} : Dialogue α → Prop
  | .done _ => True
  | .ask c s k => P c s ∧ (((rec c).runState s).1.isIncomplete = false → Asks rec P (k ((rec c).runState s)))

open Classical in
/-- `rec`, except that the request `c₀` from `s₀` is answered incomplete in the state `bad`. -/
noncomputable def override (rec : EvalRec) (c₀ : EvalCall) (s₀ bad : EvalState) : EvalRec := fun c =>
  ⟨fun s => if c = c₀ ∧ s = s₀ then (.incomplete, bad) else (rec c).runState s⟩

theorem override_at (rec : EvalRec) (c₀ : EvalCall) (s₀ bad : EvalState) :
    (override rec c₀ s₀ bad c₀).runState s₀ = (.incomplete, bad) := by
  simp [override]

theorem override_off (rec : EvalRec) (c₀ : EvalCall) (s₀ bad : EvalState) (c : EvalCall) (s : EvalState)
    (h : ¬ (c = c₀ ∧ s = s₀)) : (override rec c₀ s₀ bad c).runState s = (rec c).runState s := by
  simp [override, h]

/-- **A REQUEST OUTSIDE `P` CAN STOP THE RUN ANYWHERE.** Either every request along `rec` is made inside `P`, or
    some request `c₀` from `s₀` outside `P` is reached: answered incomplete in a state `bad`, it makes the whole
    dialogue return exactly that answer. -/
theorem asks_or_stops (rec : EvalRec) (P : EvalCall → EvalState → Prop) {α : Type} :
    ∀ d : Dialogue α, Asks rec P d ∨
      ∃ c₀ s₀, ¬ P c₀ s₀ ∧ ∀ bad, d.run (override rec c₀ s₀ bad) = (.incomplete, bad)
  | .done _ => .inl trivial
  | .ask c s k => by
    by_cases hP : P c s
    · by_cases hinc : ((rec c).runState s).1.isIncomplete = true
      · exact .inl ⟨hP, fun h => by rw [hinc] at h; cases h⟩
      · rcases asks_or_stops rec P (k ((rec c).runState s)) with ok | ⟨c₀, s₀, hn, hrun⟩
        · exact .inl ⟨hP, fun _ => ok⟩
        · refine .inr ⟨c₀, s₀, hn, fun bad => ?_⟩
          have hoff : (override rec c₀ s₀ bad c).runState s = (rec c).runState s :=
            override_off rec c₀ s₀ bad c s (fun h => hn (by rw [← h.1, ← h.2]; exact hP))
          simp only [Dialogue.run, hoff]
          rw [ite_eq_right hinc]
          exact hrun bad
    · refine .inr ⟨c, s, hP, fun bad => ?_⟩
      simp only [Dialogue.run, override_at]
      rfl

/-- **EVERY REQUEST OF A BODY IS MADE INSIDE THE CONTRACT.** For a contract the body of `c` keeps on every outcome,
    whose postcondition refuses some state after an incomplete outcome. -/
theorem Contract.asks (K : Contract) {C : EvalCall → Prop} (hbody : K.BodyAt C)
    (hbad : ∀ c s, K.Pre c s → ∃ bad, ¬ K.Post c s (.incomplete, bad))
    (rec : EvalRec) (hrec : K.Rec rec) (c : EvalCall) (s : EvalState) (hc : C c) (hpre : K.Pre c s) :
    Asks rec K.Pre (body c s) := by
  rcases asks_or_stops rec K.Pre (body c s) with ok | ⟨c₀, s₀, hn, hrun⟩
  · exact ok
  · obtain ⟨bad, hbad⟩ := hbad c s hpre
    have hrec' : K.Rec (override rec c₀ s₀ bad) := by
      intro c' s' hp
      have hne : ¬ (c' = c₀ ∧ s' = s₀) := fun h => hn (by rw [← h.1, ← h.2]; exact hp)
      rw [override_off rec c₀ s₀ bad c' s' hne]
      exact hrec c' s' hp
    have := hbody _ hrec' c s hc hpre
    rw [← body_run, hrun bad] at this
    exact absurd this hbad

/-- The entries of a walk whose requests are made inside `P`, over children whose own entries are inside `P` and
    whose completed answers are `rec`'s. -/
theorem walk_entries {rec : EvalRec} {P : EvalCall → EvalState → Prop}
    (child : (c : EvalCall) → EvalState → History c.Ret)
    (hchild : ∀ c s, P c s → ∀ e ∈ (child c s).entries, P e.call e.state)
    (hans : ∀ c s, (child c s).answer.1.isIncomplete = false → (child c s).answer = (rec c).runState s) {α : Type} :
    ∀ d : Dialogue α, Asks rec P d → ∀ e ∈ (d.walk child).entries, P e.call e.state
  | .done _, _, e, he => by cases he
  | .ask c s k, h, e, he => by
    simp only [Dialogue.walk, History.continueWith] at he
    split at he
    · exact hchild c s h.1 e he
    · rename_i hinc
      have hdone : (child c s).answer.1.isIncomplete = false := Bool.eq_false_iff.mpr hinc
      rcases List.mem_append.mp he with he | he
      · exact hchild c s h.1 e he
      · have heq := hans c s hdone
        rw [heq] at he hdone
        exact walk_entries child hchild hans _ (h.2 hdone) e he

/-- A completed fuel run's outcome is not the incomplete one. -/
theorem completes_of_not_incomplete {n : Nat} {c : EvalCall} {s : EvalState}
    (h : ((evalFuel n c).runState s).1.isIncomplete = false) : Completes (evalFuel n c) s := by
  intro hi
  unfold EvalM.IsIncompleteAt at hi
  rw [hi] at h
  cases h

/-- **EVERY ENTRY OF A RUN IS INSIDE THE CONTRACT.** For a contract every body keeps (`Contract.Body`), from a
    request made inside it: every entry of the ordered history at every fuel satisfies the precondition, and a
    completed run satisfies the postcondition. `hstay`: an answer may stop at once in its entry state. -/
theorem Contract.history_entries (K : Contract) (hbody : K.Body)
    (hbad : ∀ c s, K.Pre c s → ∃ bad, ¬ K.Post c s (.incomplete, bad))
    (hstay : ∀ c s, K.Pre c s → K.Post c s (.incomplete, s)) :
    ∀ n c s, K.Pre c s →
      (∀ e ∈ (history (fun _ _ => false) n c s).entries, K.Pre e.call e.state) ∧
        (Completes (evalFuel n c) s → K.Post c s ((evalFuel n c).runState s)) := by
  intro n
  induction n with
  | zero =>
    intro c s _
    exact ⟨fun e he => by (simp [history] at he), fun hc => absurd rfl hc⟩
  | succ n ih =>
    intro c s hpre
    have hrec : K.Rec (completedPart n) := by
      intro c' s' hp
      by_cases hc : Completes (evalFuel n c') s'
      · simp only [completedPart, ite_eq_left hc]
        exact (ih c' s' hp).2 hc
      · simp only [completedPart, ite_eq_right hc]
        exact hstay c' s' hp
    refine ⟨?_, fun hc => ?_⟩
    · intro e he
      simp only [history, Bool.false_eq_true, ↓reduceIte, History.enter] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact hpre
      · refine walk_entries (rec := completedPart n) (history (fun _ _ => false) n)
          (fun c' s' hp => (ih c' s' hp).1) (fun c' s' hdone => ?_) (body c s)
          (K.asks hbody hbad _ hrec c s trivial hpre) e he
        rw [BreakpointReplay.ordinary_history_answer] at hdone ⊢
        simp only [completedPart, ite_eq_left (completes_of_not_incomplete hdone)]
    · have hstep := evalStep_monotone _ _ (evalFuel_approx_completedPart n) c s
      have hne := (evalFuel_completes_iff (n + 1) c s).1 hc
      rw [evalFuel_succ] at hne ⊢
      by_cases hraw : ((evalStep (evalFuel n) c).runState s).1 = .incomplete
      · rw [normalize_of_incomplete _ s hraw] at hne
        exact absurd rfl hne
      · rw [normalize_of_complete _ s hraw]
        rcases hstep with hi | he
        · exfalso
          apply hraw
          unfold EvalM.IsIncompleteAt at hi
          rw [hi]
        · rw [he]
          exact hbody _ hrec c s trivial hpre

/-! ## 2. The address invariant at every reached request -/

/-- E-5's call contract as a request contract. -/
def addressContract : Contract where
  Pre c s := Inv s ∧ CallPre c s.needs
  Post c s r := Inv r.2 ∧ s.needs.size ≤ r.2.needs.size ∧ ∀ x, r.1 = .ok x → CallPost c x r.2.needs

theorem addressContract_rec {rec : EvalRec} (h : addressContract.Rec rec) : AddressInvariant.RecSound rec :=
  fun c _ s vs ps => h c s ⟨vs, ps⟩

theorem addressContract_body : addressContract.Body := fun rec hrec c s _ hpre =>
  AddressInvariant.evalStep_sound rec (addressContract_rec hrec) c (AddressInvariant.callPre_mono c) s hpre.1 hpre.2

private def outsideInvKey : AliasBindingCellKey :=
  { hostMarks := [], componentMarks := [], remainder := "" }

/-- A state outside `Inv`: an alias cell recorded at an address the empty heap does not hold. -/
def outsideInv : EvalState := { aliasCells := [(outsideInvKey, 0)] }

theorem outsideInv_not_inv : ¬ Inv outsideInv := fun h =>
  absurd (h.aliasCells (outsideInvKey, 0) List.mem_cons_self) (by simp [outsideInv])

/-- **THE ADDRESS INVARIANT AT EVERY ENTRY** of a run from a request made inside E-5's contract, at every fuel:
    the entry state satisfies `Inv` and the request's arguments are valid in its heap. -/
theorem history_inv (n : Nat) (c : EvalCall) (s : EvalState) (vs : Inv s) (ps : CallPre c s.needs) :
    ∀ e ∈ (history (fun _ _ => false) n c s).entries, Inv e.state ∧ CallPre e.call e.state.needs :=
  (addressContract.history_entries addressContract_body
    (fun _ _ _ => ⟨outsideInv, fun h => outsideInv_not_inv h.1⟩)
    (fun _ _ hp => ⟨hp.1, Nat.le_refl _, fun _ h => by cases h⟩) n c s ⟨vs, ps⟩).1

/-! ## 3. Activation bounds, by type -/

open KatLang.ActivationChainMinting
open KatLang.HeapInsertionProbeSettles
open KatLang.HeapAddressValidity (ValidCtx ValidSourced ValidAddresses ValidNeedEnv)

/-- **AN ACTIVATION BOUND, BY TYPE**: every scope level at every depth of every expression, algorithm, scope
    and context a value holds names only activations below the bound (`boundLevel`); a type that holds none is
    trivially bounded. Each instance keeps its fact under every larger bound. The table follows E-37's
    `ActivationChainMinting.Minted`, for the weaker level condition. -/
class Bnd (α : Type) where
  bnd : Nat → α → Prop
  mono : ∀ {n n' : Nat}, n ≤ n' → ∀ x, bnd n x → bnd n' x

export Bnd (bnd)

/-- Only explicitly scope-free payloads receive the trivial contract. A new request result
    type must select its own contract when the call table is elaborated. -/
abbrev scopeFree (α : Type) : Bnd α := ⟨fun _ _ => True, fun _ _ h => h⟩
instance : Bnd Nat := scopeFree Nat
instance : Bnd String := scopeFree String
instance : Bnd Bool := scopeFree Bool
instance : Bnd Unit := scopeFree Unit
instance : Bnd Result := scopeFree Result
instance : Bnd PreparedAlgorithmOutput := scopeFree PreparedAlgorithmOutput

section WithAliases
variable [AliasDomain]

instance instBndExpr : Bnd Expr := ⟨BExpr, fun h _ hx => BExpr.mono h hx⟩
instance instBndAlgorithm : Bnd Algorithm := ⟨BAlg, fun h _ hx => BAlg.mono h hx⟩
instance instBndScope : Bnd ScopeCtx := ⟨BScope, fun h _ hx => BScope.mono h hx⟩
instance instBndPropDef : Bnd PropDef :=
  ⟨fun n p => deepProp (boundLevel n) p, fun h p hx => deepProp_mono (fun _ _ => boundLevel_mono h) p hx⟩
instance instBndCondBranch : Bnd CondBranch :=
  ⟨fun n b => deepBranch (boundLevel n) b, fun h b hx => deepBranch_mono (fun _ _ => boundLevel_mono h) b hx⟩
instance instBndLink : Bnd ComparisonLink := ⟨fun n l => BExpr n l.operand, fun h _ hx => BExpr.mono h hx⟩
instance instBndCtx : Bnd EvalCtx := ⟨BCtx, fun h _ hx => BCtx.mono h hx⟩

instance instBndProd {α β : Type} [Bnd α] [Bnd β] : Bnd (α × β) :=
  ⟨fun n p => bnd n p.1 ∧ bnd n p.2, fun h p hx => ⟨Bnd.mono h p.1 hx.1, Bnd.mono h p.2 hx.2⟩⟩
instance instBndList {α : Type} [Bnd α] : Bnd (List α) :=
  ⟨fun n xs => ∀ x ∈ xs, bnd n x, fun h _ hx x hm => Bnd.mono h x (hx x hm)⟩
instance instBndOption {α : Type} [Bnd α] : Bnd (Option α) :=
  ⟨fun n o => ∀ x, o = some x → bnd n x, fun h _ hx x he => Bnd.mono h x (hx x he)⟩
instance instBndExcept {α : Type} [Bnd α] : Bnd (Except Error α) :=
  ⟨fun n o => ∀ x, o = .ok x → bnd n x, fun h _ hx x he => Bnd.mono h x (hx x he)⟩

/-- A stored suspension: an expression with the caller context it captured, a deferred application's
    callee, written cells and caller. A collector and a Ready payload hold values only. -/
def bndSusp (n : Nat) : NeedSuspension → Prop
  | .expression source caller _ => bnd n source ∧ bnd n caller
  | .collector _ => True
  | .ready _ => True
  | .applied callee cells caller _ _ => bnd n callee ∧ bnd n cells ∧ bnd n caller
instance instBndSusp : Bnd NeedSuspension :=
  ⟨bndSusp, fun h x hx => by
    cases x with
    | expression source caller _ => exact ⟨Bnd.mono h source hx.1, Bnd.mono h caller hx.2⟩
    | collector => trivial
    | ready => trivial
    | applied callee cells caller _ _ =>
      exact ⟨Bnd.mono h callee hx.1, Bnd.mono h cells hx.2.1, Bnd.mono h caller hx.2.2⟩⟩

/-- A published CALLABLE identity. -/
def bndCallable (n : Nat) : NeedCallableState → Prop
  | .projected outcome => bnd n outcome
  | _ => True
instance instBndCallable : Bnd NeedCallableState :=
  ⟨bndCallable, fun h x hx => by
    cases x with
    | projected o => exact Bnd.mono (α := Except Error (Option Algorithm)) h o hx
    | _ => trivial⟩

/-- A prepared invocation supply: its written cells. -/
def bndPlan (n : Nat) : NeedPlanSupply → Prop
  | .prepared outcome => bnd n outcome
  | _ => True
instance instBndPlan : Bnd NeedPlanSupply :=
  ⟨bndPlan, fun h x hx => by
    cases x with
    | prepared o => exact Bnd.mono (α := Except Error (List (Nat × Option Expr))) h o hx
    | _ => trivial⟩

/-- A stored need cell: its suspension, its published CALLABLE identity and its prepared supply. Its
    VALUE outcome, route and recorded callee and receiver addresses hold no scope. -/
instance instBndCell : Bnd NeedCell :=
  ⟨fun n c => bnd n c.suspension ∧ bnd n c.callable ∧ bnd n c.plan,
   fun h _ hx => ⟨Bnd.mono h _ hx.1, Bnd.mono h _ hx.2.1, Bnd.mono h _ hx.2.2⟩⟩

instance instBndArg : Bnd ResolvedArgumentAlgorithm :=
  ⟨fun n a => bnd n a.source?, fun h _ hx => Bnd.mono h _ hx⟩

instance instBndItem : Bnd CallableCallItem :=
  ⟨fun n i => bnd n i.source? ∧ bnd n i.callable?,
   fun h _ hx => ⟨Bnd.mono h _ hx.1, Bnd.mono h _ hx.2⟩⟩

def bndSuffix (n : Nat) : PreparedSequenceBuiltinSuffixArg → Prop
  | .deferred item => bnd n item
  | _ => True
instance instBndSuffix : Bnd PreparedSequenceBuiltinSuffixArg :=
  ⟨bndSuffix, fun h x hx => by
    cases x with
    | deferred i => exact Bnd.mono h i hx
    | _ => trivial⟩

def bndBound (n : Nat) : BoundSequenceBuiltinArguments → Prop
  | .ordinary _ controls => bnd n controls
  | .argumentView _ => True
  | .retainedSlice _ controls => bnd n controls
  | .pendingCandidates _ controls => bnd n controls
instance instBndBound : Bnd BoundSequenceBuiltinArguments :=
  ⟨bndBound, fun h x hx => by
    cases x with
    | ordinary _ c => exact Bnd.mono h c hx
    | argumentView => trivial
    | retainedSlice _ c => exact Bnd.mono h c hx
    | pendingCandidates _ c => exact Bnd.mono h c hx⟩

def bndSpread (n : Nat) : SpreadSupply → Prop
  | .items _ => True
  | .cells cells => bnd n cells
instance instBndSpread : Bnd SpreadSupply :=
  ⟨bndSpread, fun h x hx => by
    cases x with
    | items => trivial
    | cells c => exact Bnd.mono h c hx⟩

def bndOrigin (n : Nat) : CalleeOrigin → Prop
  | .written callee caller => bnd n callee ∧ bnd n caller
  | .bound owner binding => bnd n owner ∧ bnd n binding
  | _ => True
instance instBndOrigin : Bnd CalleeOrigin :=
  ⟨bndOrigin, fun h x hx => by
    cases x with
    | written e c => exact ⟨Bnd.mono h e hx.1, Bnd.mono h c hx.2⟩
    | bound o b => exact ⟨Bnd.mono h o hx.1, Bnd.mono h b hx.2⟩
    | _ => trivial⟩

instance instBndResolved : Bnd ResolvedProperty :=
  ⟨fun n r => bnd n r.owner ∧ bnd n r.binding ∧ bnd n r.alg,
   fun h _ hx => ⟨Bnd.mono h _ hx.1, Bnd.mono h _ hx.2.1, Bnd.mono h _ hx.2.2⟩⟩

def bndChaseEnd (n : Nat) : AliasChaseEnd → Prop
  | .identity alg last => bnd n alg ∧ bnd n last
  | .valueView a => bnd n a
  | .runtime a => bnd n a
instance instBndChaseEnd : Bnd AliasChaseEnd :=
  ⟨bndChaseEnd, fun h x hx => by
    cases x with
    | identity a l => exact ⟨Bnd.mono h a hx.1, Bnd.mono h l hx.2⟩
    | valueView a => exact Bnd.mono h a hx
    | runtime a => exact Bnd.mono h a hx⟩

def bndTerminal (n : Nat) : AliasTerminal → Prop
  | .plain alg _ => bnd n alg
  | .binding owner binding alg _ => bnd n owner ∧ bnd n binding ∧ bnd n alg
  | .runtime a _ => bnd n a
instance instBndTerminal : Bnd AliasTerminal :=
  ⟨bndTerminal, fun h x hx => by
    cases x with
    | plain a => exact Bnd.mono h a hx
    | binding o b a => exact ⟨Bnd.mono h o hx.1, Bnd.mono h b hx.2.1, Bnd.mono h a hx.2.2⟩
    | runtime a => exact Bnd.mono h a hx⟩

/-- A visited chase key holds printed text and marks: no scope level. -/
instance : Bnd AliasChaseKey := scopeFree AliasChaseKey

/-- **THE CALL PRECONDITION**: every scope-carrying argument of the request is bounded.
    Values, environments, names, counts and addresses are unconstrained. -/
def CallPreB (n : Nat) : EvalCall → Prop
  | .whileLoop step ctx _ _ cells => bnd n step ∧ bnd n ctx ∧ bnd n cells
  | .aliasStepIsRuntime step target ctx visited => bnd n step ∧ bnd n target ∧ bnd n ctx ∧ bnd n visited
  | .aliasValue wired ctx _ => bnd n wired ∧ bnd n ctx
  | .resolveAliasChase _ _ a ctx visited last => bnd n a ∧ bnd n ctx ∧ bnd n visited ∧ bnd n last
  | .resolveAliasTarget a ctx => bnd n a ∧ bnd n ctx
  | .resolveAliasStructure a ctx => bnd n a ∧ bnd n ctx
  | .resolveAliasValueTarget a ctx => bnd n a ∧ bnd n ctx
  | .aliasOriginBinding? a ctx => bnd n a ∧ bnd n ctx
  | .lookupLexicalProperty a _ ctx => bnd n a ∧ bnd n ctx
  | .lookupLexicalValueProperty a _ ctx => bnd n a ∧ bnd n ctx
  | .needPlanNormalizeCallee callee ctx => bnd n callee ∧ bnd n ctx
  | .resolveAlg e ctx => bnd n e ∧ bnd n ctx
  | .projectNeedCallable _ => True
  | .projectNeedWrittenAt _ source caller => bnd n source ∧ bnd n caller
  | .linkCallable _ => True
  | .projectParameterCallable _ ctx => bnd n ctx
  | .projectNeedWritten source caller => bnd n source ∧ bnd n caller
  | .projectNeedStructuralMember source ctx => bnd n source ∧ bnd n ctx
  | .resolveCalleeAlg f ctx => bnd n f ∧ bnd n ctx
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg _ _ args _ => bnd n args
  | .resolveDotReceiver? e ctx => bnd n e ∧ bnd n ctx
  | .resolveDotReceiver e ctx => bnd n e ∧ bnd n ctx
  | .algorithmIntrinsicRoute receiver ctx => bnd n receiver ∧ bnd n ctx
  | .demandNeedRecursive _ => True
  | .evalSuppliedAt _ e ctx _ => bnd n e ∧ bnd n ctx
  | .linkValue _ => True
  | .algorithmOfValue _ argsOpt ctx _ => bnd n argsOpt ∧ bnd n ctx
  | .capturedCallee _ => True
  | .referenceReceiverValue target targetAlg ctx _ => bnd n target ∧ bnd n targetAlg ∧ bnd n ctx
  | .algorithmCalleeOf receiver ctx _ => bnd n receiver ∧ bnd n ctx
  | .evalSuppliedCallCounted origin callee cells ctx _ _ =>
      bnd n origin ∧ bnd n callee ∧ bnd n cells ∧ bnd n ctx
  | .evalNeedUserSupply callee _ ctx _ => bnd n callee ∧ bnd n ctx
  | .evalNeedFamilySupply callee _ ctx _ _ => bnd n callee ∧ bnd n ctx
  | .invokeNeed arg => bnd n arg
  | .runNeedStepSlots step ctx _ cells _ => bnd n step ∧ bnd n ctx ∧ bnd n cells
  | .runNeedWhileRound step ctx _ cells _ => bnd n step ∧ bnd n ctx ∧ bnd n cells
  | .evalAlgOutputSlots a ctx _ => bnd n a ∧ bnd n ctx
  | .formOutputRow ctx _ e => bnd n ctx ∧ bnd n e
  | .whileVerdictSlots a ctx _ => bnd n a ∧ bnd n ctx
  | .evalAlgOutputPreparedCore a ctx _ => bnd n a ∧ bnd n ctx
  | .evalOutputRowsPreparedCore rows rowCtx _ => bnd n rows ∧ bnd n rowCtx
  | .evalAlgOutputCountedCore a ctx _ => bnd n a ∧ bnd n ctx
  | .evalZeroArgumentDemandOutputCounted a ctx _ => bnd n a ∧ bnd n ctx
  | .evalArgumentValueCounted arg => bnd n arg
  | .evalZeroArgPropertyAccessCounted owner binding resolvedAlgorithm ctx _ _ =>
      bnd n owner ∧ bnd n binding ∧ bnd n resolvedAlgorithm ∧ bnd n ctx
  | .evalConditionalCallbackCallCounted callee _ ctx _ _ => bnd n callee ∧ bnd n ctx
  | .evalUserCallbackCallCounted callee _ ctx _ => bnd n callee ∧ bnd n ctx
  | .evalResolvedCallbackCallCounted callee _ ctx _ _ => bnd n callee ∧ bnd n ctx
  | .demandSequenceBuiltinCallItemValue item ctx => bnd n item ∧ bnd n ctx
  | .bindSequenceBuiltinArguments _ _ args ctx => bnd n args ∧ bnd n ctx
  | .evalReduceCounted _ stepAlg start ctx _ => bnd n stepAlg ∧ bnd n start ∧ bnd n ctx
  | .evalFilterCounted _ _ predicateAlg ctx _ => bnd n predicateAlg ∧ bnd n ctx
  | .evalMapCounted _ transformAlg ctx _ => bnd n transformAlg ∧ bnd n ctx
  | .applyBuiltinCountedSequence _ _ args ctx _ => bnd n args ∧ bnd n ctx
  | .applyBuiltinCounted _ args ctx _ => bnd n args ∧ bnd n ctx
  | .evalExplicitSequenceValueItems a ctx _ => bnd n a ∧ bnd n ctx
  | .evalExplicitSequenceValueRowSlots rows rowCtx _ => bnd n rows ∧ bnd n rowCtx
  | .evalExplicitSequenceValueExprSlots expr ctx _ => bnd n expr ∧ bnd n ctx
  | .evalUserCallCounted callee args ctx _ => bnd n callee ∧ bnd n args ∧ bnd n ctx
  | .evalConditionalCallCounted callee args ctx _ _ => bnd n callee ∧ bnd n args ∧ bnd n ctx
  | .evalResolvedCallCounted callee args ctx _ _ origin =>
      bnd n callee ∧ bnd n args ∧ bnd n ctx ∧ bnd n origin
  | .evalCallCountedExpr f args ctx _ => bnd n f ∧ bnd n args ∧ bnd n ctx
  | .callLexicalWithReceiverCounted _ receiver fallback extraArgs ctx _ =>
      bnd n receiver ∧ bnd n fallback ∧ bnd n extraArgs ∧ bnd n ctx
  | .rejectDotStringIntrinsicArguments argsOpt ctx _ => bnd n argsOpt ∧ bnd n ctx
  | .evalDotStringReceiverValue target targetAlg ctx _ => bnd n target ∧ bnd n targetAlg ∧ bnd n ctx
  | .evalDotCallCounted target _ fallback argsOpt ctx _ =>
      bnd n target ∧ bnd n fallback ∧ bnd n argsOpt ∧ bnd n ctx
  | .rejectInvokeIntrinsicArguments argsOpt ctx _ => bnd n argsOpt ∧ bnd n ctx
  | .invokeCallReferenceValue _ => True
  | .argumentViewCells _ => True
  | .evalArgumentViewBuiltin _ _ => True
  | .evalSequenceSpreadOperandValue e ctx _ => bnd n e ∧ bnd n ctx
  | .evalRunValue e ctx _ => bnd n e ∧ bnd n ctx
  | .evalSequenceSpreadCounted e ctx _ => bnd n e ∧ bnd n ctx
  | .evalSupplySpread e ctx _ => bnd n e ∧ bnd n ctx
  | .evalListLiteralCounted elements ctx _ => bnd n elements ∧ bnd n ctx
  | .evalUnaryCounted _ operand ctx _ => bnd n operand ∧ bnd n ctx
  | .evalBinaryCounted _ a b ctx _ => bnd n a ∧ bnd n b ∧ bnd n ctx
  | .evalComparisonCounted first links ctx _ => bnd n first ∧ bnd n links ∧ bnd n ctx
  | .evalComparisonLinksCounted previousExpr _ _ links ctx _ =>
      bnd n previousExpr ∧ bnd n links ∧ bnd n ctx
  | .evalCounted e ctx _ => bnd n e ∧ bnd n ctx

/-- **THE CALL POSTCONDITION**: the result is bounded (type-directed). -/
def CallPostB (n : Nat) : (c : EvalCall) → c.Ret → Prop
  | .whileLoop .., r => bnd n r
  | .aliasStepIsRuntime .., r => bnd n r
  | .aliasValue .., r => bnd n r
  | .resolveAliasChase .., r => bnd n r
  | .resolveAliasTarget .., r => bnd n r
  | .resolveAliasStructure .., r => bnd n r
  | .resolveAliasValueTarget .., r => bnd n r
  | .aliasOriginBinding? .., r => bnd n r
  | .lookupLexicalProperty .., r => bnd n r
  | .lookupLexicalValueProperty .., r => bnd n r
  | .needPlanNormalizeCallee .., r => bnd n r
  | .resolveAlg .., r => bnd n r
  | .projectNeedCallable .., r => bnd n r
  | .projectNeedWrittenAt .., r => bnd n r
  | .linkCallable .., r => bnd n r
  | .projectParameterCallable .., r => bnd n r
  | .projectNeedWritten .., r => bnd n r
  | .projectNeedStructuralMember .., r => bnd n r
  | .resolveCalleeAlg .., r => bnd n r
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg .., r => bnd n r
  | .resolveDotReceiver? .., r => bnd n r
  | .resolveDotReceiver .., r => bnd n r
  | .algorithmIntrinsicRoute .., r => bnd n r
  | .demandNeedRecursive .., r => bnd n r
  | .evalSuppliedAt .., r => bnd n r
  | .linkValue .., r => bnd n r
  | .algorithmOfValue .., r => bnd n r
  | .capturedCallee .., r => bnd n r
  | .referenceReceiverValue .., r => bnd n r
  | .algorithmCalleeOf .., r => bnd n r
  | .evalSuppliedCallCounted .., r => bnd n r
  | .evalNeedUserSupply .., r => bnd n r
  | .evalNeedFamilySupply .., r => bnd n r
  | .invokeNeed .., r => bnd n r
  | .runNeedStepSlots .., r => bnd n r
  | .runNeedWhileRound .., r => bnd n r
  | .evalAlgOutputSlots .., r => bnd n r
  | .formOutputRow .., r => bnd n r
  | .whileVerdictSlots .., r => bnd n r
  | .evalAlgOutputPreparedCore .., r => bnd n r
  | .evalOutputRowsPreparedCore .., r => bnd n r
  | .evalAlgOutputCountedCore .., r => bnd n r
  | .evalZeroArgumentDemandOutputCounted .., r => bnd n r
  | .evalArgumentValueCounted .., r => bnd n r
  | .evalZeroArgPropertyAccessCounted .., r => bnd n r
  | .evalConditionalCallbackCallCounted .., r => bnd n r
  | .evalUserCallbackCallCounted .., r => bnd n r
  | .evalResolvedCallbackCallCounted .., r => bnd n r
  | .demandSequenceBuiltinCallItemValue .., r => bnd n r
  | .bindSequenceBuiltinArguments .., r => bnd n r
  | .evalReduceCounted .., r => bnd n r
  | .evalFilterCounted .., r => bnd n r
  | .evalMapCounted .., r => bnd n r
  | .applyBuiltinCountedSequence .., r => bnd n r
  | .applyBuiltinCounted .., r => bnd n r
  | .evalExplicitSequenceValueItems .., r => bnd n r
  | .evalExplicitSequenceValueRowSlots .., r => bnd n r
  | .evalExplicitSequenceValueExprSlots .., r => bnd n r
  | .evalUserCallCounted .., r => bnd n r
  | .evalConditionalCallCounted .., r => bnd n r
  | .evalResolvedCallCounted .., r => bnd n r
  | .evalCallCountedExpr .., r => bnd n r
  | .callLexicalWithReceiverCounted .., r => bnd n r
  | .rejectDotStringIntrinsicArguments .., r => bnd n r
  | .evalDotStringReceiverValue .., r => bnd n r
  | .evalDotCallCounted .., r => bnd n r
  | .rejectInvokeIntrinsicArguments .., r => bnd n r
  | .invokeCallReferenceValue .., r => bnd n r
  | .argumentViewCells .., r => bnd n r
  | .evalArgumentViewBuiltin .., r => bnd n r
  | .evalSequenceSpreadOperandValue .., r => bnd n r
  | .evalRunValue .., r => bnd n r
  | .evalSequenceSpreadCounted .., r => bnd n r
  | .evalSupplySpread .., r => bnd n r
  | .evalListLiteralCounted .., r => bnd n r
  | .evalUnaryCounted .., r => bnd n r
  | .evalBinaryCounted .., r => bnd n r
  | .evalComparisonCounted .., r => bnd n r
  | .evalComparisonLinksCounted .., r => bnd n r
  | .evalCounted .., r => bnd n r

/-- More recorded activations keep every bound of a request's arguments. -/
theorem callPreB_mono {n n' : Nat} (h : n ≤ n') (c : EvalCall) : CallPreB n c → CallPreB n' c := by
  cases c <;> simp only [CallPreB] <;> intro v <;>
    first
      | exact ⟨Bnd.mono h _ v.1, Bnd.mono h _ v.2.1, Bnd.mono h _ v.2.2.1, Bnd.mono h _ v.2.2.2⟩
      | exact ⟨Bnd.mono h _ v.1, Bnd.mono h _ v.2.1, Bnd.mono h _ v.2.2⟩
      | exact ⟨Bnd.mono h _ v.1, Bnd.mono h _ v.2⟩
      | exact Bnd.mono h _ v
      | exact trivial

/-- More recorded activations keep every bound of a result. -/
theorem callPostB_mono {n n' : Nat} (h : n ≤ n') (c : EvalCall) (x : c.Ret) : CallPostB n c x → CallPostB n' c x := by
  cases c <;> simp only [CallPostB] <;> exact Bnd.mono h _

/-! ## 4. Reached states: the address invariant, born cells and bounded stored data -/

/-- **A REACHED STATE**: E-5's address invariant, every cell born, and every stored cell bounded by the count of
    recorded activations (its suspension, its published CALLABLE identity and its prepared supply).
    With a restricted alias domain, every stored tree and every record also respects that domain.
    The unrestricted instance recovers the original birth proof. -/
structure Reached (s : EvalState) : Prop where
  inv : Inv s
  born : CellsBorn s
  stored : ∀ (a : Nat) (c : NeedCell), s.needs[a]? = some c → bnd s.lexicalActivations.size c
  aliases : ∀ row ∈ s.aliasCells, AliasDomain.allows row.1.declaration (!row.1.carrier)

/-- The empty entry state of every public run is reached. -/
theorem reached_empty : Reached EvalState.empty :=
  ⟨AddressInvariant.empty_inv, cellsBorn_empty, (fun a c h => by simp [EvalState.empty] at h),
    fun _ h => nomatch h⟩

/-- Both indexes grow: the heap and the recorded activations. -/
def Grows (s t : EvalState) : Prop :=
  s.needs.size ≤ t.needs.size ∧ s.lexicalActivations.size ≤ t.lexicalActivations.size

omit [AliasDomain] in
theorem Grows.refl (s : EvalState) : Grows s s := ⟨Nat.le_refl _, Nat.le_refl _⟩

omit [AliasDomain] in
theorem Grows.trans {s t u : EvalState} (h₁ : Grows s t) (h₂ : Grows t u) : Grows s u :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩

/-- A fact about a state that survives growth of both indexes. -/
def GMono (P : EvalState → Prop) : Prop := ∀ s t, Grows s t → P s → P t

omit [AliasDomain] in
theorem GMono.and {P R : EvalState → Prop} (hp : GMono P) (hr : GMono R) : GMono (fun s => P s ∧ R s) :=
  fun s t g v => ⟨hp s t g v.1, hr s t g v.2⟩

/-- **A PUSHED CELL IS BORN** when E-5's allocation premise holds of its suspension in the heap BEFORE the push
    (`AddressInvariant.SuspV`, the premise of `AddressInvariant.allocateAs_spec`) and the suspension is bounded by
    the count of recorded activations. For a suspended expression these are `bornSusp_fresh`'s four premises: the
    caller's need tier and every recorded activation's need tier lie in the pre-push heap, and the source and the
    caller name only activations already recorded. -/
theorem bornSusp_of_valid {s : EvalState} (vs : Inv s) {susp : NeedSuspension}
    (hv : AddressInvariant.SuspV s.needs susp) (hb : bnd s.lexicalActivations.size susp) :
    BornSusp s.lexicalActivations s.needs.size susp := by
  cases susp with
  | expression source caller values =>
    exact bornSusp_fresh hv.1 (fun i act h => (vs.activations i act h).1) hb.1 hb.2
  | collector _ => trivial
  | ready _ => trivial
  | applied _ _ _ _ _ => trivial

/-- A push of such a cell keeps the state reached, given E-5's invariant of the pushed state. -/
theorem reached_push {s : EvalState} (hs : Reached s) (role : NeedInvocationRole) (susp : NeedSuspension)
    (hinv : Inv { s with needs := s.needs.push { suspension := susp, invocation := role } })
    (hv : AddressInvariant.SuspV s.needs susp) (hb : bnd s.lexicalActivations.size susp) :
    Reached { s with needs := s.needs.push { suspension := susp, invocation := role } } := by
  refine ⟨hinv, cellsBorn_push (c := { suspension := susp, invocation := role }) hs.born
    (bornSusp_of_valid hs.inv hv hb), ?_, hs.aliases⟩
  intro a c h
  change (s.needs.push _)[a]? = some c at h
  rw [Array.getElem?_push] at h
  split at h
  · cases h
    exact ⟨hb, trivial, trivial⟩
  · exact hs.stored a c h

/-! ## 5. The combined run contract -/

/-- **THE COMBINED TRIPLE.** From every reached state satisfying `P`, every outcome of `m`, success or failure,
    ends in a reached state with both indexes no smaller, and a success satisfies `Q` there. -/
def BSound {α : Type} (P : EvalState → Prop) (m : EvalM α) (Q : α → EvalState → Prop) : Prop :=
  ∀ s, Reached s → P s →
    Reached (m.runState s).2 ∧ Grows s (m.runState s).2 ∧ ∀ x, (m.runState s).1 = .ok x → Q x (m.runState s).2

theorem BSound.bind {α β : Type} {P : EvalState → Prop} {m : EvalM α} {f : α → EvalM β}
    {Q : α → EvalState → Prop} {R : β → EvalState → Prop} (hm : BSound P m Q) (hp : GMono P)
    (hf : ∀ a, BSound (fun s => P s ∧ Q a s) (f a) R) : BSound P (m >>= f) R := by
  intro s vs ps
  rw [EvalM.bind_runState]
  obtain ⟨vt, gt, rt⟩ := hm s vs ps
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at vt gt rt
    cases out with
    | error e => exact ⟨vt, gt, fun _ h => by cases h⟩
    | ok a =>
      obtain ⟨vu, gu, ru⟩ := hf a t vt ⟨hp _ _ gt ps, rt a rfl⟩
      exact ⟨vu, gt.trans gu, ru⟩
    | incomplete => exact ⟨vt, gt, fun _ h => by cases h⟩

theorem BSound.pure {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop} (x : α)
    (h : ∀ s, P s → Q x s) : BSound P (Pure.pure x : EvalM α) Q :=
  fun s vs ps => ⟨vs, Grows.refl s, fun y hy => by cases hy; exact h s ps⟩

theorem BSound.error {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop} (e : Error) :
    BSound P (EvalM.error e : EvalM α) Q :=
  fun s vs _ => ⟨vs, Grows.refl s, fun _ h => by cases h⟩

/-- A stronger precondition. -/
theorem BSound.weaken {α : Type} {P P' : EvalState → Prop} {m : EvalM α} {Q : α → EvalState → Prop}
    (hm : BSound P m Q) (hpp : ∀ s, P' s → P s) : BSound P' m Q :=
  fun s vs ps => hm s vs (hpp s ps)

/-- A weaker postcondition. -/
theorem BSound.post {α : Type} {P : EvalState → Prop} {m : EvalM α} {Q Q' : α → EvalState → Prop}
    (hm : BSound P m Q) (hq : ∀ x s, Q x s → Q' x s) : BSound P m Q' :=
  fun s vs ps => let ⟨v, g, r⟩ := hm s vs ps; ⟨v, g, fun x hx => hq x _ (r x hx)⟩

/-- `evalAttempt` captures a completed outcome in the state it ended in. -/
theorem BSound.attempt {α : Type} {P : EvalState → Prop} {m : EvalM α} {Q : α → EvalState → Prop}
    (hm : BSound P m Q) : BSound P (evalAttempt m) (fun r s => ∀ x, r = .ok x → Q x s) := by
  intro s vs ps
  obtain ⟨v, g, r⟩ := hm s vs ps
  rw [HeapInsertionBinderExits.evalAttempt_run]
  rcases hr : m.runState s with ⟨o, t⟩
  rw [hr] at v g r
  cases o with
  | ok a => exact ⟨v, g, fun y hy x hx => by cases hy; cases hx; exact r a rfl⟩
  | error e => exact ⟨v, g, fun y hy x hx => by cases hy; cases hx⟩
  | incomplete => exact ⟨v, g, fun _ h => by cases h⟩

/-- `withNestedMissingOutput` reframes an error and keeps every success and every state. -/
theorem BSound.nested {α : Type} {P : EvalState → Prop} {m : EvalM α} {Q : α → EvalState → Prop}
    (hm : BSound P m Q) (hp : GMono P) : BSound P (withNestedMissingOutput m) Q := by
  unfold withNestedMissingOutput
  refine BSound.bind hm.attempt hp (fun r => ?_)
  cases r with
  | ok x => exact BSound.pure x (fun s h => h.2 x rfl)
  | error e => exact BSound.error _

theorem BSound.mapM {α β : Type} {P : EvalState → Prop} (hp : GMono P) {f : α → EvalM β}
    {Q : β → EvalState → Prop} (hq : ∀ b, GMono (Q b)) (xs : List α) (hf : ∀ x ∈ xs, BSound P (f x) Q) :
    BSound P (xs.mapM f) (fun ys s => ∀ y ∈ ys, Q y s) := by
  suffices h : ∀ (ys : List α) (acc : List β), (∀ y ∈ ys, BSound P (f y) Q) →
      BSound (fun s => P s ∧ ∀ b ∈ acc, Q b s) (List.mapM.loop f ys acc) (fun zs s => ∀ z ∈ zs, Q z s) by
    exact (h xs [] hf).weaken (fun s ps => ⟨ps, fun _ hb => nomatch hb⟩)
  intro ys
  induction ys with
  | nil =>
    intro acc _
    exact BSound.pure _ (fun s ps z hz => ps.2 z (List.mem_reverse.mp hz))
  | cons y ys ih =>
    intro acc hys
    have hpacc : GMono (fun s => P s ∧ ∀ b ∈ acc, Q b s) :=
      fun s t g h => ⟨hp s t g h.1, fun b hb => hq b s t g (h.2 b hb)⟩
    show BSound _ (f y >>= fun b => List.mapM.loop f ys (b :: acc)) _
    refine BSound.bind ((hys y List.mem_cons_self).weaken (fun _ h => h.1)) hpacc (fun b => ?_)
    refine (ih (b :: acc) (fun z hz => hys z (List.mem_cons_of_mem _ hz))).weaken (fun s h => ⟨h.1.1, fun z hz => ?_⟩)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.2
    · exact h.1.2 z hz

/-- The combined request contract: the entry state is reached and the request's arguments are valid in its heap
    (E-5's `CallPre`) and bounded by its recorded activations; every answer ends in a reached state with both
    indexes no smaller, and a result is valid and bounded there. -/
def bornContract : Contract where
  Pre c s := Reached s ∧ CallPre c s.needs ∧ CallPreB s.lexicalActivations.size c
  Post c s r := Reached r.2 ∧ Grows s r.2 ∧
    ∀ x, r.1 = .ok x → CallPost c x r.2.needs ∧ CallPostB r.2.lexicalActivations.size c x

/-- The precondition of a request survives growth. -/
theorem gmono_pre (c : EvalCall) :
    GMono (fun s => CallPre c s.needs ∧ CallPreB s.lexicalActivations.size c) :=
  fun _ _ g v => ⟨AddressInvariant.callPre_mono c _ _ g.1 v.1, callPreB_mono g.2 c v.2⟩

/-- The postcondition of a request survives growth. -/
theorem gmono_post (c : EvalCall) (x : c.Ret) :
    GMono (fun s => CallPost c x s.needs ∧ CallPostB s.lexicalActivations.size c x) :=
  fun _ _ g v => ⟨AddressInvariant.callPost_mono c x _ _ g.1 v.1, callPostB_mono g.2 c x v.2⟩

/-- A recursive request of an answer that keeps the combined contract. -/
theorem BSound.call {rec : EvalRec} (hrec : bornContract.Rec rec) (c : EvalCall) {P : EvalState → Prop}
    (hreq : ∀ s, P s → CallPre c s.needs ∧ CallPreB s.lexicalActivations.size c) :
    BSound P (rec c) (fun x s => CallPost c x s.needs ∧ CallPostB s.lexicalActivations.size c x) :=
  fun s hs ps => hrec c s ⟨hs, (hreq s ps).1, (hreq s ps).2⟩

/-- A body that keeps the triple of its own call keeps the combined contract there. -/
theorem bornContract_of_bsound {rec : EvalRec} {c : EvalCall}
    (h : BSound (fun s => CallPre c s.needs ∧ CallPreB s.lexicalActivations.size c) (evalStep rec c)
      (fun x s => CallPost c x s.needs ∧ CallPostB s.lexicalActivations.size c x)) (s : EvalState)
    (hpre : bornContract.Pre c s) : bornContract.Post c s ((evalStep rec c).runState s) :=
  h s hpre.1 hpre.2

/-! ## 6. Allocation and supply formation

`supplyNeed` forwards a parameter's existing cell or allocates one suspended expression. `NeedSupply.form`, the
supply former of every call, runs it for each ordinary written argument; a computed spread asks the evaluator
(`SpreadB`). -/

/-- **THE ALLOCATION LAW.** `allocateNeedAs`, from a suspension valid in the heap before the push
    (`AddressInvariant.allocateAs_spec`'s premise) and bounded by the recorded activations: the state stays
    reached, in particular the new cell is born. -/
theorem allocateAs_bsound {P : EvalState → Prop} {role : NeedInvocationRole} {susp : NeedSuspension}
    (hreq : ∀ s, P s → AddressInvariant.SuspV s.needs susp ∧ bnd s.lexicalActivations.size susp) :
    BSound P (allocateNeedAs role susp) (fun a s => a < s.needs.size) := by
  intro s hs ps
  obtain ⟨hv, hb⟩ := hreq s ps
  have hspec := AddressInvariant.allocateAs_spec (P := fun h => AddressInvariant.SuspV h susp) (role := role)
    (fun _ h => h) (fun _ _ g v => AddressInvariant.SuspV.mono g v) s hs.inv hv
  rw [NeedControl.Allocation.allocateAs_run] at hspec ⊢
  exact ⟨reached_push hs role susp hspec.1 hv hb, ⟨hspec.2.1, Nat.le_refl _⟩, hspec.2.2⟩

/-- A Ready cell. -/
theorem ready_bsound {P : EvalState → Prop} {v : CountedResult}
    (hreq : ∀ s, P s → AddressInvariant.CRV s.needs v) :
    BSound P (readyNeed v) (fun a s => a < s.needs.size) :=
  allocateAs_bsound (role := .supplied) (susp := .ready v) (fun s ps => ⟨hreq s ps, trivial⟩)

/-- **`supplyNeed`**: a parameter's existing cell is forwarded, a refused parameter stops in the entry state, and
    every other source is allocated as one suspended expression. From a caller whose need tier is valid in the
    heap and a source and caller bounded by the recorded activations, the state stays reached: a fresh cell is
    born at the push (`allocateAs_bsound`). -/
theorem supply_bsound {P : EvalState → Prop} {source : Expr} {caller : EvalCtx} {values : ValEnv}
    (hreq : ∀ s, P s → (ValidCtx s.needs caller ∧ AddressInvariant.VEV s.needs values) ∧
      BExpr s.lexicalActivations.size source ∧ BCtx s.lexicalActivations.size caller) :
    BSound P (supplyNeed source caller values) (fun a s => a < s.needs.size) := by
  intro s hs ps
  obtain ⟨hv, hsrc, hcal⟩ := hreq s ps
  by_cases hpar : ∃ name, source = .param name
  · obtain ⟨name, rfl⟩ := hpar
    rcases HeapAddressValidity.captured_run name caller s with hrefused | ⟨act?, t, hc, ht, hact⟩
    · rw [NeedControl.Allocation.supply_param_refused name caller values s _ hrefused]
      exact ⟨hs, Grows.refl s, fun _ h => by cases h⟩
    have ht' : Reached t := by rw [ht]; exact hs
    have hg : Grows s t := by rw [ht]; exact Grows.refl s
    have hn : t.needs = s.needs := by rw [ht]
    have ha : t.lexicalActivations = s.lexicalActivations := by rw [ht]
    cases hl : lookupAssoc name (act?.map ParameterActivation.needs |>.getD caller.needEnv) with
    | some a =>
      rw [NeedControl.Allocation.supply_param_transports name caller values s t act? a hc hl]
      refine ⟨ht', hg, fun x hx => ?_⟩
      cases hx
      have venv : ValidNeedEnv s.needs (act?.map ParameterActivation.needs |>.getD caller.needEnv) :=
        AddressInvariant.tier_valid hv.1 (fun act e => by
          obtain ⟨i, hi⟩ := hact act e
          exact hs.inv.activations i act hi)
      show a < t.needs.size
      rw [hn]
      exact venv.lookup hl
    | none =>
      rw [NeedControl.Allocation.supply_unbound_param name caller values s t act? hc hl,
        ← NeedControl.Allocation.allocate_run]
      have halloc := allocateAs_bsound (P := fun u => u = t) (role := .supplied)
        (susp := .expression (.param name) caller values)
        (fun u hu => by subst hu; rw [hn, ha]; exact ⟨hv, hsrc, hcal⟩) t ht' rfl
      exact ⟨halloc.1, hg.trans halloc.2.1, halloc.2.2⟩
  · rw [NeedControl.Allocation.supply_nonparameter source caller values s (fun n h => hpar ⟨n, h⟩),
      ← NeedControl.Allocation.allocate_run]
    exact allocateAs_bsound (P := fun u => u = s) (role := .supplied) (susp := .expression source caller values)
      (fun u hu => by subst hu; exact ⟨hv, hsrc, hcal⟩) s hs rfl

/-- A sourced supply in a state: valid addresses and bounded written sources. -/
def SourcedB (xs : List NeedSupply.Sourced) (s : EvalState) : Prop :=
  ValidSourced s.needs xs ∧ bnd s.lexicalActivations.size xs

theorem sourcedB_mono (xs : List NeedSupply.Sourced) : GMono (SourcedB xs) :=
  fun _ _ g v => ⟨ValidSourced.mono g.1 v.1, Bnd.mono g.2 xs v.2⟩

theorem sourcedB_append {xs ys : List NeedSupply.Sourced} {s : EvalState} (hx : SourcedB xs s) (hy : SourcedB ys s) :
    SourcedB (xs ++ ys) s := by
  refine ⟨ValidSourced.append hx.1 hy.1, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact hx.2 p hp
  · exact hy.2 p hp

/-- The computed-spread capability under the combined contract. -/
def SpreadB (spread : NeedSupply.SpreadEval) : Prop :=
  ∀ e ctx env, BSound (fun s => (ValidCtx s.needs ctx ∧ AddressInvariant.VEV s.needs env) ∧
      (bnd s.lexicalActivations.size e ∧ bnd s.lexicalActivations.size ctx))
    (spread e ctx env) (fun x s => AddressInvariant.SupplyV s.needs x ∧ bnd s.lexicalActivations.size x)

/-- The recursive answer's spread keeps it. -/
theorem spreadB_rec {rec : EvalRec} (hrec : bornContract.Rec rec) : SpreadB rec.evalSupplySpread :=
  fun e ctx env => BSound.call hrec (.evalSupplySpread e ctx env) (fun _ ps => ps)

omit [AliasDomain] in
/-- The written source a cell retains: the stored suspension's, bounded with it. -/
theorem needWrittenSource_run (a : Nat) (s : EvalState) :
    ∃ o, (needWrittenSource? a).runState s = (.ok o, s) ∧
      ∀ e, o = some e → ∃ c caller values, s.needs[a]? = some c ∧ c.suspension = .expression e caller values := by
  unfold needWrittenSource?
  rw [HeapInsertionBinderExits.get_bind_run]
  split
  · rename_i heq
    exact ⟨_, rfl, fun e he => by cases he; exact ⟨_, _, _, heq, rfl⟩⟩
  · exact ⟨none, rfl, fun e he => nomatch he⟩

theorem needWrittenSource_bsound {P : EvalState → Prop} (a : Nat) :
    BSound P (needWrittenSource? a) (fun o s => bnd s.lexicalActivations.size o) := by
  intro s hs _
  obtain ⟨o, hr, ho⟩ := needWrittenSource_run a s
  rw [hr]
  refine ⟨hs, Grows.refl s, fun x hx e he => ?_⟩
  cases hx
  obtain ⟨c, caller, values, hc, hsusp⟩ := ho e he
  have := (hs.stored a c hc).1
  rw [hsusp] at this
  exact this.1

/-- The known slice of a spread parameter: read only. -/
theorem slice_bsound {P : EvalState → Prop} (operand : Expr) (caller : EvalCtx) :
    BSound P (spreadCollectorSlice? operand caller) (fun r s => AddressInvariant.OptSliceV s.needs r) := by
  intro s hs _
  obtain ⟨r, t, hr, ht, hfound⟩ := HeapAddressValidity.slice_run operand caller s
  rw [hr]
  refine ⟨(by rw [ht]; exact hs), (by rw [ht]; exact Grows.refl s), fun x hx slice hslice => ?_⟩
  subst hx hslice
  obtain ⟨a, cell, hc, hsusp⟩ := hfound slice rfl
  have hn : t.needs = s.needs := by rw [ht]
  show ValidAddresses t.needs slice
  rw [hn]
  exact HeapAddressValidity.collector_members_valid hs.inv.collectors hc hsusp

omit [AliasDomain] in
/-- An ordinary written argument's slot is its one supplied cell. -/
theorem slot_ordinary (spread : NeedSupply.SpreadEval) (ctx : EvalCtx) (env : ValEnv) (e : Expr)
    (h : ∀ operand, e ≠ .sequenceSpread operand) :
    NeedSupply.slot spread ctx env e = (supplyNeed e ctx env >>= fun a => pure [(a, some e)]) := by
  cases e <;> first | rfl | exact absurd rfl (h _)

/-- **ONE SLOT OF A SUPPLY.** A spread parameter's known slice is transported, a computed spread asks the
    evaluator, and an ordinary written argument is supplied by `supplyNeed`. -/
theorem slot_bsound {P : EvalState → Prop} (hp : GMono P) {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} {e : Expr} (hs : SpreadB spread)
    (hreq : ∀ s, P s → (ValidCtx s.needs ctx ∧ AddressInvariant.VEV s.needs env) ∧
      BExpr s.lexicalActivations.size e ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (NeedSupply.slot spread ctx env e) SourcedB := by
  by_cases hsp : ∃ operand, e = .sequenceSpread operand
  · obtain ⟨operand, rfl⟩ := hsp
    unfold NeedSupply.slot
    dsimp only
    refine BSound.bind (slice_bsound operand ctx) hp (fun r => ?_)
    cases r with
    | some slice =>
      dsimp only
      refine (BSound.mapM (P := fun s => ValidAddresses s.needs slice)
        (Q := fun (y : NeedSupply.Sourced) s => y.1 < s.needs.size ∧ bnd s.lexicalActivations.size y)
        (fun _ _ g v => ValidAddresses.mono g.1 v)
        (fun y _ _ g v => ⟨Nat.lt_of_lt_of_le v.1 g.1, Bnd.mono g.2 y v.2⟩) slice (fun a ha => ?_)).weaken
          (fun s h => h.2 slice rfl) |>.post (fun ys s h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩)
      refine BSound.bind (needWrittenSource_bsound a) (fun _ _ g v => ValidAddresses.mono g.1 v) (fun o => ?_)
      exact BSound.pure _ (fun s h => ⟨h.1 a ha, trivial, h.2⟩)
    | none =>
      dsimp only
      refine BSound.bind ((hs (.sequenceSpread operand) ctx env).weaken
        (fun s h => ⟨(hreq s h.1).1, (hreq s h.1).2.1, (hreq s h.1).2.2⟩))
        (hp.and (fun _ _ g v => AddressInvariant.OptSliceV.mono g.1 v)) (fun supply => ?_)
      cases supply with
      | items values =>
        dsimp only
        refine (BSound.mapM (P := fun s => AddressInvariant.RLV s.needs values)
          (Q := fun (y : NeedSupply.Sourced) s => y.1 < s.needs.size ∧ bnd s.lexicalActivations.size y)
          (fun _ _ g v => AddressInvariant.RLV.mono g.1 v)
          (fun y _ _ g v => ⟨Nat.lt_of_lt_of_le v.1 g.1, Bnd.mono g.2 y v.2⟩) values (fun v hv => ?_)).weaken
            (fun s h => h.2.1) |>.post (fun ys s h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩)
        refine BSound.bind (ready_bsound (v := (v, Result.valueCount v)) (fun s h => h v hv))
          (fun _ _ g v => AddressInvariant.RLV.mono g.1 v) (fun a => ?_)
        exact BSound.pure _ (fun s h => ⟨h.2, trivial, fun _ he => nomatch he⟩)
      | cells cells =>
        exact BSound.pure _ (fun s h => ⟨h.2.1, h.2.2⟩)
  · rw [slot_ordinary spread ctx env e (fun operand h => hsp ⟨operand, h⟩)]
    refine BSound.bind (supply_bsound hreq) hp (fun a => ?_)
    exact BSound.pure _ (fun s h => ⟨fun p hp => by
        rw [List.mem_singleton] at hp
        subst hp
        exact h.2, fun p hp => by
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨trivial, fun e' he' => by cases he'; exact (hreq s h.1).2.1⟩⟩)

/-- **SUPPLY FORMATION** (`NeedSupply.form`, the supply former of every call): from a caller valid in the heap
    and arguments and a caller bounded by the recorded activations, every outcome leaves a reached state, and a
    formed supply is valid and bounded there. Every cell it allocates is born at its push. -/
theorem form_bsound {P : EvalState → Prop} (hp : GMono P) {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} (hs : SpreadB spread) (args : OutputBundle)
    (hreq : ∀ s, P s → (ValidCtx s.needs ctx ∧ AddressInvariant.VEV s.needs env) ∧
      (∀ e ∈ args, BExpr s.lexicalActivations.size e) ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (NeedSupply.form spread ctx env args) SourcedB := by
  induction args generalizing P with
  | nil =>
    unfold NeedSupply.form
    exact BSound.pure _ (fun s _ => ⟨fun _ m => (nomatch m), fun _ m => (nomatch m)⟩)
  | cons e rest ih =>
    unfold NeedSupply.form
    refine BSound.bind (slot_bsound hp hs
      (fun s ps => ⟨(hreq s ps).1, (hreq s ps).2.1 e List.mem_cons_self, (hreq s ps).2.2⟩)) hp (fun head => ?_)
    refine BSound.bind (ih (hp.and (sourcedB_mono head))
      (fun s ps => ⟨(hreq s ps.1).1, fun e' he' => (hreq s ps.1).2.1 e' (List.mem_cons_of_mem _ he'),
        (hreq s ps.1).2.2⟩)) (hp.and (sourcedB_mono head)) (fun tail => ?_)
    exact BSound.pure _ (fun s ps => sourcedB_append ps.1.2 ps.2)

/-- The address projection of the same formation. -/
theorem addresses_bsound {P : EvalState → Prop} (hp : GMono P) {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} (hs : SpreadB spread) (args : OutputBundle)
    (hreq : ∀ s, P s → (ValidCtx s.needs ctx ∧ AddressInvariant.VEV s.needs env) ∧
      (∀ e ∈ args, BExpr s.lexicalActivations.size e) ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (NeedSupply.addresses spread ctx env args) (fun xs s => ValidAddresses s.needs xs) := by
  unfold NeedSupply.addresses
  refine BSound.bind (form_bsound hp hs args hreq) hp (fun xs => ?_)
  exact BSound.pure _ (fun s h => h.2.1.addresses)


/-! ## 7. The enclosing calls

The ordinary call forms its supply and dispatches it: `evalResolvedCallCounted` (sourced), `evalUserCallCounted` and
`evalConditionalCallCounted` (addresses). Each keeps the combined contract whenever its recursive answer does: the
arguments it supplies are its own request's, in its own request's caller. -/

/-- The supply of a call whose callee is no alias: formed, then dispatched. -/
theorem resolved_supply_bsound {rec : EvalRec} (hrec : bornContract.Rec rec) (callee : Algorithm)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    BSound (fun s => CallPre (.evalResolvedCallCounted callee args ctx env name origin) s.needs ∧
        CallPreB s.lexicalActivations.size (.evalResolvedCallCounted callee args ctx env name origin))
      (NeedSupply.form rec.evalSupplySpread ctx env args >>= fun cells =>
        rec.evalSuppliedCallCounted origin callee cells ctx env name)
      (fun x s => CallPost (.evalResolvedCallCounted callee args ctx env name origin) x s.needs ∧
        CallPostB s.lexicalActivations.size (.evalResolvedCallCounted callee args ctx env name origin) x) := by
  have hP := gmono_pre (.evalResolvedCallCounted callee args ctx env name origin)
  refine BSound.bind (form_bsound hP (spreadB_rec hrec) args
    (fun s ps => ⟨⟨ps.1.2.1, ps.1.2.2⟩, ps.2.2.1, ps.2.2.2.1⟩)) hP (fun cells => ?_)
  exact (BSound.call hrec (.evalSuppliedCallCounted origin callee cells ctx env name)
    (fun s ps => ⟨⟨ps.1.1.1, ps.2.1, ps.1.1.2.1, ps.1.1.2.2⟩, ps.1.2.2.2.2, ps.1.2.1, ps.2.2, ps.1.2.2.2.1⟩)).post
    (fun x s h => ⟨h.1, h.2⟩)

/-- The dispatch safety net: an alias callee is resolved, then called with the same written arguments. -/
theorem resolved_alias_bsound {rec : EvalRec} (hrec : bornContract.Rec rec) (callee : Algorithm)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    BSound (fun s => CallPre (.evalResolvedCallCounted callee args ctx env name origin) s.needs ∧
        CallPreB s.lexicalActivations.size (.evalResolvedCallCounted callee args ctx env name origin))
      (rec.resolveAliasTarget callee ctx >>= fun target =>
        rec.evalResolvedCallCounted target args ctx env name origin)
      (fun x s => CallPost (.evalResolvedCallCounted callee args ctx env name origin) x s.needs ∧
        CallPostB s.lexicalActivations.size (.evalResolvedCallCounted callee args ctx env name origin) x) := by
  have hP := gmono_pre (.evalResolvedCallCounted callee args ctx env name origin)
  refine BSound.bind (BSound.call hrec (.resolveAliasTarget callee ctx)
    (fun s ps => ⟨ps.1.2.1, ps.2.1, ps.2.2.2.1⟩)) hP (fun target => ?_)
  exact (BSound.call hrec (.evalResolvedCallCounted target args ctx env name origin)
    (fun s ps => ⟨ps.1.1, ps.2.2, ps.1.2.2.1, ps.1.2.2.2.1, ps.1.2.2.2.2⟩)).post (fun x s h => ⟨h.1, h.2⟩)

/-- **THE ORDINARY CALL KEEPS THE COMBINED CONTRACT** (`evalResolvedCallCounted`, every callee): its supply is
    formed in a reached state and every cell the formation allocates is born at its push. -/
theorem evalResolvedCallCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ callee args ctx env name origin, c = .evalResolvedCallCounted callee args ctx env name origin) := by
  rintro rec hrec c s ⟨callee, args, ctx, env, name, origin, rfl⟩ hpre
  refine bornContract_of_bsound ?_ s hpre
  show BSound _ (EvalBody.evalResolvedCallCounted rec callee args ctx env name origin) _
  unfold EvalBody.evalResolvedCallCounted
  cases callee with
  | alias parent opens props target id reference => exact resolved_alias_bsound hrec _ args ctx env name origin
  | mk parent params opens props output id => exact resolved_supply_bsound hrec _ args ctx env name origin
  | builtin b => exact resolved_supply_bsound hrec _ args ctx env name origin
  | conditional parent opens branches id => exact resolved_supply_bsound hrec _ args ctx env name origin

/-- The user call: the address projection of the same formation, then the user supply. -/
theorem evalUserCallCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ callee args ctx env, c = .evalUserCallCounted callee args ctx env) := by
  rintro rec hrec c s ⟨callee, args, ctx, env, rfl⟩ hpre
  refine bornContract_of_bsound ?_ s hpre
  have hP := gmono_pre (.evalUserCallCounted callee args ctx env)
  show BSound _ (NeedSupply.addresses rec.evalSupplySpread ctx env args >>= fun cells =>
    rec.evalNeedUserSupply callee cells ctx env) _
  refine BSound.bind (addresses_bsound hP (spreadB_rec hrec) args
    (fun s ps => ⟨ps.1, ps.2.2.1, ps.2.2.2⟩)) hP (fun cells => ?_)
  exact (BSound.call hrec (.evalNeedUserSupply callee cells ctx env)
    (fun s ps => ⟨⟨ps.2, ps.1.1.1, ps.1.1.2⟩, ps.1.2.1, ps.1.2.2.2⟩)).post (fun x s h => ⟨h.1, h.2⟩)

/-- The clause-family call: the address projection, then the family supply. -/
theorem evalConditionalCallCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ callee args ctx env name, c = .evalConditionalCallCounted callee args ctx env name) := by
  rintro rec hrec c s ⟨callee, args, ctx, env, name, rfl⟩ hpre
  refine bornContract_of_bsound ?_ s hpre
  have hP := gmono_pre (.evalConditionalCallCounted callee args ctx env name)
  show BSound _ (NeedSupply.addresses rec.evalSupplySpread ctx env args >>= fun cells =>
    rec.evalNeedFamilySupply callee cells ctx env name) _
  refine BSound.bind (addresses_bsound hP (spreadB_rec hrec) args
    (fun s ps => ⟨ps.1, ps.2.2.1, ps.2.2.2⟩)) hP (fun cells => ?_)
  exact (BSound.call hrec (.evalNeedFamilySupply callee cells ctx env name)
    (fun s ps => ⟨⟨ps.2, ps.1.1.1, ps.1.1.2⟩, ps.1.2.1, ps.1.2.2.2⟩)).post (fun x s h => ⟨h.1, h.2⟩)

/-! ## 8. The builtin spine: from the formed supply to the binder -/

/-- The arguments a builtin receives from a formed supply: each cell with its written source. -/
def suppliedArguments (cells : List NeedSupply.Sourced) : List ResolvedArgumentAlgorithm :=
  cells.map fun (address, source?) =>
    ({ need := address, source? := source? } :
      ResolvedArgumentAlgorithm)

omit [AliasDomain] in
theorem suppliedArguments_valid {h : Array NeedCell} {cells : List NeedSupply.Sourced} (v : ValidSourced h cells) :
    AddressInvariant.RALV h (suppliedArguments cells) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨address, source?⟩ := p
  exact v _ hp

theorem suppliedArguments_bnd {n : Nat} {cells : List NeedSupply.Sourced} (h : bnd n cells) :
    bnd n (suppliedArguments cells) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨address, source?⟩ := p
  exact (h _ hp).2

omit [AliasDomain] in
/-- A builtin callee's dispatch is the builtin's application to the supplied cells, in the same state. -/
theorem evalSuppliedCallCounted_builtin (rec : EvalRec) (origin : CalleeOrigin) (b : Builtin)
    (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (name : String) :
    evalStep rec (.evalSuppliedCallCounted origin (.builtin b) cells ctx env name) =
      rec (.applyBuiltinCounted b (suppliedArguments cells) ctx env) := rfl

omit [AliasDomain] in
/-- A collection builtin's application is its sequence consumer, in the same state. -/
theorem applyBuiltinCounted_sequence (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (hmeta : sequenceBuiltinMetadata? b = some metadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    evalStep rec (.applyBuiltinCounted b args ctx env) =
      withNestedMissingOutput (rec (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  show EvalBody.applyBuiltinCounted rec b args ctx env = _
  unfold EvalBody.applyBuiltinCounted
  simp only [hmeta] <;> rfl

omit [AliasDomain] in
/-- The sequence consumer's first request is the binder, in the same state. -/
theorem applyBuiltinCountedSequence_binder (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∃ k : BoundSequenceBuiltinArguments → EvalM CountedResult,
      evalStep rec (.applyBuiltinCountedSequence b metadata args ctx env) =
        (rec (.bindSequenceBuiltinArguments b metadata args ctx) >>= k) :=
  ⟨_, rfl⟩

/-- The builtin dispatch keeps the combined contract: a builtin callee is applied to the supplied cells, and an
    alias callee is resolved and dispatched again. -/
theorem evalSuppliedCallCounted_keeps : bornContract.BodyAt (fun c =>
    (∃ origin b cells ctx env name, c = .evalSuppliedCallCounted origin (.builtin b) cells ctx env name) ∨
    ∃ origin parent opens props target id reference cells ctx env name,
      c = .evalSuppliedCallCounted origin (.alias parent opens props target id reference) cells ctx env name) := by
  rintro rec hrec c s (⟨origin, b, cells, ctx, env, name, rfl⟩ |
    ⟨origin, parent, opens, props, target, id, reference, cells, ctx, env, name, rfl⟩) hpre
  · refine bornContract_of_bsound ?_ s hpre
    rw [evalSuppliedCallCounted_builtin]
    exact (BSound.call hrec (.applyBuiltinCounted b (suppliedArguments cells) ctx env)
      (fun s ps => ⟨⟨suppliedArguments_valid ps.1.2.1, ps.1.2.2.1, ps.1.2.2.2⟩,
        suppliedArguments_bnd ps.2.2.2.1, ps.2.2.2.2⟩)).post (fun x s h => ⟨h.1, h.2⟩)
  · refine bornContract_of_bsound ?_ s hpre
    have hP := gmono_pre (.evalSuppliedCallCounted origin (.alias parent opens props target id reference) cells ctx
      env name)
    show BSound _ (rec.resolveAliasTarget (.alias parent opens props target id reference) ctx >>= fun resolved =>
      rec.evalSuppliedCallCounted origin resolved cells ctx env name) _
    refine BSound.bind (BSound.call hrec (.resolveAliasTarget _ ctx)
      (fun s ps => ⟨ps.1.2.2.1, ps.2.2.1, ps.2.2.2.2⟩)) hP (fun resolved => ?_)
    exact (BSound.call hrec (.evalSuppliedCallCounted origin resolved cells ctx env name)
      (fun s ps => ⟨ps.1.1, ps.1.2.1, ps.2.2, ps.1.2.2.2.1, ps.1.2.2.2.2⟩)).post (fun x s h => ⟨h.1, h.2⟩)

/-- A collection builtin's application keeps the combined contract. -/
theorem applyBuiltinCounted_sequence_keeps : bornContract.BodyAt (fun c =>
    ∃ b metadata args ctx env, sequenceBuiltinMetadata? b = some metadata ∧ c = .applyBuiltinCounted b args ctx env) := by
  rintro rec hrec c s ⟨b, metadata, args, ctx, env, hmeta, rfl⟩ hpre
  refine bornContract_of_bsound ?_ s hpre
  rw [applyBuiltinCounted_sequence rec b metadata hmeta]
  exact ((BSound.call hrec (.applyBuiltinCountedSequence b metadata args ctx env) (fun s ps => ps)).nested
    (gmono_pre (.applyBuiltinCounted b args ctx env))).post (fun x s h => ⟨h.1, h.2⟩)

omit [AliasDomain] in
/-- A supply of ordinary written arguments is formed without the evaluator: the same for every spread capability. -/
theorem form_ordinary (spread spread' : NeedSupply.SpreadEval) (ctx : EvalCtx) (env : ValEnv) :
    ∀ args : OutputBundle, (∀ e ∈ args, ∀ operand, e ≠ .sequenceSpread operand) →
      NeedSupply.form spread ctx env args = NeedSupply.form spread' ctx env args
  | [], _ => rfl
  | e :: rest, h => by
    show (NeedSupply.slot spread ctx env e >>= fun head => NeedSupply.form spread ctx env rest >>= fun tail =>
        pure (head ++ tail)) =
      (NeedSupply.slot spread' ctx env e >>= fun head => NeedSupply.form spread' ctx env rest >>= fun tail =>
        pure (head ++ tail))
    rw [slot_ordinary spread ctx env e (h e List.mem_cons_self),
      slot_ordinary spread' ctx env e (h e List.mem_cons_self),
      form_ordinary spread spread' ctx env rest (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]

omit [AliasDomain] in
/-- A supply of ordinary written arguments runs no recursive call, so it never ends incomplete. -/
theorem form_ordinary_completes (spread : NeedSupply.SpreadEval) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (args : OutputBundle) (s : EvalState), (∀ e ∈ args, ∀ operand, e ≠ .sequenceSpread operand) →
      ((NeedSupply.form spread ctx env args).runState s).1 ≠ .incomplete
  | [], _, _ => nofun
  | e :: rest, s, h => by
    show ((NeedSupply.slot spread ctx env e >>= fun head => NeedSupply.form spread ctx env rest >>= fun tail =>
        pure (head ++ tail)).runState s).1 ≠ .incomplete
    rw [slot_ordinary spread ctx env e (h e List.mem_cons_self), EvalM.bind_runState, EvalM.bind_runState]
    rcases AlgorithmProjectionLaws.supply_shape e ctx env s with ⟨err, he⟩ | ⟨a, t, ha, _⟩
    · rw [he]; nofun
    · rw [ha]
      show ((NeedSupply.form spread ctx env rest >>= fun tail => pure ([(a, some e)] ++ tail)).runState t).1 ≠ .incomplete
      have ih := form_ordinary_completes spread ctx env rest t (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      rw [EvalM.bind_runState]
      rcases hr : (NeedSupply.form spread ctx env rest).runState t with ⟨o, u⟩
      rw [hr] at ih
      cases o with
      | ok _ | error _ => nofun
      | incomplete => exact absurd rfl ih

/-- **A BUILTIN CALL OVER WRITTEN ARGUMENTS REACHES ITS BINDER IN A BORN STATE.** The call
    `evalResolvedCallCounted (.builtin b) args ctx env …` is entered in a reached state `s`, with its caller valid
    in the heap (E-5's `CallPre`, which holds at every reached request: `public_entries_inv`) and its arguments and
    caller bounded by the recorded activations; `args` holds no spread, so the supply is formed without the
    evaluator. Then, for EVERY evaluator answer `rec` (every fuel iterate and production):
    * the supply is refused with one error (an unavailable parameter), the same for every answer; or
    * it is formed as `cells`, leaving a state `t`, and the requests that follow are made in `t`: the dispatch
      `evalSuppliedCallCounted`, the application `applyBuiltinCounted`, the sequence consumer
      `applyBuiltinCountedSequence` and its first request, the binder `bindSequenceBuiltinArguments`.
    `t` is reached: each argument is a parameter's forwarded cell or a fresh suspended expression born at its push
    (`supply_bsound`). So production's probe at that binder is fuel-stable for every insertion length. Nothing is
    assumed of `t` or of the binder's outcome: a walk that misses is covered with one that hits. -/
theorem builtin_call_binder_born (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (hmeta : sequenceBuiltinMetadata? b = some metadata) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (name : String) (origin : CalleeOrigin) (hargs : ∀ e ∈ args, ∀ operand, e ≠ .sequenceSpread operand)
    (s : EvalState) (hs : Reached s)
    (hpre : CallPre (.evalResolvedCallCounted (.builtin b) args ctx env name origin) s.needs)
    (hbnd : (∀ e ∈ args, BExpr s.lexicalActivations.size e) ∧ BCtx s.lexicalActivations.size ctx) :
    (∃ err t, ∀ rec, (evalStep rec (.evalResolvedCallCounted (.builtin b) args ctx env name origin)).runState s =
      (.error err, t)) ∨
    ∃ cells t, Reached t ∧ Grows s t ∧
      (∀ rec, (evalStep rec (.evalResolvedCallCounted (.builtin b) args ctx env name origin)).runState s =
        (rec (.evalSuppliedCallCounted origin (.builtin b) cells ctx env name)).runState t) ∧
      (∀ rec, evalStep rec (.evalSuppliedCallCounted origin (.builtin b) cells ctx env name) =
        rec (.applyBuiltinCounted b (suppliedArguments cells) ctx env)) ∧
      (∀ rec, evalStep rec (.applyBuiltinCounted b (suppliedArguments cells) ctx env) =
        withNestedMissingOutput (rec (.applyBuiltinCountedSequence b metadata (suppliedArguments cells) ctx env))) ∧
      (∀ rec, ∃ k, evalStep rec (.applyBuiltinCountedSequence b metadata (suppliedArguments cells) ctx env) =
        (rec (.bindSequenceBuiltinArguments b metadata (suppliedArguments cells) ctx) >>= k)) ∧
      CallPre (.bindSequenceBuiltinArguments b metadata (suppliedArguments cells) ctx) t.needs ∧
      ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded b (suppliedArguments cells) k t := by
  let spread₀ : NeedSupply.SpreadEval := fun _ _ _ => EvalM.error .badArity
  have hs₀ : SpreadB spread₀ := fun _ _ _ => BSound.error _
  have hform := form_bsound
    (P := fun u => (ValidCtx u.needs ctx ∧ AddressInvariant.VEV u.needs env) ∧
      (∀ e ∈ args, BExpr u.lexicalActivations.size e) ∧ BCtx u.lexicalActivations.size ctx)
    (fun _ _ g v => ⟨⟨HeapAddressValidity.ValidCtx.mono g.1 v.1.1, AddressInvariant.VEV.mono g.1 v.1.2⟩,
      fun e he => BExpr.mono g.2 (v.2.1 e he), BCtx.mono g.2 v.2.2⟩)
    hs₀ args (fun _ ps => ps) s hs ⟨⟨hpre.2.1, hpre.2.2⟩, hbnd⟩
  have heq : ∀ rec, (evalStep rec (.evalResolvedCallCounted (.builtin b) args ctx env name origin)).runState s =
      (NeedSupply.form spread₀ ctx env args >>= fun cells =>
        rec (.evalSuppliedCallCounted origin (.builtin b) cells ctx env name)).runState s := by
    intro rec
    show (NeedSupply.form rec.evalSupplySpread ctx env args >>= fun cells =>
      rec.evalSuppliedCallCounted origin (.builtin b) cells ctx env name).runState s = _
    rw [form_ordinary rec.evalSupplySpread spread₀ ctx env args hargs]
    rfl
  obtain ⟨ht, hg, hpost⟩ := hform
  cases hr : (NeedSupply.form spread₀ ctx env args).runState s with
  | mk o t =>
    rw [hr] at ht hg hpost
    cases o with
    | error err => exact .inl ⟨err, t, fun rec => by rw [heq rec, EvalM.bind_runState, hr]⟩
    | ok cells =>
      have hsrc : SourcedB cells t := hpost cells rfl
      exact .inr ⟨cells, t, ht, hg, fun rec => by rw [heq rec, EvalM.bind_runState, hr],
        fun rec => evalSuppliedCallCounted_builtin rec origin b cells ctx env name,
        fun rec => applyBuiltinCounted_sequence rec b metadata hmeta _ ctx env,
        fun rec => applyBuiltinCountedSequence_binder rec b metadata _ ctx env,
        ⟨suppliedArguments_valid hsrc.1, HeapAddressValidity.ValidCtx.mono hg.1 hpre.2.1⟩,
        fun k => probeFuel_evalUnbounded ht.born b _ k⟩
    | incomplete => exact absurd (by rw [hr]) (form_ordinary_completes spread₀ ctx env args s hargs)

/-! ## 9. Every reached request, given the per-body obligation -/

/-- The combined contract refuses a state outside `Inv`. -/
theorem bornContract_refuses (c : EvalCall) (s : EvalState) :
    ¬ bornContract.Post c s (.incomplete, outsideInv) :=
  fun h => outsideInv_not_inv h.1.inv

/-- **EVERY ENTRY OF A RUN IS REACHED**, given the per-body obligation of the combined contract on every call
    (`bornContract.Body`): from a request made inside the contract, at every fuel. -/
theorem history_reached (hbody : bornContract.Body) (n : Nat) (c : EvalCall) (s : EvalState)
    (hpre : bornContract.Pre c s) :
    ∀ e ∈ (history (fun _ _ => false) n c s).entries, bornContract.Pre e.call e.state :=
  (bornContract.history_entries hbody (fun c s _ => ⟨outsideInv, bornContract_refuses c s⟩)
    (fun _ _ hp => ⟨hp.1, Grows.refl _, fun _ h => by cases h⟩) n c s hpre).1

/-- The probe premise at an entry: at a collection binder, for every insertion length. -/
def EntryProbeFuel (e : Entry) : Prop :=
  ∀ b metadata args ctx, e.call = .bindSequenceBuiltinArguments b metadata args ctx →
    ∀ k, HeapInsertionBinderExits.ProbeFuel evalUnbounded b args k e.state

theorem entryProbeFuel_of_born {e : Entry} (h : CellsBorn e.state) : EntryProbeFuel e :=
  fun b _ args _ _ k => probeFuel_evalUnbounded h b args k

/-- The public wrapper refuses before its first request, or issues one request from its entry state whose
    arguments are valid in every heap and bounded by every count of activations: the prepared program holds no
    activation. Its continuation keeps the state the request returns. -/
def PublicEntry (entry : EvalRec → EvalM Result) : Prop :=
  (∃ err : Error, ∀ rec s, (entry rec).runState s = (.error err, s)) ∨
    ∃ (c : EvalCall) (k : c.Ret → EvalM Result), ((∀ h, CallPre c h) ∧ ∀ n, CallPreB n c) ∧
      (∀ r s, ((k r).runState s).2 = s) ∧ ∀ rec s, (entry rec).runState s = (rec c >>= k).runState s

private theorem entry_ctx_bnd (n : Nat) : BCtx n { callStack := [preludeAlg] } :=
  ⟨fun a ha => by
    cases List.mem_singleton.mp ha
    simp [preludeAlg, publicProp, BAlg, deepAlg, deepProps, deepProp, deepExprs, deepOptScope], trivial⟩

private theorem take_bnd {n : Nat} : ∀ (xs : List Expr) (k : Nat), BExprs n xs → BExprs n (xs.take k)
  | [], k, _ => by rw [List.take_nil]; exact trivial
  | _ :: _, 0, _ => trivial
  | _ :: xs, .succ k, h => ⟨h.1, take_bnd xs k h.2⟩

private theorem gate_bnd {n : Nat} {a : Algorithm} {rows : RootRowInputs}
    {earlier : List Expr} {names : List Ident} (ha : BAlg n a)
    (h : rootRowGate? a rows = some (earlier, names)) : BAlg n (a.withOutput earlier) := by
  unfold rootRowGate? at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨index, names'⟩, _, heq⟩ := h
    injection heq with h₁ _
    subst h₁
    have hb := take_bnd _ index ha.output
    cases a with
    | mk => exact ⟨ha.1, ha.2.1, ha.2.2.1, hb⟩
    | _ => exact ha

private theorem missingRootInputs_entry (wired : Algorithm) (rows : RootRowInputs) (hw : ∀ n, BAlg n wired) :
    PublicEntry (fun rec => missingRootInputsWith
      (fun a => EvalRec.evalAlgOutputCountedCore rec a { callStack := [preludeAlg] } []) wired rows) := by
  unfold missingRootInputsWith
  generalize he : rootRowGate? wired rows = gate
  cases gate with
  | none => exact .inl ⟨_, fun _ _ => rfl⟩
  | some pair =>
    obtain ⟨earlier, names⟩ := pair
    cases earlier with
    | nil => exact .inl ⟨_, fun _ _ => rfl⟩
    | cons row rest =>
      exact .inr ⟨.evalAlgOutputCountedCore (wired.withOutput (row :: rest)) { callStack := [preludeAlg] } [],
        fun _ => .error (.unresolvedImplicitParams names),
        ⟨fun h => ⟨AddressInvariant.entry_ctx_valid h, AddressInvariant.VEV.nil⟩,
          fun n => ⟨gate_bnd (hw n) he, entry_ctx_bnd n⟩⟩,
        fun _ _ => rfl, fun _ _ => rfl⟩

/-- The first request of every public run (E-37's `public_entry_minted`, with the request's contracts). -/
theorem public_entry_of_prepared (program : Expr) (rows : RootRowInputs)
    (hid : ∀ n, BExpr n ((identifyPropertyExpr program).run' 0)) :
    PublicEntry (fun rec => PublicRunBridge.runResultWith rec program rows) := by
  unfold PublicEntry
  simp only [ValidationFrame.runResultWith_split_pure]
  generalize (identifyPropertyExpr program).run' 0 = prepared at hid ⊢
  cases ValidationFrame.admitReceived program with
  | error v => exact .inl ⟨v.toError, fun _ _ => rfl⟩
  | ok admitted =>
    cases admitted
    have hrun (x : Expr) (hx : ∀ n, BExpr n x) : PublicEntry (fun rec =>
        EvalRec.evalRunValue rec x { callStack := [preludeAlg] } [] >>= exportRunValue) :=
      .inr ⟨.evalRunValue x { callStack := [preludeAlg] } [], exportRunValue,
        ⟨fun h => ⟨AddressInvariant.entry_ctx_valid h, AddressInvariant.VEV.nil⟩,
          fun n => ⟨hx n, entry_ctx_bnd n⟩⟩,
        fun r s => by unfold exportRunValue requireCallRefFree; split <;> rfl, fun _ _ => rfl⟩
    simp only [PublicRunBridge.rootRun]
    cases prepared with
    | algorithmExpr a =>
      dsimp only
      split
      · exact hrun _ hid
      · exact missingRootInputs_entry _ rows (fun n => wireToCaller_bnd (entry_ctx_bnd n) (hid n))
    | _ => exact hrun _ hid

end WithAliases

theorem public_entry (program : Expr) (rows : RootRowInputs) :
    PublicEntry (fun rec => PublicRunBridge.runResultWith rec program rows) :=
  public_entry_of_prepared program rows fun n =>
    bExpr_of_minted (w := ⟨fun _ => [], n⟩) (identified_minted _ _ 0)

/-- **THE ADDRESS INVARIANT AT EVERY REQUEST OF EVERY PUBLIC RUN.** Every public program, with its actual
    root-row input facts, from the empty state: the wrapper refuses before its first request, or every request
    the run makes, at every fuel, is entered in a state satisfying E-5's `Inv` with arguments valid in its heap.
    In particular the caller's need tier of the request, and the need tier of every activation recorded so far,
    lie in the heap at that entry. No premise remains. -/
theorem public_entries_inv (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        Inv e.state ∧ CallPre e.call e.state.needs := by
  rcases public_entry program rows with ⟨err, he⟩ | ⟨root, k, ⟨hpre, _⟩, _, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  · exact .inr ⟨root, k, fun rec => he rec _,
      fun n => history_inv n root EvalState.empty AddressInvariant.empty_inv (hpre _)⟩

/-- **EVERY REACHED PROBING BINDER, GIVEN THE PER-BODY OBLIGATION.** Every public program, with its actual
    root-row input facts, from the empty state: under `bornContract.Body`, every request the run makes is entered
    in a reached state, so production's probe at every collection binder is fuel-stable for every insertion
    length. `bornContract.Body` is proved here for the calls of §§ 7 and 8, and on every call in
    `BornPassProduction.lean` (`BornPass.bornContract_body`), which states this theorem without the premise
    (`BornPass.public_probe_fuelStable`). -/
theorem public_binders_probeFuel (hbody : bornContract.Body) (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        Reached e.state ∧ EntryProbeFuel e := by
  rcases public_entry program rows with ⟨err, he⟩ | ⟨root, k, ⟨hpre, hbnd⟩, _, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  · refine .inr ⟨root, k, fun rec => he rec _, fun n e hm => ?_⟩
    have := history_reached hbody n root EvalState.empty ⟨reached_empty, hpre _, hbnd _⟩ e hm
    exact ⟨this.1, entryProbeFuel_of_born this.1.born⟩


section WithAliases
variable [AliasDomain]

/-! ## 10. The other direct allocations of a suspended expression

Besides `supplyNeed`, a suspended expression is allocated directly for a link's retained receiver
(`NeedLink.supplyReceiver`) and a plan's callee link (`NeedPlan.supplyCallee`). Each enclosing operation reads what
it suspends from data that is already valid and bounded: a stored cell's own suspension. A stage reads its callback
cell from a control of the binder's answer (`LazyList.callbackCell`) and allocates none. -/

/-- The triple at one entry state. -/
def BSoundAt {α : Type} (st : EvalState) (m : EvalM α) (Q : α → EvalState → Prop) : Prop :=
  Reached (m.runState st).2 ∧ Grows st (m.runState st).2 ∧ ∀ x, (m.runState st).1 = .ok x → Q x (m.runState st).2

theorem BSound.at {α : Type} {P : EvalState → Prop} {m : EvalM α} {Q : α → EvalState → Prop} (hm : BSound P m Q)
    {st : EvalState} (hs : Reached st) (ps : P st) : BSoundAt st m Q := hm st hs ps

theorem BSound.get_bind {β : Type} {P : EvalState → Prop} {f : EvalState → EvalM β} {R : β → EvalState → Prop}
    (h : ∀ st, Reached st → P st → BSoundAt st (f st) R) : BSound P (get >>= f) R := by
  intro s hs ps
  rw [HeapInsertionBinderExits.get_bind_run]
  exact h s hs ps

theorem BSound.throw {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop} (e : Error) :
    BSound P (throw e : EvalM α) Q :=
  fun s vs _ => ⟨vs, Grows.refl s, fun _ h => by cases h⟩

theorem BSound.throw_bind {α β : Type} {P : EvalState → Prop} {Q : β → EvalState → Prop} (e : Error)
    (f : α → EvalM β) : BSound P ((MonadExcept.throw e : EvalM α) >>= f) Q :=
  fun s vs _ => ⟨vs, Grows.refl s, fun _ h => by cases h⟩

theorem bsoundAt_throw {α : Type} {st : EvalState} (hs : Reached st) {Q : α → EvalState → Prop} (e : Error) :
    BSoundAt st (throw e : EvalM α) Q :=
  ⟨hs, Grows.refl st, fun _ h => by cases h⟩

theorem bsoundAt_pure {α : Type} {st : EvalState} (hs : Reached st) {Q : α → EvalState → Prop} (x : α)
    (h : Q x st) : BSoundAt st (pure x : EvalM α) Q :=
  ⟨hs, Grows.refl st, fun y hy => by cases hy; exact h⟩

/-- A same-size cell write that keeps the suspension, the published CALLABLE identity and the prepared supply,
    and whose result is valid in the heap, keeps the state reached. -/
theorem reached_modify {s : EvalState} (hs : Reached s) (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ c, s.needs[a]? = some c → (f c).suspension = c.suspension ∧ (f c).callable = c.callable ∧
      (f c).plan = c.plan ∧ AddressInvariant.CellV s.needs (f c)) :
    Reached { s with needs := s.needs.modify a f } := by
  refine ⟨AddressInvariant.inv_modify hs.inv a f (fun c hc => ⟨(hf c hc).1, (hf c hc).2.2.2⟩),
    fun b cell hcell => ?_, fun b cell hcell => ?_, hs.aliases⟩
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
        obtain ⟨h1, h2, h3, _⟩ := hf c0 hc
        have hst := hs.stored a c0 hc
        refine ⟨?_, ?_, ?_⟩
        · rw [h1]; exact hst.1
        · rw [h2]; exact hst.2.1
        · rw [h3]; exact hst.2.2
    · exact hs.stored b cell hcell

theorem modifyCell_bsound {P : EvalState → Prop} (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ s, AddressInvariant.Inv s → P s → ∀ c, s.needs[a]? = some c → (f c).suspension = c.suspension ∧
      (f c).callable = c.callable ∧ (f c).plan = c.plan ∧ AddressInvariant.CellV s.needs (f c)) :
    BSound P (modify fun s => { s with needs := s.needs.modify a f }) (fun _ _ => True) := by
  intro s hs ps
  rw [CallPlan.modify_run]
  exact ⟨reached_modify hs a f (hf s hs.inv ps), ⟨by simp [Array.size_modify], Nat.le_refl _⟩, fun _ _ => trivial⟩

/-- The receiver of a link edge is a part of the edge. -/
theorem linkEdge_bnd {n : Nat} {source receiver fallback : Expr} (h : linkEdge? source = some (receiver, fallback))
    (hb : BExpr n source) : BExpr n receiver ∧ BExpr n fallback := by
  unfold linkEdge? at h
  split at h
  · split at h
    · cases h
      exact ⟨hb.1, hb.2.1⟩
    · cases h
  · cases h

/-- **A LINK'S RECEIVER** (`NeedLink.supplyReceiver`): the retained invocation receiver is one fresh suspended
    expression over the link's own edge, every other receiver is supplied by `supplyNeed`. -/
theorem supplyReceiver_bsound {P : EvalState → Prop} {role : NeedInvocationRole} {source receiver : Expr}
    {caller : EvalCtx} {values : ValEnv}
    (hreq : ∀ s, P s → (ValidCtx s.needs caller ∧ AddressInvariant.VEV s.needs values) ∧
      BExpr s.lexicalActivations.size source ∧ BExpr s.lexicalActivations.size receiver ∧
      BCtx s.lexicalActivations.size caller) :
    BSound P (NeedLink.supplyReceiver role source receiver caller values) (fun a s => a < s.needs.size) := by
  unfold NeedLink.supplyReceiver
  split
  · exact allocateAs_bsound (fun s ps => ⟨(hreq s ps).1, (hreq s ps).2.1, (hreq s ps).2.2.2⟩)
  · exact supply_bsound (fun s ps => ⟨(hreq s ps).1, (hreq s ps).2.2.1, (hreq s ps).2.2.2⟩)

/-- **THE RECEIVER CELL OF A LINK** (`NeedLink.receiverCell`), from EVERY reached state: the link's stored
    suspension is valid in the heap (E-5's `Inv`) and bounded (`Reached.stored`), and its receiver is a part of
    its edge, so the receiver cell it establishes is born at its push. No premise on the link. -/
theorem receiverCell_bsound {P : EvalState → Prop} (a : Nat) :
    BSound P (NeedLink.receiverCell a) (fun r s => r < s.needs.size) := by
  unfold NeedLink.receiverCell
  refine BSound.get_bind (fun st hst _ => ?_)
  split
  · rename_i cell hc
    split
    · rename_i r hr
      exact bsoundAt_pure hst r ((hst.inv.cells a cell hc).receiver r hr)
    · split
      · rename_i source caller values hsusp
        split
        · rename_i receiver fb hl
          have hv := (hst.inv.cells a cell hc).susp
          have hb := (hst.stored a cell hc).1
          rw [hsusp] at hv hb
          have hrb := linkEdge_bnd hl hb.1
          have hP : GMono (fun u : EvalState => (ValidCtx u.needs caller ∧ AddressInvariant.VEV u.needs values) ∧
              BExpr u.lexicalActivations.size source ∧ BExpr u.lexicalActivations.size receiver ∧
              BCtx u.lexicalActivations.size caller) :=
            fun _ _ g v => ⟨⟨HeapAddressValidity.ValidCtx.mono g.1 v.1.1, AddressInvariant.VEV.mono g.1 v.1.2⟩,
              BExpr.mono g.2 v.2.1, BExpr.mono g.2 v.2.2.1, BCtx.mono g.2 v.2.2.2⟩
          refine (BSound.bind (supplyReceiver_bsound (role := cell.invocation) (fun _ ps => ps)) hP
            (fun r => ?_)).at hst ⟨hv, hb.1, hrb.1, hb.2⟩
          refine BSound.bind (modifyCell_bsound a (fun cell => { cell with receiver := some r })
            (fun s vs ps c hc' => ⟨rfl, rfl, rfl,
              ⟨(vs.cells a c hc').susp, (vs.cells a c hc').state, (vs.cells a c hc').plan,
                (vs.cells a c hc').callee, AddressInvariant.OptAddr.mk ps.2⟩⟩))
            (hP.and (fun _ _ g v => Nat.lt_of_lt_of_le v g.1)) (fun _ => ?_)
          exact BSound.pure r (fun s ps => ps.1.2)
        · exact bsoundAt_throw hst _
      · exact bsoundAt_throw hst _
  · exact bsoundAt_throw hst _

/-- The activation bound of a written invocation's shape: its callee, arguments and caller, and the receiver and
    fallback of a dot form. -/
def shapeBnd (n : Nat) (shape : NeedPlan.CallShape) : Prop :=
  BExpr n shape.callee ∧ (∀ e ∈ shape.args, BExpr n e) ∧ BCtx n shape.caller ∧
    match shape.form with
    | .call => True
    | .dot receiver _ fallback => BExpr n receiver ∧ BExpr n fallback

theorem shapeBnd_mono {n n' : Nat} (h : n ≤ n') {shape : NeedPlan.CallShape} (hb : shapeBnd n shape) :
    shapeBnd n' shape := by
  refine ⟨BExpr.mono h hb.1, fun e he => BExpr.mono h (hb.2.1 e he), BCtx.mono h hb.2.2.1, ?_⟩
  have := hb.2.2.2
  split
  · trivial
  · rename_i hf
    rw [hf] at this
    exact ⟨BExpr.mono h this.1, BExpr.mono h this.2⟩

theorem bExprs_mem {n : Nat} : ∀ {xs : List Expr}, BExprs n xs → ∀ e ∈ xs, BExpr n e
  | [], _, _, h => nomatch h
  | x :: xs, hx, e, h => by
    rcases List.mem_cons.mp h with rfl | he
    · exact hx.1
    · exact bExprs_mem hx.2 e he

/-- The shape of a stored written invocation is bounded with its source and caller, and captures them. -/
theorem callShape_bnd {n : Nat} {source : Expr} {caller : EvalCtx} {values : ValEnv} {shape : NeedPlan.CallShape}
    (h : NeedPlan.callShape? source caller values = some shape) (hs : BExpr n source) (hc : BCtx n caller) :
    shapeBnd n shape ∧ shape.caller = caller ∧ shape.values = values := by
  unfold NeedPlan.callShape? at h
  split at h
  · split at h
    · cases h
      exact ⟨⟨hs.1, bExprs_mem hs.2, hc, trivial⟩, rfl, rfl⟩
    · cases h
      exact ⟨⟨hs.1, bExprs_mem hs.2, hc, trivial⟩, rfl, rfl⟩
    · cases h
      exact ⟨⟨hs.1, bExprs_mem hs.2, hc, trivial⟩, rfl, rfl⟩
    · cases h
  · cases h
    exact ⟨⟨⟨hs.1, hs.2.1, trivial⟩, bExprs_mem hs.2.2, hc, hs.1, hs.2.1⟩, rfl, rfl⟩
  · cases h

/-- The shape a route invokes is bounded with the written one: an extension calls the fallback over the receiver. -/
theorem effective_bnd {n : Nat} {shape : NeedPlan.CallShape} (hb : shapeBnd n shape) (r : PlanRoute) :
    shapeBnd n (NeedPlan.effective shape r) ∧ (NeedPlan.effective shape r).caller = shape.caller ∧
      (NeedPlan.effective shape r).values = shape.values := by
  cases r with
  | «extension» =>
    obtain ⟨callee, args, caller, values, form⟩ := shape
    cases form with
    | call => exact ⟨hb, rfl, rfl⟩
    | dot receiver name fallback =>
      refine ⟨⟨hb.2.2.2.2, fun e he => ?_, hb.2.2.1, hb.2.2.2⟩, rfl, rfl⟩
      simp only [NeedPlan.effective, prepareLexicalDotCallArgs, Option.getD_some, List.cons_append, List.nil_append,
        List.mem_cons] at he
      rcases he with rfl | he
      · exact hb.2.2.2.1
      · exact hb.2.1 e he
  | call => exact ⟨hb, rfl, rfl⟩
  | algorithm => exact ⟨hb, rfl, rfl⟩
  | intrinsic => exact ⟨hb, rfl, rfl⟩

/-- The route classifier under the combined contract: from a valid and bounded shape. -/
def ClassifyB (classify : NeedPlan.CallShape → EvalM PlanRoute) : Prop :=
  ∀ shape, BSound (fun s => (ValidCtx s.needs shape.caller ∧ AddressInvariant.VEV s.needs shape.values) ∧
    shapeBnd s.lexicalActivations.size shape) (classify shape) (fun _ _ => True)

/-- A valid and bounded shape, as a fact that survives growth. -/
theorem gmono_shape (shape : NeedPlan.CallShape) :
    GMono (fun s => (ValidCtx s.needs shape.caller ∧ AddressInvariant.VEV s.needs shape.values) ∧
      shapeBnd s.lexicalActivations.size shape) :=
  fun _ _ g v => ⟨⟨HeapAddressValidity.ValidCtx.mono g.1 v.1.1, AddressInvariant.VEV.mono g.1 v.1.2⟩,
    shapeBnd_mono g.2 v.2⟩

/-- A cell write that changes neither the suspension, the published identity, the prepared supply nor any address
    but a route keeps the state reached. -/
theorem setRoute_bsound {P : EvalState → Prop} (a : Nat) (r : PlanRoute) :
    BSound P (NeedPlan.setRoute a r) (fun _ _ => True) :=
  modifyCell_bsound a (fun cell => { cell with route := some r })
    (fun _ vs _ c hc => ⟨rfl, rfl, rfl, ⟨(vs.cells a c hc).susp, (vs.cells a c hc).state, (vs.cells a c hc).plan,
      (vs.cells a c hc).callee, (vs.cells a c hc).receiver⟩⟩)

/-- The plan's route: the record, or one classification. -/
theorem routeOf_bsound {classify : NeedPlan.CallShape → EvalM PlanRoute} (hc : ClassifyB classify) (a : Nat)
    (shape : NeedPlan.CallShape) :
    BSound (fun s => (ValidCtx s.needs shape.caller ∧ AddressInvariant.VEV s.needs shape.values) ∧
      shapeBnd s.lexicalActivations.size shape) (NeedPlan.routeOf classify a shape) (fun _ _ => True) := by
  unfold NeedPlan.routeOf
  refine BSound.get_bind (fun st hst ps => ?_)
  split
  · split
    · exact bsoundAt_pure hst _ trivial
    · refine (BSound.bind (hc shape) (gmono_shape shape) (fun r => ?_)).at hst ps
      refine BSound.get_bind (fun st' hst' _ => ?_)
      split
      · exact bsoundAt_pure hst' _ trivial
      · exact (BSound.bind (P := fun _ => True) (setRoute_bsound a r) (fun _ _ _ h => h)
          (fun _ => BSound.pure r (fun _ _ => trivial))).at hst' trivial
  · exact bsoundAt_throw hst _

/-- **A PLAN'S CALLEE** (`NeedPlan.supplyCallee`): the `.Algorithm` route's link is one fresh suspended expression
    in the plan's captured caller, every other callee is supplied by `supplyNeed`. -/
theorem supplyCallee_bsound {P : EvalState → Prop} {eff : NeedPlan.CallShape} {r : PlanRoute}
    (hreq : ∀ s, P s → (ValidCtx s.needs eff.caller ∧ AddressInvariant.VEV s.needs eff.values) ∧
      shapeBnd s.lexicalActivations.size eff) :
    BSound P (NeedPlan.supplyCallee eff r) (fun a s => a < s.needs.size) := by
  unfold NeedPlan.supplyCallee
  split
  · exact allocateAs_bsound (fun s ps => ⟨(hreq s ps).1, (hreq s ps).2.1, (hreq s ps).2.2.2.1⟩)
  · exact supply_bsound (fun s ps => ⟨(hreq s ps).1, (hreq s ps).2.1, (hreq s ps).2.2.2.1⟩)

/-- **THE CALLEE CELL OF A PLAN** (`NeedPlan.calleeCell`), from EVERY reached state and for every route classifier
    that keeps the combined contract: the plan's stored suspension is valid in the heap and bounded, and the shape
    its route invokes is built from it, so the callee cell it establishes is born at its push. -/
theorem calleeCell_bsound {P : EvalState → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    (hc : ClassifyB classify) (a : Nat) :
    BSound P (NeedPlan.calleeCell classify a) (fun c s => c < s.needs.size) := by
  unfold NeedPlan.calleeCell
  refine BSound.get_bind (fun st hst _ => ?_)
  split
  · rename_i cell hcell
    split
    · rename_i c hcal
      exact bsoundAt_pure hst c ((hst.inv.cells a cell hcell).callee c hcal)
    · split
      · exact bsoundAt_throw hst _
      · rename_i shape hshape
        have hfacts : (ValidCtx st.needs shape.caller ∧ AddressInvariant.VEV st.needs shape.values) ∧
            shapeBnd st.lexicalActivations.size shape := by
          have hv := (hst.inv.cells a cell hcell).susp
          have hb := (hst.stored a cell hcell).1
          unfold NeedPlan.ofSuspension? at hshape
          split at hshape
          · rename_i source caller values hsusp
            rw [hsusp] at hv hb
            obtain ⟨hsb, hcal, hval⟩ := callShape_bnd hshape hb.1 hb.2
            rw [hcal, hval]
            exact ⟨hv, hsb⟩
          · cases hshape
        refine (BSound.bind (routeOf_bsound hc a shape) (gmono_shape shape) (fun r => ?_)).at hst hfacts
        have hP := (gmono_shape shape).and (fun _ _ (_ : Grows _ _) (h : True) => h)
        dsimp only
        split
        · exact BSound.throw_bind _ _
        · refine BSound.bind (supplyCallee_bsound (eff := NeedPlan.effective shape r) (r := r)
            (fun s ps => by
              obtain ⟨hb', hcal, hval⟩ := effective_bnd ps.1.2 r
              rw [hcal, hval]
              exact ⟨ps.1.1, hb'⟩)) hP (fun c => ?_)
          refine BSound.bind (modifyCell_bsound a (fun cell => { cell with callee := some c })
            (fun s vs ps c' hc' => ⟨rfl, rfl, rfl,
              ⟨(vs.cells a c' hc').susp, (vs.cells a c' hc').state, (vs.cells a c' hc').plan,
                AddressInvariant.OptAddr.mk ps.2, (vs.cells a c' hc').receiver⟩⟩))
            (hP.and (fun _ _ g v => Nat.lt_of_lt_of_le v g.1)) (fun _ => ?_)
          exact BSound.pure c (fun s ps => ps.1.2)
  · exact bsoundAt_throw hst _

/-! ### The production route classifier -/

/-- **THE EVALUATOR'S ROUTE CLASSIFIER KEEPS THE COMBINED CONTRACT** whenever its recursive answer does: it asks
    for the receiver of a link edge or of a dot form, each a part of the shape, in the shape's caller. -/
theorem classifyB_rec {rec : EvalRec} (hrec : bornContract.Rec rec) : ClassifyB rec.planRoute.classify := by
  intro shape
  show BSound _ (classifyPlanRouteWith rec.resolveDotReceiver? rec.algorithmIntrinsicRoute shape) _
  unfold classifyPlanRouteWith
  have hP := gmono_shape shape
  split
  · split
    · rename_i receiver fb hl
      refine BSound.bind (BSound.call hrec (.algorithmIntrinsicRoute receiver shape.caller)
        (fun s ps => ⟨ps.1.1, (linkEdge_bnd hl ps.2.1).1, ps.2.2.2.1⟩)) hP (fun route => ?_)
      split <;> exact BSound.pure _ (fun _ _ => trivial)
    · exact BSound.pure _ (fun _ _ => trivial)
  · rename_i receiver name fb hform
    refine BSound.bind (BSound.call hrec (.resolveDotReceiver? receiver shape.caller)
      (fun s ps => ⟨ps.1.1, by
        have := ps.2.2.2.2
        rw [hform] at this
        exact this.1, ps.2.2.2.1⟩)) hP (fun resolved => ?_)
    split
    · exact BSound.throw _
    · exact BSound.pure _ (fun _ _ => trivial)
    · exact BSound.pure _ (fun _ _ => trivial)

/-- The callee cell of a plan under the evaluator's own classifier. -/
theorem calleeCell_rec {rec : EvalRec} (hrec : bornContract.Rec rec) {P : EvalState → Prop} (a : Nat) :
    BSound P (NeedPlan.calleeCell rec.planRoute.classify a) (fun c s => c < s.needs.size) :=
  calleeCell_bsound (classifyB_rec hrec) a

/-- A metadata-checked control read runs its projector on a control of the list, or fails before it. -/
theorem expectSuffixArgAt_bsound {α : Type} {P : EvalState → Prop} {Q : α → EvalState → Prop} (b : Builtin)
    (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg)
    (index : Nat) (kind : SequenceBuiltinSuffixArgKind)
    (projector : SequenceBuiltinSuffixArgDescriptor → PreparedSequenceBuiltinSuffixArg → EvalM α)
    (hproj : ∀ d x, x ∈ args → BSound P (projector d x) Q) :
    BSound P (expectPreparedSequenceBuiltinSuffixArgAt b descriptors args index kind projector) Q := by
  unfold expectPreparedSequenceBuiltinSuffixArgAt
  split
  · exact BSound.error _
  · split
    · rename_i ha
      split
      · exact hproj _ _ (List.mem_of_mem_drop (by rw [ha]; exact List.mem_cons_self))
      · exact BSound.error _
    · exact BSound.error _

/-- **A STAGE'S CALLBACK CELL** (`LazyList.callbackCell`): the supplied callback's original cell. From controls valid
    in the heap and bounded by the recorded activations: what the binder's answer satisfies (`CallPost`,
    `CallPostB`). -/
theorem callbackCell_bsound {P : EvalState → Prop} (b : Builtin)
    (descriptors : List SequenceBuiltinSuffixArgDescriptor) (controls : List PreparedSequenceBuiltinSuffixArg)
    (index : Nat)
    (hreq : ∀ s, P s → AddressInvariant.SuffixLV s.needs controls ∧ bnd s.lexicalActivations.size controls) :
    BSound P (LazyList.callbackCell b descriptors controls index) (fun a s => a < s.needs.size) := by
  unfold LazyList.callbackCell
  refine expectSuffixArgAt_bsound _ _ _ _ _ _ (fun d x hx => ?_)
  cases x with
  | needAlgorithm address => exact BSound.pure _ (fun s ps => (hreq s ps).1 _ hx)
  | value _ => exact BSound.error _
  | wholeNumber _ => exact BSound.error _
  | deferred _ => exact BSound.error _

/-- The stage adapter: every control list reads its callback cell through the metadata check. -/
theorem stageCallback_bsound {P : EvalState → Prop} (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg)
    (hreq : ∀ s, P s → AddressInvariant.SuffixLV s.needs controls ∧ bnd s.lexicalActivations.size controls) :
    BSound P (LazyList.stageCallback b metadata controls) (fun a s => a < s.needs.size) := by
  intro s hs hp
  obtain ⟨o, ho⟩ := StageControlCheck.check_stateless b metadata controls
  rw [LazyList.stageCallback, EvalM.bind_runState, ho]
  cases o with
  | error _ => exact ⟨hs, Grows.refl s, fun _ h => by cases h⟩
  | ok _ => exact callbackCell_bsound b _ _ 0 hreq s hs hp
  | incomplete => exact ⟨hs, Grows.refl s, fun _ h => by cases h⟩

/-! ### The binding cell of a runtime-target alias -/

/-- **BODY ENTRY KEEPS THE BOUND**: the head it pushes is the entered algorithm, and the level it installs names
    the activation it has just recorded, which is below the new count. -/
theorem enter_bnd {a : Algorithm} {ctx : EvalCtx} {env : ValEnv} {s u : EvalState} {c : EvalCtx}
    (ha : BAlg s.lexicalActivations.size a) (hc : BCtx s.lexicalActivations.size ctx)
    (hrun : (enterAlgorithmBody a ctx env).runState s = (.ok c, u)) : BCtx u.lexicalActivations.size c := by
  unfold enterAlgorithmBody at hrun
  split at hrun
  · cases hrun
    exact push_bnd ha hc
  · have hrec := OwnerContextStability.recordParameterActivation_run a.params
        { ctx with bindingContext := bodyBindingContext a ctx s } env s
    simp only [EvalM.bind_runState, EvaluatorCacheLaws.get_runState, hrec] at hrun
    cases hrun
    have hle : s.lexicalActivations.size ≤ s.lexicalActivations.size + 1 := Nat.le_succ _
    show BCtx (s.lexicalActivations.push _).size _
    rw [Array.size_push]
    refine ⟨(push_bnd (BAlg.mono hle ha) (BCtx.mono hle hc)).1, ?_⟩
    show BScope _ (a.asScopeCtx.withActivation s.lexicalActivations.size)
    have hs := asScopeCtx_bnd (BAlg.mono hle ha)
    unfold Algorithm.asScopeCtx at hs ⊢
    simp only [ScopeCtx.withActivation]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun k hk => ?_⟩
    cases hk
    exact Nat.lt_succ_self _

/-- The entry of a binding cell's row returns a context bounded by the activations it leaves: the entry of an
    exported calculation records none and changes only the need tier and the binding context, which no bound
    reads. -/
theorem enterAliasCellRow_bnd {wired : Algorithm} {ctx : EvalCtx} {state s u : EvalState} {c : EvalCtx}
    (ha : BAlg s.lexicalActivations.size wired) (hc : BCtx s.lexicalActivations.size ctx)
    (hrun : (enterAliasCellRow wired ctx state).runState s = (.ok c, u)) : BCtx u.lexicalActivations.size c := by
  unfold enterAliasCellRow at hrun
  split at hrun
  · exact enter_bnd ha (by exact hc) hrun
  split at hrun
  · let rowCtx : EvalCtx := { ctx with needEnv := [], bindingContext := s.nextBindingContext }
    let rowState : EvalState := { s with nextBindingContext := s.nextBindingContext + 1 }
    have hrow : (ctx.enterExportedCalculation).runState s = (.ok rowCtx, rowState) := rfl
    have hcrow : BCtx rowState.lexicalActivations.size rowCtx := hc
    rw [EvalM.bind_runState, hrow] at hrun
    dsimp only at hrun
    split at hrun
    · exact enter_bnd (s := rowState) ha hcrow hrun
    · unfold enterPropertyOwnerBody at hrun
      rw [EvalM.bind_runState] at hrun
      split at hrun
      · rename_i entered t he
        cases hrun
        have hb := enter_bnd (s := rowState) ha (by exact hcrow) he
        exact hb
      · cases hrun
      · cases hrun
  · exact enter_bnd ha hc hrun

/-- **THE BINDING CELL OF A RUNTIME-TARGET ALIAS** (`aliasBindingCell`): a parameter row is supplied in the using
    context under the alias, a recorded cell is read, and a first use enters the alias's body and suspends the row
    in the entered context. From a using context valid in the heap and an alias, row and context bounded by the
    recorded activations, the state stays reached. Any new activation holds part of the using context's
    need tier. Only a non-parameter miss inserts a key. Its declaration and kind must belong to the same
    domain as the old rows, independently of the scope and context used for this lookup. -/
theorem aliasBindingCell_allowed {P : EvalState → Prop} {wired : Algorithm} {target : Expr} {ctx : EvalCtx}
    (hreq : ∀ s, P s → ValidCtx s.needs ctx ∧ BAlg s.lexicalActivations.size wired ∧
      BExpr s.lexicalActivations.size target ∧ BCtx s.lexicalActivations.size ctx)
    (allowed : ∀ s, P s → AliasDomain.allows wired.declarationId (!wired.isForwardingCarrier)) :
    BSound P (aliasBindingCell wired target ctx) (fun a s => a < s.needs.size) := by
  by_cases hp : ∃ n, target = .param n
  · obtain ⟨n, rfl⟩ := hp
    exact supply_bsound (source := .param n) (caller := ctx.push wired) (values := [])
      (fun s ps => ⟨⟨(hreq s ps).1, AddressInvariant.VEV.nil⟩, trivial,
        push_bnd (hreq s ps).2.1 (hreq s ps).2.2.2⟩)
  · have hnp : ∀ n, target ≠ .param n := fun n h => hp ⟨n, h⟩
    intro s hs ps
    obtain ⟨hv, ha, ht, hc⟩ := hreq s ps
    have hspec := AddressInvariant.aliasBindingCell_spec (P := fun h => ValidCtx h ctx) (wired := wired)
      (target := target) (fun _ h => h) (AddressInvariant.hmono_ctx ctx) s hs.inv hv
    cases hl : lookupAliasCell (aliasBindingCellKey wired ctx s) s.aliasCells with
    | some addr =>
      rw [RuntimeAliasLaws.aliasBindingCell_recorded _ _ _ _ _ hnp hl] at hspec ⊢
      exact ⟨hs, Grows.refl s, hspec.2.2⟩
    | none =>
      obtain ⟨c, u, he, hneeds, hcells, hprefix, hrun⟩ := RuntimeAliasLaws.aliasBindingCell_establishes _ _ _ _ hnp hl
      rw [hrun] at hspec ⊢
      have henter := AddressInvariant.enterAliasCellRow_spec (P := fun h => ValidCtx h ctx) (wired := wired)
        (state := s) (fun _ h => h) (AddressInvariant.hmono_ctx ctx) s hs.inv hv
      rw [he] at henter
      have hbc : BCtx u.lexicalActivations.size c := enterAliasCellRow_bnd ha hc he
      have hle : s.lexicalActivations.size ≤ u.lexicalActivations.size := hprefix.size_le
      have hu : CellsBorn u := fun a cell h =>
        BornSusp.mono hprefix (hs.born a cell (by rw [← hneeds]; exact h))
      have hborn : BornSusp u.lexicalActivations u.needs.size
          (.expression target c []) :=
        bornSusp_fresh (henter.2.2 c rfl) (fun i act h => (henter.1.activations i act h).1) (BExpr.mono hle ht) hbc
      refine ⟨⟨hspec.1, fun a cell h => cellsBorn_push
          (c := { suspension := .expression target c [] }) hu hborn a cell h,
        fun a cell h => ?_, ?_⟩, ⟨?_, hle⟩, hspec.2.2⟩
      · change (u.needs.push _)[a]? = some cell at h
        rw [Array.getElem?_push] at h
        split at h
        · cases h
          exact ⟨⟨BExpr.mono hle ht, hbc⟩, trivial, trivial⟩
        · exact Bnd.mono hle cell (hs.stored a cell (by rw [← hneeds]; exact h))
      · intro row hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact allowed s ps
        · exact hs.aliases row (hcells ▸ hr)
      · show s.needs.size ≤ (u.needs.push _).size
        rw [Array.size_push, hneeds]
        exact Nat.le_succ _

end WithAliases

/-- Without a restriction the binding-cell lemma applies even to a synthetic non-alias. -/
theorem aliasBindingCell_bsound {P : EvalState → Prop} {wired : Algorithm} {target : Expr} {ctx : EvalCtx}
    (hreq : ∀ s, P s → ValidCtx s.needs ctx ∧ BAlg s.lexicalActivations.size wired ∧
      BExpr s.lexicalActivations.size target ∧ BCtx s.lexicalActivations.size ctx) :
    BSound P (aliasBindingCell wired target ctx) (fun a s => a < s.needs.size) :=
  aliasBindingCell_allowed hreq (fun _ _ => trivial)

section WithAliases
variable [AliasDomain]

/-! ## 11. A list literal's deferred elements -/

/-- The elements of a list literal: a spread or a constant is formed by the evaluator, and every other element
    is ONE deferred position supplied by `supplyNeed` in the literal's own context. -/
theorem listCollect_bsound {rec : EvalRec} (hrec : bornContract.Rec rec) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (elements : List Expr) (acc : List Result) {P : EvalState → Prop}, GMono P →
      (∀ s, P s → (ValidCtx s.needs ctx ∧ AddressInvariant.VEV s.needs env) ∧
        (∀ e ∈ elements, BExpr s.lexicalActivations.size e) ∧ BCtx s.lexicalActivations.size ctx ∧
        AddressInvariant.RLV s.needs acc) →
      BSound P (EvalBody.evalListLiteralCounted.collect rec ctx env elements acc)
        (fun items s => AddressInvariant.RLV s.needs items)
  | [], acc, P, _, hreq => by
    unfold EvalBody.evalListLiteralCounted.collect
    exact BSound.pure _ (fun s ps => AddressInvariant.RLV.reverse (hreq s ps).2.2.2)
  | e :: rest, acc, P, hp, hreq => by
    have hformed : BSound P (rec.evalExplicitSequenceValueExprSlots e ctx env >>= fun values =>
        EvalBody.evalListLiteralCounted.collect rec ctx env rest (values.reverse ++ acc))
        (fun items s => AddressInvariant.RLV s.needs items) := by
      refine BSound.bind (BSound.call hrec (.evalExplicitSequenceValueExprSlots e ctx env)
        (fun s ps => ⟨(hreq s ps).1, (hreq s ps).2.1 e List.mem_cons_self, (hreq s ps).2.2.1⟩)) hp (fun values => ?_)
      exact listCollect_bsound hrec ctx env rest _
        (hp.and (fun _ _ g v => ⟨AddressInvariant.RLV.mono g.1 v.1, v.2⟩))
        (fun s ps => ⟨(hreq s ps.1).1, fun e' he' => (hreq s ps.1).2.1 e' (List.mem_cons_of_mem _ he'),
          (hreq s ps.1).2.2.1, AddressInvariant.RLV.append (AddressInvariant.RLV.reverse ps.2.1)
            (hreq s ps.1).2.2.2⟩)
    have hdeferred : BSound P (supplyNeed e ctx env >>= fun cell =>
        EvalBody.evalListLiteralCounted.collect rec ctx env rest (Result.deferred cell :: acc))
        (fun items s => AddressInvariant.RLV s.needs items) := by
      refine BSound.bind (supply_bsound (fun s ps => ⟨(hreq s ps).1, (hreq s ps).2.1 e List.mem_cons_self,
        (hreq s ps).2.2.1⟩)) hp (fun cell => ?_)
      exact listCollect_bsound hrec ctx env rest _
        (hp.and (fun _ _ g v => Nat.lt_of_lt_of_le v g.1))
        (fun s ps => ⟨(hreq s ps.1).1, fun e' he' => (hreq s ps.1).2.1 e' (List.mem_cons_of_mem _ he'),
          (hreq s ps.1).2.2.1, AddressInvariant.RLV.cons (AddressInvariant.RV.deferred ps.2)
            (hreq s ps.1).2.2.2⟩)
    unfold EvalBody.evalListLiteralCounted.collect
    split <;> first | exact hformed | exact hdeferred

/-- **A LIST LITERAL KEEPS THE COMBINED CONTRACT**: every deferred element's cell is born at its push. -/
theorem evalListLiteralCounted_keeps : bornContract.BodyAt (fun c =>
    ∃ elements ctx env, c = .evalListLiteralCounted elements ctx env) := by
  rintro rec hrec c s ⟨elements, ctx, env, rfl⟩ hpre
  refine bornContract_of_bsound ?_ s hpre
  have hP := gmono_pre (.evalListLiteralCounted elements ctx env)
  show BSound _ (EvalBody.evalListLiteralCounted.collect rec ctx env elements [] >>= fun items =>
    pure (Result.listValue items, 1)) _
  refine BSound.bind (listCollect_bsound hrec ctx env elements [] hP
    (fun s ps => ⟨ps.1, ps.2.1, ps.2.2, AddressInvariant.RLV.nil⟩)) hP (fun items => ?_)
  exact BSound.pure _ (fun s ps => ⟨AddressInvariant.RV.list ps.2, trivial, trivial⟩)

/-! ## 12. The two requests the public wrapper can issue -/

/-- Root materialization allocates two Ready cells and an application with no written source.
    All three cells are born before the demand, including when that demand returns an ordinary error. -/
private theorem rootMaterialize_bsound {rec : EvalRec} (hrec : bornContract.Rec rec) (v : Result) :
    BSound (fun s => AddressInvariant.RV s.needs v) (materializeVia rec.demandNeedRecursive v)
      (fun r s => AddressInvariant.RV s.needs r) := by
  have mono : GMono (fun s => AddressInvariant.RV s.needs v) := fun _ _ g => AddressInvariant.RV.mono g.1
  unfold materializeVia
  split
  · refine BSound.bind (ready_bsound (fun _ hv => hv)) mono (fun source => ?_)
    have hs : GMono (fun s => AddressInvariant.RV s.needs v ∧ source < s.needs.size) :=
      mono.and (fun _ _ g h => Nat.lt_of_lt_of_le h g.1)
    refine BSound.bind (ready_bsound (fun _ _ => AddressInvariant.RV.list (fun _ h => nomatch h))) hs (fun path => ?_)
    have hp := hs.and (fun _ _ (g : Grows _ _) (h : path < _) => Nat.lt_of_lt_of_le h g.1)
    refine BSound.bind (allocateAs_bsound (role := .supplied) (susp := .applied (.builtin .materializedBuiltin)
      [(source, none), (path, none)] EvalCtx.empty [] "materialized value") (fun s ps => ?_)) hp (fun cell => ?_)
    · refine ⟨⟨AddressInvariant.ValidSourced.pair ps.1.2 (AddressInvariant.ValidSourced.pair ps.2 (fun _ h => nomatch h)),
        (fun _ h => nomatch h), AddressInvariant.VEV.nil⟩, trivial, ?_, ?_⟩
      · intro p h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨trivial, fun _ e => nomatch e⟩
        · cases List.mem_singleton.mp h
          exact ⟨trivial, fun _ e => nomatch e⟩
      · exact ⟨(fun _ h => nomatch h), trivial⟩
    · refine BSound.bind (BSound.call hrec (.demandNeedRecursive cell) (fun _ _ => ⟨trivial, trivial⟩))
        (hp.and (fun _ _ g h => Nat.lt_of_lt_of_le h g.1)) (fun pair => ?_)
      exact BSound.pure pair.1 (fun _ ps => ps.2.1)
  · exact BSound.pure v (fun _ h => h)

/-- The ungated root reads its output and materializes it. Both the first recursive request and
    the later demand of a lazy result receive the combined contract. -/
theorem evalRunValue_keeps : bornContract.BodyAt (fun c => ∃ e ctx env, c = .evalRunValue e ctx env) := by
  rintro rec hrec c s ⟨e, ctx, env, rfl⟩ hpre
  refine bornContract_of_bsound ?_ s hpre
  let P := fun st : EvalState => CallPre (.evalRunValue e ctx env) st.needs ∧
    CallPreB st.lexicalActivations.size (.evalRunValue e ctx env)
  have hp : GMono P := gmono_pre _
  have head : BSound P (match e with
      | .algorithmExpr a => rec.evalProgramOutput (wireToCaller ctx a) ctx env
      | _ => rec.eval e ctx env) (fun v st => AddressInvariant.RV st.needs v) := by
    have value : BSound P (rec.eval e ctx env) (fun v st => AddressInvariant.RV st.needs v) :=
      BSound.bind (BSound.call hrec (.evalCounted e ctx env) (fun _ ps => ps)) hp
        (fun pair => BSound.pure pair.1 (fun _ ps => ps.2.1))
    cases e <;> first | exact value | skip
    rename_i a
    exact BSound.bind (BSound.call hrec (.evalZeroArgumentDemandOutputCounted (wireToCaller ctx a) ctx env)
      (fun _ ps => ⟨ps.1, wireToCaller_bnd ps.2.2 ps.2.1, ps.2.2⟩))
      hp (fun pair => BSound.pure pair.1 (fun _ ps => ps.2.1))
  simp only [evalStep, EvalBody.evalRunValue]
  have tail (v : Result) : BSound (fun st => P st ∧ AddressInvariant.RV st.needs v)
      (materializeVia rec.demandNeedRecursive v) (fun x st => AddressInvariant.RV st.needs x ∧ True) :=
    ((rootMaterialize_bsound hrec v).weaken (fun _ ps => ps.2)).post (fun _ _ hv => ⟨hv, trivial⟩)
  cases e <;> exact BSound.bind head hp tail

/-- The other public root request projects the counted result of its prepared-output request. -/
theorem evalAlgOutputCountedCore_keeps : bornContract.BodyAt (fun c => ∃ a ctx env, c = .evalAlgOutputCountedCore a ctx env) := by
  rintro rec hrec c s ⟨a, ctx, env, rfl⟩ hpre
  refine bornContract_of_bsound ?_ s hpre
  exact BSound.bind (BSound.call hrec (.evalAlgOutputPreparedCore a ctx env) (fun _ ps => ps))
    (gmono_pre (.evalAlgOutputCountedCore a ctx env)) (fun out =>
      BSound.pure out.counted (fun _ ps => ⟨ps.2.1.1, trivial, trivial⟩))

/-- The calls whose bodies keep the combined contract here. -/
def Proven (c : EvalCall) : Prop :=
  (∃ callee args ctx env name origin, c = .evalResolvedCallCounted callee args ctx env name origin) ∨
  (∃ callee args ctx env, c = .evalUserCallCounted callee args ctx env) ∨
  (∃ callee args ctx env name, c = .evalConditionalCallCounted callee args ctx env name) ∨
  (∃ origin b cells ctx env name, c = .evalSuppliedCallCounted origin (.builtin b) cells ctx env name) ∨
  (∃ origin parent opens props target id reference cells ctx env name,
    c = .evalSuppliedCallCounted origin (.alias parent opens props target id reference) cells ctx env name) ∨
  (∃ b metadata args ctx env, sequenceBuiltinMetadata? b = some metadata ∧ c = .applyBuiltinCounted b args ctx env) ∨
  (∃ elements ctx env, c = .evalListLiteralCounted elements ctx env) ∨
  (∃ e ctx env, c = .evalRunValue e ctx env) ∨
  (∃ a ctx env, c = .evalAlgOutputCountedCore a ctx env)

/-- **THE PER-BODY OBLIGATION, WHERE IT IS PROVED.** -/
theorem proven_keeps : bornContract.BodyAt Proven := by
  intro rec hrec c s hc hpre
  rcases hc with h | h | h | h | h | h | h | h | h
  · exact evalResolvedCallCounted_keeps rec hrec c s h hpre
  · exact evalUserCallCounted_keeps rec hrec c s h hpre
  · exact evalConditionalCallCounted_keeps rec hrec c s h hpre
  · exact evalSuppliedCallCounted_keeps rec hrec c s (.inl h) hpre
  · exact evalSuppliedCallCounted_keeps rec hrec c s (.inr h) hpre
  · exact applyBuiltinCounted_sequence_keeps rec hrec c s h hpre
  · exact evalListLiteralCounted_keeps rec hrec c s h hpre
  · exact evalRunValue_keeps rec hrec c s h hpre
  · exact evalAlgOutputCountedCore_keeps rec hrec c s h hpre

/-- The per-body obligation on every call follows from its part outside `Proven`. -/
theorem body_of_rest (hrest : bornContract.BodyAt (fun c => ¬ Proven c)) : bornContract.Body := by
  intro rec hrec c s _ hpre
  by_cases hc : Proven c
  · exact proven_keeps rec hrec c s hc hpre
  · exact hrest rec hrec c s hc hpre

end WithAliases

/-- **EVERY REACHED PROBING BINDER, GIVEN THE OBLIGATION ON THE CALLS OUTSIDE `Proven`.** `public_binders_probeFuel`
    with the proved part discharged: what remains is `bornContract.BodyAt` on the other calls. -/
theorem public_binders_probeFuel_of_rest (hrest : bornContract.BodyAt (fun c => ¬ Proven c)) (program : Expr)
    (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        Reached e.state ∧ EntryProbeFuel e :=
  public_binders_probeFuel (body_of_rest hrest) program rows

end KatLang.HeapInsertionCellsBorn
