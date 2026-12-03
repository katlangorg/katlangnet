import KatLangArityLaws.ValidationFrame

open KatLang KatLang.EvaluatorCore

/-!
# Q-50 (VAL-03): canonical values — the predicate, the state invariant and the run contract

**The guarantee (owner decision, Q-50).** A sequence with one item is that item wherever a KatLang
value is observed; a list retains its boundary at every length. Over the authoritative model a
value is CANONICAL when `Result.normalize` leaves it unchanged (`Canon`), which is exactly "no
one-item sequence at any depth of sequence and list structure" (`orphanFree_of_canon`, from
`orphanFree_normalize` of `KatLangArityLaws.lean`).

This module is the framework; `CanonicalValuesBodies` proves the per-body obligation and
`CanonicalValuesProduction` the theorems over the public entry.

* `Canonical α` / `canon`: canonicity lifted BY TYPE — a `Result` is `Canon`; a pair, list,
  option or completed outcome lifts componentwise; every evaluator type that holds a value
  (prepared outputs, spread supplies, collection-builtin bindings, call shapes, suspensions, cell
  states, activations) has its own instance; a type that holds no `Result` is trivially canonical
  (`instCanonicalDefault`).
* `CInv s`: THE STATE INVARIANT. Every place the run state stores a value holds a canonical one:
  a cell's suspension (a Ready payload, the value environment an expression or a deferred
  application captured), a completed VALUE outcome, a saved activation's values, and every
  property-cache entry. A deferred list item and a pending list name cells, never values, so what
  a later read of one obtains is the completed outcome of a cell — which this invariant covers —
  or a fresh demand, which the call contract covers.
* `CSound m Q`: from every `CInv` state, every outcome of `m` — success, ordinary failure, the
  incomplete outcome — ends in a `CInv` state, and a success satisfies `Q`. Canonicity is
  heap-independent, so there is no heap precondition and no monotonicity side condition.
* `CallPreC c` / `CallPostC c`: the call contract of every `EvalCall`: canonical value inputs
  (the value environment, value arguments, counted callback arguments), a canonical result.
* `canon_transfer` / `production_canon`: a contract every body keeps (given its recursive answer
  keeps it) holds for every completed `evalFuel` run and for every production operation.

Nothing here is assumed of the evaluator: `CInv` is a premise on the ENTRY state only, discharged
at the public entry by `cinv_empty`. It cannot be dropped: `CanonicalValuesGuards` runs the
production evaluator from an injected state and environment holding a one-item sequence and gets
it back.
-/

/-- The canonicity lemmas of the `cs_tac` leaf solver (a head-indexed backward prover). -/
register_label_attr cs_lemmas

/-- The forward lemmas of the `cs_tac` leaf solver: each derives a fact from facts. -/
register_label_attr cs_fwd

/-- The registered operation contracts of `cs_tac`: `CSound (op …) Post` with every requirement
    an explicit premise; indexed by the head of `op`. -/
register_label_attr cs_spec

namespace KatLang.CanonicalValues

/-! ## Canonical values -/

/-- A value is CANONICAL when normalization leaves it unchanged. -/
def Canon (r : Result) : Prop := r.normalize = r

/-- Canonicity lifted by type: `canon x` says every value `x` holds is canonical. -/
class Canonical (α : Type) where
  canon : α → Prop

export Canonical (canon)

/-- A type that holds no value is trivially canonical. -/
instance (priority := low) instCanonicalDefault {α : Type} : Canonical α := ⟨fun _ => True⟩

instance instCanonicalResult : Canonical Result := ⟨Canon⟩

instance instCanonicalProd {α β : Type} [Canonical α] [Canonical β] : Canonical (α × β) :=
  ⟨fun p => canon p.1 ∧ canon p.2⟩

instance instCanonicalList {α : Type} [Canonical α] : Canonical (List α) :=
  ⟨fun xs => ∀ x ∈ xs, canon x⟩

instance instCanonicalOption {α : Type} [Canonical α] : Canonical (Option α) :=
  ⟨fun o => ∀ x, o = some x → canon x⟩

instance instCanonicalExcept {α : Type} [Canonical α] : Canonical (Except Error α) :=
  ⟨fun o => ∀ x, o = .ok x → canon x⟩

theorem canon_default {α : Type} (x : α) : @canon α instCanonicalDefault x = True := rfl

/-- A type every inhabitant of which is canonical: a type that holds no value, and every option,
    list, pair and completed outcome over such types. -/
class TrivialCanon (α : Type) [Canonical α] : Prop where
  triv : ∀ x : α, canon x

instance instTrivialDefault {α : Type} : @TrivialCanon α instCanonicalDefault := ⟨fun _ => trivial⟩
instance instTrivialProd {α β : Type} [Canonical α] [Canonical β] [TrivialCanon α] [TrivialCanon β] :
    TrivialCanon (α × β) := ⟨fun p => ⟨TrivialCanon.triv p.1, TrivialCanon.triv p.2⟩⟩
instance instTrivialList {α : Type} [Canonical α] [TrivialCanon α] : TrivialCanon (List α) :=
  ⟨fun _ x _ => TrivialCanon.triv x⟩
instance instTrivialOption {α : Type} [Canonical α] [TrivialCanon α] : TrivialCanon (Option α) :=
  ⟨fun _ x _ => TrivialCanon.triv x⟩
instance instTrivialExcept {α : Type} [Canonical α] [TrivialCanon α] : TrivialCanon (Except Error α) :=
  ⟨fun _ x _ => TrivialCanon.triv x⟩

theorem canon_trivial {α : Type} [Canonical α] [TrivialCanon α] (x : α) : canon x := TrivialCanon.triv x
theorem canon_trivial_eq {α : Type} [Canonical α] [TrivialCanon α] (x : α) : canon x = True :=
  eq_true (canon_trivial x)

theorem canon_result (r : Result) : canon r = Canon r := rfl

theorem canon_prod {α β : Type} [Canonical α] [Canonical β] (a : α) (b : β) :
    canon (a, b) = (canon a ∧ canon b) := rfl

theorem canon_prod_iff {α β : Type} [Canonical α] [Canonical β] (p : α × β) :
    canon p ↔ canon p.1 ∧ canon p.2 := Iff.rfl

theorem canon_fst {α β : Type} [Canonical α] [Canonical β] {p : α × β} (h : canon p) : canon p.1 := h.1
theorem canon_snd {α β : Type} [Canonical α] [Canonical β] {p : α × β} (h : canon p) : canon p.2 := h.2

section Lists
variable {α : Type} [Canonical α]

theorem canon_nil : canon ([] : List α) := fun _ m => by cases m

theorem canon_cons_iff {x : α} {xs : List α} : canon (x :: xs) ↔ canon x ∧ canon xs := by
  constructor
  · intro h
    exact ⟨h x List.mem_cons_self, fun y m => h y (List.mem_cons_of_mem _ m)⟩
  · rintro ⟨hx, hxs⟩ y m
    rcases List.mem_cons.mp m with rfl | m
    · exact hx
    · exact hxs y m

theorem canon_cons {x : α} {xs : List α} (hx : canon x) (hxs : canon xs) : canon (x :: xs) :=
  canon_cons_iff.2 ⟨hx, hxs⟩

theorem canon_head {x : α} {xs : List α} (h : canon (x :: xs)) : canon x := (canon_cons_iff.1 h).1
theorem canon_tail {x : α} {xs : List α} (h : canon (x :: xs)) : canon xs := (canon_cons_iff.1 h).2

theorem canon_singleton {x : α} (hx : canon x) : canon [x] := canon_cons hx canon_nil

theorem canon_mem {x : α} {xs : List α} (m : x ∈ xs) (h : canon xs) : canon x := h x m

theorem canon_sub {xs ys : List α} (h : canon xs) (hs : ∀ y ∈ ys, y ∈ xs) : canon ys :=
  fun y m => h y (hs y m)

theorem canon_append {xs ys : List α} (h1 : canon xs) (h2 : canon ys) : canon (xs ++ ys) := by
  intro y m
  rcases List.mem_append.mp m with m | m
  · exact h1 y m
  · exact h2 y m

theorem canon_append_left {xs ys : List α} (h : canon (xs ++ ys)) : canon xs :=
  canon_sub h (fun _ m => List.mem_append_left _ m)

theorem canon_append_right {xs ys : List α} (h : canon (xs ++ ys)) : canon ys :=
  canon_sub h (fun _ m => List.mem_append_right _ m)

theorem canon_reverse {xs : List α} (h : canon xs) : canon xs.reverse :=
  canon_sub h (fun _ m => List.mem_reverse.mp m)

theorem canon_take {xs : List α} (h : canon xs) (n : Nat) : canon (xs.take n) :=
  canon_sub h (fun _ m => List.mem_of_mem_take m)

theorem canon_drop {xs : List α} (h : canon xs) (n : Nat) : canon (xs.drop n) :=
  canon_sub h (fun _ m => List.mem_of_mem_drop m)

theorem canon_dropLast {xs : List α} (h : canon xs) : canon xs.dropLast :=
  canon_sub h (fun _ m => List.dropLast_subset _ m)

theorem canon_filter {xs : List α} (h : canon xs) (f : α → Bool) : canon (xs.filter f) :=
  canon_sub h (fun _ m => (List.mem_filter.mp m).1)

theorem canon_getElem? {xs : List α} (h : canon xs) {i : Nat} {x : α} (e : xs[i]? = some x) : canon x :=
  h x (List.mem_of_getElem? e)

theorem canon_head? {xs : List α} (h : canon xs) {x : α} (e : xs.head? = some x) : canon x :=
  h x (List.mem_of_mem_head? e)

theorem canon_getLast? {xs : List α} (h : canon xs) {x : α} (e : xs.getLast? = some x) : canon x :=
  h x (List.mem_of_getLast? e)

theorem canon_map {β : Type} [Canonical β] {xs : List β} {f : β → α} (h : ∀ x ∈ xs, canon (f x)) :
    canon (xs.map f) := by
  intro y m
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
  exact h x mx

end Lists

section Options
variable {α : Type} [Canonical α]

theorem canon_none : canon (none : Option α) := fun _ e => by cases e
theorem canon_some_iff {x : α} : canon (some x) ↔ canon x :=
  ⟨fun h => h x rfl, fun h y e => by cases e; exact h⟩
theorem canon_some {x : α} (h : canon x) : canon (some x) := canon_some_iff.2 h
theorem canon_of_some {x : α} (h : canon (some x)) : canon x := canon_some_iff.1 h
theorem canon_of_eq_some {o : Option α} {x : α} (h : canon o) (e : o = some x) : canon x := h x e

theorem canon_ok_iff {x : α} : canon (Except.ok x : Except Error α) ↔ canon x :=
  ⟨fun h => h x rfl, fun h y e => by cases e; exact h⟩
theorem canon_ok {x : α} (h : canon x) : canon (Except.ok x : Except Error α) := canon_ok_iff.2 h
theorem canon_of_ok {x : α} (h : canon (Except.ok x : Except Error α)) : canon x := canon_ok_iff.1 h
theorem canon_error (e : Error) : canon (Except.error e : Except Error α) := fun _ h => by cases h
theorem canon_of_eq_ok {o : Except Error α} {x : α} (h : canon o) (e : o = .ok x) : canon x := h x e

end Options

/-! ## Canonical results -/

theorem canon_atom (n : Int) : canon (Result.atom n) := by
  show (Result.atom n).normalize = _; simp [Result.normalize]
theorem canon_str (s : String) : canon (Result.str s) := by
  show (Result.str s).normalize = _; simp [Result.normalize]
theorem canon_bool (b : Bool) : canon (Result.bool b) := by
  show (Result.bool b).normalize = _; simp [Result.normalize]
theorem canon_callRef (a : Nat) : canon (Result.callRef a) := by
  show (Result.callRef a).normalize = _; simp [Result.normalize]
theorem canon_argView (a : Nat) : canon (Result.argView a) := by
  show (Result.argView a).normalize = _; simp [Result.normalize]
/-- A deferred list item is a handle on a cell: canonical as a value, whatever the cell holds.
    What a read of it obtains is the cell's VALUE, which `CInv` and the call contract cover. -/
theorem canon_deferred (a : Nat) : canon (Result.deferred a) := by
  show (Result.deferred a).normalize = _; simp [Result.normalize]
theorem canon_pendingList (cs : List (Nat × Nat)) : canon (Result.pendingList cs) := by
  show (Result.pendingList cs).normalize = _; simp [Result.normalize]

/-- Normalization always produces a canonical value (`normalize_idempotent`). -/
theorem canon_normalize (r : Result) : canon r.normalize := normalize_idempotent r

theorem map_normalize_of_canon : ∀ {xs : List Result}, canon xs → xs.map Result.normalize = xs
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x.normalize = x := canon_head h
    simp only [List.map_cons, hx, map_normalize_of_canon (canon_tail h)]

theorem canon_of_map_normalize : ∀ {xs : List Result}, xs.map Result.normalize = xs → canon xs
  | [], _ => canon_nil
  | x :: xs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact canon_cons h.1 (canon_of_map_normalize h.2)

/-- **A LIST RETAINS ITS BOUNDARY AT EVERY LENGTH**: a list value is canonical exactly when its
    elements are — zero, one or many. -/
theorem canon_list_iff {xs : List Result} : canon (Result.listValue xs) ↔ canon xs := by
  show (Result.listValue xs).normalize = Result.listValue xs ↔ _
  rw [normalize_listValue]
  constructor
  · intro h
    exact canon_of_map_normalize (by simpa using h)
  · intro h
    rw [map_normalize_of_canon h]

theorem canon_list {xs : List Result} (h : canon xs) : canon (Result.listValue xs) := canon_list_iff.2 h
theorem canon_list_items {xs : List Result} (h : canon (Result.listValue xs)) : canon xs := canon_list_iff.1 h

/-- **A SEQUENCE WITH ONE ITEM IS THAT ITEM**: a sequence value is canonical exactly when it does
    not have exactly one element and its elements are canonical. -/
theorem canon_seq_iff {xs : List Result} : canon (Result.sequenceValue xs) ↔ xs.length ≠ 1 ∧ canon xs := by
  show (Result.sequenceValue xs).normalize = Result.sequenceValue xs ↔ _
  constructor
  · intro h
    have hne : xs.length ≠ 1 := by
      intro hl
      match xs, hl with
      | [x], _ =>
        have hsz : sizeOf x.normalize ≤ sizeOf x := by
          have : ∀ r : Result, sizeOf r.normalize ≤ sizeOf r := by
            intro r
            induction r using Result.rec
              (motive_2 := fun rs => sizeOf (rs.map Result.normalize) ≤ sizeOf rs) with
            | atom _ => simp [Result.normalize]
            | str _ => simp [Result.normalize]
            | bool _ => simp [Result.normalize]
            | callRef _ => simp [Result.normalize]
            | argView _ => simp [Result.normalize]
            | deferred _ => simp [Result.normalize]
            | pendingList _ => simp [Result.normalize]
            | listValue rs ih =>
              rw [normalize_listValue]
              simp only [Result.listValue.sizeOf_spec]
              omega
            | sequenceValue rs ih =>
              cases hm : rs.map Result.normalize with
              | nil =>
                have : (Result.sequenceValue rs).normalize = Result.sequenceValue [] := by
                  simp [Result.normalize, hm]
                rw [this]
                simp only [Result.sequenceValue.sizeOf_spec, List.nil.sizeOf_spec]
                rw [hm] at ih
                simp only [List.nil.sizeOf_spec] at ih
                omega
              | cons a tl =>
                cases tl with
                | nil =>
                  have : (Result.sequenceValue rs).normalize = a := by
                    simp [Result.normalize, hm]
                  rw [this]
                  rw [hm] at ih
                  simp only [Result.sequenceValue.sizeOf_spec, List.cons.sizeOf_spec,
                    List.nil.sizeOf_spec] at ih ⊢
                  omega
                | cons b tl2 =>
                  have : (Result.sequenceValue rs).normalize = Result.sequenceValue (a :: b :: tl2) := by
                    simp [Result.normalize, hm]
                  rw [this]
                  rw [hm] at ih
                  simp only [Result.sequenceValue.sizeOf_spec] at ih ⊢
                  omega
            | nil => simp
            | cons r rs ihr ihrs =>
              simp only [List.map_cons, List.cons.sizeOf_spec]
              omega
          exact this x
        have hx : (Result.sequenceValue [x]).normalize = x.normalize := by
          simp [Result.normalize]
        rw [hx] at h
        rw [h] at hsz
        simp only [Result.sequenceValue.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hsz
        omega
    refine ⟨hne, ?_⟩
    cases hm : xs.map Result.normalize with
    | nil =>
      cases xs with
      | nil => exact canon_nil
      | cons _ _ => simp at hm
    | cons a tl =>
      cases tl with
      | nil =>
        cases xs with
        | nil => simp at hm
        | cons y ys =>
          cases ys with
          | nil => exact absurd rfl hne
          | cons _ _ => simp at hm
      | cons b tl2 =>
        have hn : (Result.sequenceValue xs).normalize = Result.sequenceValue (a :: b :: tl2) := by
          simp [Result.normalize, hm]
        rw [hn] at h
        injection h with h'
        exact canon_of_map_normalize (hm.trans h')
  · rintro ⟨hne, hc⟩
    have hm := map_normalize_of_canon hc
    match xs, hne, hm with
    | [], _, _ => simp [Result.normalize]
    | [_], hne, _ => exact absurd rfl hne
    | a :: b :: tl, _, hm => simp [Result.normalize, hm]

theorem canon_seq {xs : List Result} (hne : xs.length ≠ 1) (h : canon xs) : canon (Result.sequenceValue xs) :=
  canon_seq_iff.2 ⟨hne, h⟩
theorem canon_seq_items {xs : List Result} (h : canon (Result.sequenceValue xs)) : canon xs :=
  (canon_seq_iff.1 h).2
theorem canon_seq_length {xs : List Result} (h : canon (Result.sequenceValue xs)) : xs.length ≠ 1 :=
  (canon_seq_iff.1 h).1
theorem canon_emptySequence : canon (Result.sequenceValue []) := canon_seq (by simp) canon_nil

/-- **No one-item sequence anywhere in the tree**: a canonical value is orphan-free
    (`orphanFreeResult`, which treats a deferred item and a pending list as opaque handles). -/
theorem orphanFree_of_canon {r : Result} (h : canon r) : orphanFreeResult r = true := by
  have := orphanFree_normalize r
  rw [show r.normalize = r from h] at this
  exact this

/-! ## Evaluator types that hold values -/

instance instCanonicalPrepared : Canonical PreparedAlgorithmOutput :=
  ⟨fun p => canon p.counted ∧ canon p.outputSlots⟩

/-- A computed spread's supply contribution: its opened items; transported cells hold none. -/
def SpreadSupplyC : SpreadSupply → Prop
  | .items values => canon values
  | .cells _ => True
instance instCanonicalSpreadSupply : Canonical SpreadSupply := ⟨SpreadSupplyC⟩

def SpreadOpeningC : SpreadOpening → Prop
  | .items values => canon values
  | .view _ => True
instance instCanonicalSpreadOpening : Canonical SpreadOpening := ⟨SpreadOpeningC⟩

/-- A collection-builtin call item: its demanded value. -/
instance instCanonicalItem : Canonical CallableCallItem := ⟨fun item => canon item.value?⟩

/-- A prepared control argument of a collection builtin. -/
def SuffixC : PreparedSequenceBuiltinSuffixArg → Prop
  | .value r => canon r
  | .deferred item => canon item
  | _ => True
instance instCanonicalSuffix : Canonical PreparedSequenceBuiltinSuffixArg := ⟨SuffixC⟩

instance instCanonicalPreparedInput : Canonical PreparedSequenceBuiltinInput := ⟨fun p => canon p.items⟩
instance instCanonicalCollectedInput : Canonical CollectedSequenceBuiltinInput := ⟨fun p => canon p.items⟩

/-- Bound collection-builtin arguments, alternative by alternative (ledger E-33): an ordinary
    binding's items and controls (the fold's counted view is derived from the items,
    `canon_iterationItems`), and the controls of a retained slice or a pending list. A view's plan, a
    slice and a pending list's candidates name cells only. -/
instance instCanonicalBound : Canonical BoundSequenceBuiltinArguments :=
  ⟨fun
    | .ordinary input controls => canon input.items ∧ canon controls
    | .argumentView _ => True
    | .retainedSlice _ controls => canon controls
    | .pendingCandidates _ controls => canon controls⟩

/-- An invocation plan's written shape: the value environment it captured. -/
instance instCanonicalCallShape : Canonical NeedPlan.CallShape := ⟨fun shape => canon shape.values⟩

/-! ## The state invariant -/

/-- What a STORED suspension holds: the value environment an expression or a deferred application
    captured, a Ready payload. A collector holds cell addresses only. -/
def SuspC : NeedSuspension → Prop
  | .expression _ _ values => canon values
  | .collector _ => True
  | .ready value => canon value
  | .applied _ _ _ values _ => canon values
instance instCanonicalSuspension : Canonical NeedSuspension := ⟨SuspC⟩

/-- A completed VALUE outcome. -/
def StateC : NeedState → Prop
  | .completed (.ok r) => canon r
  | _ => True
instance instCanonicalNeedState : Canonical NeedState := ⟨StateC⟩

/-- Every value a stored cell holds. Not constrained (they hold no `Result`): the CALLABLE state,
    the plan supply, the route and the recorded callee / receiver cells. -/
structure CellC (c : NeedCell) : Prop where
  susp : SuspC c.suspension
  state : StateC c.state
instance instCanonicalNeedCell : Canonical NeedCell := ⟨CellC⟩

instance instCanonicalActivation : Canonical ParameterActivation := ⟨fun act => canon act.values⟩

/-- **THE STATE INVARIANT.** Every value the run state stores is canonical. Each clause is
    required by a write point:
    * `cells` — every push (`allocateNeed`, every Ready site, every deferred application) and
      `NeedDemand.step`'s `.completed` outcome;
    * `activations` — `recordParameterActivation`;
    * `cache` — property-cache publication (`zeroArgPropertyPublication`).
    The other state components (`activeZeroArgProperties`, the counters, `aliasCells`, the input
    records) hold no `Result`. -/
structure CInv (s : EvalState) : Prop where
  cells : ∀ (a : Nat) (c : NeedCell), s.needs[a]? = some c → CellC c
  activations : ∀ (i : Nat) (act : ParameterActivation), s.lexicalActivations[i]? = some act →
    canon act.values
  cache : ∀ p ∈ s.zeroArgPropertyCache, canon p.2
instance instCanonicalEvalState : Canonical EvalState := ⟨CInv⟩

theorem cinv_empty : CInv EvalState.empty :=
  ⟨fun _ _ h => by simp [EvalState.empty] at h, fun _ _ h => by simp [EvalState.empty] at h,
   fun _ m => by simp [EvalState.empty] at m⟩

theorem cinv_default : CInv ({} : EvalState) := cinv_empty

theorem CInv.cell {s : EvalState} (vs : CInv s) {a : Nat} {c : NeedCell} (hc : s.needs[a]? = some c) :
    CellC c := vs.cells a c hc

theorem CInv.activation {s : EvalState} (vs : CInv s) {i : Nat} {act : ParameterActivation}
    (e : s.lexicalActivations[i]? = some act) : canon act.values := vs.activations i act e

/-- A write of fields `CInv` does not read. -/
theorem cinv_of_fields {s t : EvalState} (vs : CInv s) (hn : t.needs = s.needs)
    (ha : t.lexicalActivations = s.lexicalActivations)
    (hc : t.zeroArgPropertyCache = s.zeroArgPropertyCache) : CInv t := by
  obtain ⟨c1, c2, c3⟩ := vs
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]; exact c1
  · rw [ha]; exact c2
  · rw [hc]; exact c3

/-- Pushing a cell whose suspension holds canonical values. -/
theorem cinv_push {s : EvalState} (vs : CInv s) (susp : NeedSuspension) (hs : SuspC susp) :
    CInv { s with needs := s.needs.push { suspension := susp } } := by
  refine ⟨?_, vs.activations, vs.cache⟩
  intro a cell hcell
  simp only [Array.getElem?_push] at hcell
  split at hcell
  · cases hcell
    exact ⟨hs, trivial⟩
  · exact vs.cells a cell hcell

/-- A cell write at `a` whose result holds canonical values. -/
theorem cinv_modify {s : EvalState} (vs : CInv s) (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ c, s.needs[a]? = some c → CellC (f c)) :
    CInv { s with needs := s.needs.modify a f } := by
  refine ⟨?_, vs.activations, vs.cache⟩
  intro b cell hcell
  rw [KatLang.CallPlan.modify_get] at hcell
  split at hcell
  · rename_i hab; subst hab
    cases hc : s.needs[a]? with
    | none => rw [hc] at hcell; cases hcell
    | some c0 =>
      rw [hc] at hcell; cases hcell
      exact hf c0 hc
  · exact vs.cells b cell hcell

/-- Saving an activation with canonical values. -/
theorem cinv_activation {s : EvalState} (vs : CInv s) (act : ParameterActivation) (ha : canon act.values) :
    CInv { s with lexicalActivations := s.lexicalActivations.push act } := by
  refine ⟨vs.cells, ?_, vs.cache⟩
  intro i x e
  simp only [Array.getElem?_push] at e
  split at e
  · cases e; exact ha
  · exact vs.activations i x e

/-- Publishing a canonical counted result into the property cache. -/
theorem cinv_cache_insert {s : EvalState} (vs : CInv s) (key : ZeroArgPropertyCacheKey) (v : CountedResult)
    (hv : canon v) :
    CInv { s with zeroArgPropertyCache := ZeroArgPropertyCache.insert s.zeroArgPropertyCache key v } := by
  refine ⟨vs.cells, vs.activations, ?_⟩
  intro p m
  rcases KatLang.AddressInvariant.cache_insert_mem _ key v p m with h | h
  · exact vs.cache p h
  · subst h; exact hv

/-- A property-cache hit is canonical. -/
theorem canon_cache_lookup : ∀ {cache : ZeroArgPropertyCache} {key : ZeroArgPropertyCacheKey}
    {v : CountedResult}, (∀ p ∈ cache, canon p.2) → ZeroArgPropertyCache.lookup cache key = some v → canon v
  | [], _, _, _, e => by simp [ZeroArgPropertyCache.lookup] at e
  | (k, w) :: rest, key, v, h, e => by
    simp only [ZeroArgPropertyCache.lookup] at e
    split at e
    · cases e; exact h (k, w) List.mem_cons_self
    · exact canon_cache_lookup (fun p m => h p (List.mem_cons_of_mem _ m)) e

/-! ## The run contract -/

/-- **THE WORKING TRIPLE.** From every `CInv` state, every outcome of `m` ends in a `CInv` state,
    and a success satisfies `Q`. -/
def CSound {α : Type} (m : EvalM α) (Q : α → Prop) : Prop :=
  ∀ s, CInv s → CInv (m.runState s).2 ∧ ∀ x, (m.runState s).1 = .ok x → Q x

theorem CSound.bind {α β : Type} {m : EvalM α} {f : α → EvalM β} {Q : α → Prop} {R : β → Prop}
    (hm : CSound m Q) (hf : ∀ a, Q a → CSound (f a) R) : CSound (m >>= f) R := by
  intro s vs
  rw [EvalM.bind_runState]
  obtain ⟨vt, rt⟩ := hm s vs
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at vt rt
    cases out with
    | error e => exact ⟨vt, fun _ h => by cases h⟩
    | ok a => exact hf a (rt a rfl) t vt

theorem CSound.pure {α : Type} {Q : α → Prop} (x : α) (h : Q x) : CSound (pure x : EvalM α) Q :=
  fun _ vs => ⟨vs, fun y hy => by cases hy; exact h⟩

theorem CSound.conseq {α : Type} {m : EvalM α} {Q R : α → Prop} (hm : CSound m Q)
    (hq : ∀ x, Q x → R x) : CSound m R :=
  fun s vs => let ⟨v, r⟩ := hm s vs; ⟨v, fun x hx => hq _ (r x hx)⟩

theorem CSound.true_post {α : Type} {m : EvalM α} {Q : α → Prop} (hm : CSound m Q) :
    CSound m (fun _ => True) := hm.conseq (fun _ _ => trivial)

theorem CSound.throw {α : Type} {Q : α → Prop} (e : Error) : CSound (throw e : EvalM α) Q :=
  fun _ vs => ⟨vs, fun _ h => by cases h⟩

theorem CSound.error {α : Type} {Q : α → Prop} (e : Error) : CSound (EvalM.error e : EvalM α) Q :=
  fun _ vs => ⟨vs, fun _ h => by cases h⟩

theorem CSound.of_run {α : Type} {m m' : EvalM α} {Q : α → Prop}
    (heq : ∀ s, m.runState s = m'.runState s) (h : CSound m' Q) : CSound m Q := by
  intro s vs
  rw [heq s]
  exact h s vs

/-- The state read is a `CInv` state. -/
theorem CSound.get : CSound (get : EvalM EvalState) (fun st => CInv st) :=
  fun s vs => ⟨vs, fun x hx => by cases hx; exact vs⟩

/-- Writing a `CInv` state. -/
theorem CSound.set {t : EvalState} (vt : CInv t) : CSound (MonadStateOf.set t : EvalM PUnit) (fun _ => True) :=
  fun _ _ => ⟨vt, fun _ _ => trivial⟩

theorem CSound.modify {f : EvalState → EvalState} (hf : ∀ s, CInv s → CInv (f s)) :
    CSound (modify f : EvalM PUnit) (fun _ => True) :=
  fun s vs => ⟨hf s vs, fun _ _ => trivial⟩

theorem CSound.cellInputsStep {α : Type} (step : CellRecords → Except Error (α × CellRecords)) :
    CSound (cellInputsStep step) (fun _ => True) := by
  intro s vs
  rw [cellInputsStep_run]
  cases step s.cellInputs with
  | error e => exact ⟨vs, fun _ _ => trivial⟩
  | ok p => exact ⟨cinv_of_fields vs rfl rfl rfl, fun _ _ => trivial⟩

/-- A SERVED evaluation (ledger R-1, `servingDetached`) keeps the evaluation's contract: the two
    writes around it change the input records only, which hold no value. -/
theorem CSound.servingDetached {α : Type} {m : EvalM α} {Q : α → Prop} (owners : List Nat)
    (hm : CSound m Q) : CSound (servingDetached owners m) Q := by
  intro s vs
  rw [servingDetached_runState]
  split
  · exact hm s vs
  · have vs' : CInv { s with cellInputs := { s.cellInputs with serving := owners ++ s.cellInputs.serving } } :=
      cinv_of_fields vs rfl rfl rfl
    obtain ⟨vt, rt⟩ := hm _ vs'
    rcases hrun : m.runState { s with cellInputs := { s.cellInputs with serving := owners ++ s.cellInputs.serving } } with ⟨outcome, t⟩
    rw [hrun] at vt rt
    simp only []
    split
    · exact ⟨vt, fun x hx => by cases hx⟩
    · exact ⟨cinv_of_fields vt rfl rfl rfl, rt⟩

/-- `evalAttempt` turns every ordinary failure into a successful `.error` result, keeping the
    state it reached; the incomplete outcome passes unchanged. -/
theorem CSound.attempt {α : Type} {m : EvalM α} {Q : α → Prop} (hm : CSound m Q) :
    CSound (evalAttempt m) (fun r => ∀ x, r = .ok x → Q x) := by
  intro s vs
  obtain ⟨vt, rt⟩ := hm s vs
  rw [KatLang.CallPlan.evalAttempt_run]
  revert vt rt
  rcases m.runState s with ⟨o, t⟩
  intro vt rt
  dsimp only at vt rt ⊢
  split
  · exact ⟨vt, fun r hr => by cases hr⟩
  · refine ⟨vt, fun r hr => ?_⟩
    cases hr
    intro y hy
    cases hy
    exact rt y rfl

theorem CSound.withCtx {α : Type} {m : EvalM α} {Q : α → Prop} (c : String) (hm : CSound m Q) :
    CSound (withCtx c m) Q := by
  unfold KatLang.withCtx
  refine CSound.bind (CSound.attempt hm) ?_
  intro r hr
  cases r with
  | ok x => exact CSound.pure _ (hr x rfl)
  | error e => exact CSound.error _

theorem CSound.withMissingOutputCtx {α : Type} {m : EvalM α} {Q : α → Prop} (c : String)
    (hm : CSound m Q) : CSound (withMissingOutputCtx c m) Q := by
  unfold KatLang.withMissingOutputCtx
  refine CSound.bind (CSound.attempt hm) ?_
  intro r hr
  cases r with
  | ok x => exact CSound.pure _ (hr x rfl)
  | error e =>
    cases e
    all_goals first
      | exact CSound.error _
      | exact CSound.throw _
      | (rename_i origin; cases origin <;> first | exact CSound.error _ | exact CSound.throw _)

theorem CSound.withNestedMissingOutput {α : Type} {m : EvalM α} {Q : α → Prop} (hm : CSound m Q) :
    CSound (withNestedMissingOutput m) Q := by
  unfold KatLang.withNestedMissingOutput
  refine CSound.bind (CSound.attempt hm) ?_
  intro r hr
  cases r with
  | ok x => exact CSound.pure _ (hr x rfl)
  | error e => exact CSound.error _

theorem CSound.withMissingOutputNesting {α : Type} {m : EvalM α} {Q : α → Prop} (nested : Bool)
    (hm : CSound m Q) : CSound (withMissingOutputNesting nested m) Q := by
  unfold KatLang.withMissingOutputNesting
  refine CSound.bind (CSound.attempt hm) ?_
  intro r hr
  cases r with
  | ok x => exact CSound.pure _ (hr x rfl)
  | error e => exact CSound.error _

theorem CSound.map {α β : Type} {m : EvalM α} (f : α → β) {Q : α → Prop} {R : β → Prop}
    (hm : CSound m Q) (hq : ∀ x, Q x → R (f x)) : CSound (f <$> m) R := by
  intro s vs
  rw [KatLang.CallPlan.map_run]
  obtain ⟨vt, rt⟩ := hm s vs
  revert vt rt
  rcases m.runState s with ⟨o, t⟩
  intro vt rt
  cases o with
  | ok x => exact ⟨vt, fun y hy => by cases hy; exact hq _ (rt x rfl)⟩
  | error e => exact ⟨vt, fun _ h => by cases h⟩

/-- A rethrowing handler (`tryCatchThe`, `NeedBinder.captureMeta`) keeps the contract. -/
theorem CSound.tryCatch {α : Type} {m : EvalM α} {handler : Error → EvalM α} {Q : α → Prop}
    (hm : CSound m Q) (hh : ∀ e, CSound (handler e) Q) : CSound (tryCatchThe Error m handler) Q := by
  intro s vs
  obtain ⟨vt, rt⟩ := hm s vs
  have hrun : (tryCatchThe Error m handler).runState s =
      (match m.runState s with
        | (.error err, next) =>
            if (Except.error err : Except Error Unit).isIncomplete then (.error err, next)
            else (handler err).runState next
        | (.ok a, next) => (.ok a, next)) := rfl
  rw [hrun]
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at vt rt
    cases out with
    | ok a => exact ⟨vt, rt⟩
    | error err =>
      dsimp only
      split
      · exact ⟨vt, fun _ h => by cases h⟩
      · exact hh err t vt

/-- `monadLift` of a pure `Except`: its success is the lifted value. -/
theorem CSound.lift {α : Type} (e : Except Error α) :
    CSound (monadLift e : EvalM α) (fun x => e = .ok x) := by
  intro s vs
  cases e with
  | ok x => exact ⟨vs, fun y hy => by cases hy; rfl⟩
  | error err => exact ⟨vs, fun _ hy => by cases hy⟩

theorem CSound.liftM {α : Type} (e : Except Error α) :
    CSound (liftM e : EvalM α) (fun x => e = .ok x) := CSound.lift e

/-- `mapM` composes, each element run from the state the previous one left; the result has the
    input's length. -/
theorem CSound.mapM {α β : Type} {f : α → EvalM β} {q : β → Prop} (xs : List α)
    (hf : ∀ x ∈ xs, CSound (f x) q) :
    CSound (xs.mapM f) (fun ys => ys.length = xs.length ∧ ∀ y ∈ ys, q y) := by
  intro s vs
  rw [KatLang.NeedControl.Schedule.mapM_schedule]
  induction xs generalizing s with
  | nil => exact ⟨vs, fun ys h => by cases h; simp⟩
  | cons x rest ih =>
    simp only [KatLang.NeedControl.Schedule.schedule]
    obtain ⟨vt, rt⟩ := hf x List.mem_cons_self s vs
    cases hr : (f x).runState s with
    | mk out t =>
      rw [hr] at vt rt
      cases out with
      | error e => exact ⟨vt, fun _ h => by cases h⟩
      | ok y =>
        dsimp only
        obtain ⟨vu, ru⟩ := ih (fun z m => hf z (List.mem_cons_of_mem _ m)) t vt
        cases hs : KatLang.NeedControl.Schedule.schedule f rest t with
        | mk out2 u =>
          rw [hs] at vu ru
          cases out2 with
          | error e => exact ⟨vu, fun _ h => by cases h⟩
          | ok ys =>
            refine ⟨vu, fun zs hz => ?_⟩
            cases hz
            obtain ⟨hl, hq⟩ := ru ys rfl
            refine ⟨by simp [hl], ?_⟩
            intro z mz
            rcases List.mem_cons.mp mz with rfl | mz
            · exact rt _ rfl
            · exact hq z mz

/-! ## The call contracts

`CallPreC c` constrains exactly the values `c`'s inputs carry; `CallPostC c` exactly those of its
result. Both are built from `canon` of the call's arguments and result only — never from the
evaluator, reachability or the evaluation's own conclusion. An operation that takes no value (a
callable projection, an alias chase, a cell demand by address) has the trivial input contract:
what it reads from the run state is canonical by `CInv`. -/

/-- The input contract of an evaluator call: its value inputs are canonical. -/
def CallPreC : EvalCall → Prop
  | .whileLoop _ _ env _ _ => canon env
  | .aliasStepIsRuntime _ _ _ _ => True
  | .aliasValue _ _ env => canon env
  | .resolveAliasChase _ _ _ _ _ _ => True
  | .resolveAliasTarget _ _ => True
  | .resolveAliasStructure _ _ => True
  | .resolveAliasValueTarget _ _ => True
  | .aliasOriginBinding? _ _ => True
  | .lookupLexicalProperty _ _ _ => True
  | .lookupLexicalValueProperty _ _ _ => True
  | .needPlanNormalizeCallee _ _ => True
  | .resolveAlg _ _ => True
  | .projectNeedCallable _ => True
  | .projectNeedWrittenAt _ _ _ => True
  | .linkCallable _ => True
  | .projectParameterCallable _ _ => True
  | .projectNeedWritten _ _ => True
  | .projectNeedStructuralMember _ _ => True
  | .resolveCalleeAlg _ _ => True
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg _ _ args _ => canon args
  | .resolveDotReceiver? _ _ => True
  | .resolveDotReceiver _ _ => True
  | .algorithmIntrinsicRoute _ _ => True
  | .demandNeedRecursive _ => True
  | .evalSuppliedAt _ _ _ env => canon env
  | .linkValue _ => True
  | .algorithmOfValue val _ _ env => canon val ∧ canon env
  | .capturedCallee _ => True
  | .referenceReceiverValue _ _ _ env => canon env
  | .algorithmCalleeOf _ _ env => canon env
  | .evalSuppliedCallCounted _ _ _ _ env _ => canon env
  | .evalNeedUserSupply _ _ _ env => canon env
  | .evalNeedFamilySupply _ _ _ env _ => canon env
  | .invokeNeed _ => True
  | .argumentNeed _ _ env => canon env
  | .runNeedStepSlots _ _ env _ _ => canon env
  | .runNeedWhileRound _ _ env _ _ => canon env
  | .evalAlgOutputSlots _ _ env => canon env
  | .formOutputRow _ env _ => canon env
  | .whileVerdictSlots _ _ env => canon env
  | .evalAlgOutputPreparedCore _ _ env => canon env
  | .evalOutputRowsPreparedCore _ _ env => canon env
  | .evalAlgOutputCountedCore _ _ env => canon env
  | .evalZeroArgumentDemandOutputCounted _ _ env => canon env
  | .evalArgumentValueCounted _ _ env => canon env
  | .evalZeroArgPropertyAccessCounted _ _ _ _ _ env _ => canon env
  | .evalConditionalCallbackCallCounted _ args _ env _ => canon args ∧ canon env
  | .evalUserCallbackCallCounted _ args _ env => canon args ∧ canon env
  | .evalResolvedCallbackCallCounted _ args _ env _ => canon args ∧ canon env
  | .demandSequenceBuiltinCallItemValue item _ env => canon item ∧ canon env
  | .bindSequenceBuiltinArguments _ _ _ _ env => canon env
  | .evalReduceCounted collection _ _ _ env => canon collection ∧ canon env
  | .evalFilterCounted _ items _ _ env => canon items ∧ canon env
  | .evalMapCounted collection _ _ env => canon collection ∧ canon env
  | .applyBuiltinCountedSequence _ _ _ _ env => canon env
  | .applyBuiltinCounted _ _ _ env => canon env
  | .evalExplicitSequenceValueItems _ _ env => canon env
  | .evalExplicitSequenceValueRowSlots _ _ env => canon env
  | .evalExplicitSequenceValueExprSlots _ _ env => canon env
  | .evalUserCallCounted _ _ _ env => canon env
  | .evalConditionalCallCounted _ _ _ env _ => canon env
  | .evalResolvedCallCounted _ _ _ env _ _ => canon env
  | .evalCallCountedExpr _ _ _ env => canon env
  | .callLexicalWithReceiverCounted _ _ _ _ _ env => canon env
  | .rejectDotStringIntrinsicArguments _ _ env => canon env
  | .evalDotStringReceiverValue _ _ _ env => canon env
  | .evalDotCallCounted _ _ _ _ _ env => canon env
  | .rejectInvokeIntrinsicArguments _ _ env => canon env
  | .invokeCallReferenceValue val => canon val
  | .argumentViewCells _ => True
  | .evalArgumentViewBuiltin _ _ => True
  | .evalSequenceSpreadOperandValue _ _ env => canon env
  | .evalRunValue _ _ env => canon env
  | .evalSequenceSpreadCounted _ _ env => canon env
  | .evalSupplySpread _ _ env => canon env
  | .evalListLiteralCounted _ _ env => canon env
  | .evalSequenceConstructCounted _ _ env => canon env
  | .evalUnaryCounted _ _ _ env => canon env
  | .evalBinaryCounted _ _ _ _ env => canon env
  | .evalComparisonCounted _ _ _ env => canon env
  | .evalComparisonLinksCounted _ previous _ _ _ env => canon previous ∧ canon env
  | .evalCounted _ _ env => canon env

/-- The result contract of an evaluator call: its result is canonical. -/
def CallPostC : (c : EvalCall) → c.Ret → Prop
  | .whileLoop .., _ => True
  | .aliasStepIsRuntime .., _ => True
  | .aliasValue .., r => canon r
  | .resolveAliasChase .., _ => True
  | .resolveAliasTarget .., _ => True
  | .resolveAliasStructure .., _ => True
  | .resolveAliasValueTarget .., _ => True
  | .aliasOriginBinding? .., _ => True
  | .lookupLexicalProperty .., _ => True
  | .lookupLexicalValueProperty .., _ => True
  | .needPlanNormalizeCallee .., _ => True
  | .resolveAlg .., _ => True
  | .projectNeedCallable .., _ => True
  | .projectNeedWrittenAt .., _ => True
  | .linkCallable .., _ => True
  | .projectParameterCallable .., _ => True
  | .projectNeedWritten .., _ => True
  | .projectNeedStructuralMember .., _ => True
  | .resolveCalleeAlg .., _ => True
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg .., _ => True
  | .resolveDotReceiver? .., _ => True
  | .resolveDotReceiver .., _ => True
  | .algorithmIntrinsicRoute .., _ => True
  | .demandNeedRecursive .., r => canon r
  | .evalSuppliedAt .., r => canon r
  | .linkValue .., r => canon r
  | .algorithmOfValue .., r => canon r
  | .capturedCallee .., _ => True
  | .referenceReceiverValue .., r => canon r
  | .algorithmCalleeOf .., _ => True
  | .evalSuppliedCallCounted .., r => canon r
  | .evalNeedUserSupply .., r => canon r
  | .evalNeedFamilySupply .., r => canon r
  | .invokeNeed .., _ => True
  | .argumentNeed .., _ => True
  | .runNeedStepSlots .., rs => canon rs
  | .runNeedWhileRound .., o => canon o
  | .evalAlgOutputSlots .., rs => canon rs
  | .formOutputRow .., rs => canon rs
  | .whileVerdictSlots .., o => canon o
  | .evalAlgOutputPreparedCore .., p => canon p
  | .evalOutputRowsPreparedCore .., p => canon p
  | .evalAlgOutputCountedCore .., r => canon r
  | .evalZeroArgumentDemandOutputCounted .., r => canon r
  | .evalArgumentValueCounted .., r => canon r
  | .evalZeroArgPropertyAccessCounted .., r => canon r
  | .evalConditionalCallbackCallCounted .., r => canon r
  | .evalUserCallbackCallCounted .., r => canon r
  | .evalResolvedCallbackCallCounted .., r => canon r
  | .demandSequenceBuiltinCallItemValue .., item => canon item
  | .bindSequenceBuiltinArguments .., b => canon b
  | .evalReduceCounted .., r => canon r
  | .evalFilterCounted .., r => canon r
  | .evalMapCounted .., r => canon r
  | .applyBuiltinCountedSequence .., r => canon r
  | .applyBuiltinCounted .., r => canon r
  | .evalExplicitSequenceValueItems .., rs => canon rs
  | .evalExplicitSequenceValueRowSlots .., rs => canon rs
  | .evalExplicitSequenceValueExprSlots .., rs => canon rs
  | .evalUserCallCounted .., r => canon r
  | .evalConditionalCallCounted .., r => canon r
  | .evalResolvedCallCounted .., r => canon r
  | .evalCallCountedExpr .., r => canon r
  | .callLexicalWithReceiverCounted .., r => canon r
  | .rejectDotStringIntrinsicArguments .., _ => True
  | .evalDotStringReceiverValue .., r => canon r
  | .evalDotCallCounted .., r => canon r
  | .rejectInvokeIntrinsicArguments .., _ => True
  | .invokeCallReferenceValue .., r => canon r
  | .argumentViewCells .., _ => True
  | .evalArgumentViewBuiltin .., r => canon r
  | .evalSequenceSpreadOperandValue .., r => canon r
  | .evalRunValue .., r => canon r
  | .evalSequenceSpreadCounted .., r => canon r
  | .evalSupplySpread .., x => canon x
  | .evalListLiteralCounted .., r => canon r
  | .evalSequenceConstructCounted .., r => canon r
  | .evalUnaryCounted .., r => canon r
  | .evalBinaryCounted .., r => canon r
  | .evalComparisonCounted .., r => canon r
  | .evalComparisonLinksCounted .., r => canon r
  | .evalCounted .., r => canon r

/-! ## Transfer through the fuel core and to production -/

/-- The contract every call of an answer `rec` keeps. -/
def RecCanon (rec : EvalRec) : Prop := ∀ c, CallPreC c → CSound (rec c) (CallPostC c)

/-- **THE PER-BODY OBLIGATION**: every evaluator body keeps the call contract whenever its
    recursive answer does. (`CanonicalValuesBodies.evalStep_canon` proves it.) -/
def BodyCanon : Prop := ∀ rec : EvalRec, RecCanon rec → RecCanon (evalStep rec)

/-- The completed part of fuel `n` keeps the contract: where `evalFuel n` completes, by the
    induction hypothesis; elsewhere it stops at once with the entry state and an error. -/
theorem completedPart_canon (n : Nat)
    (ih : ∀ c s, Completes (evalFuel n c) s → CInv s → CallPreC c →
      CInv ((evalFuel n c).runState s).2 ∧
        ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPostC c x) :
    RecCanon (completedPart n) := by
  intro c pc s vs
  by_cases hc : Completes (evalFuel n c) s
  · simp only [completedPart, ite_eq_left hc]
    exact ih c s hc vs pc
  · simp only [completedPart, ite_eq_right hc]
    exact ⟨vs, fun _ h => by cases h⟩

/-- **TRANSFER (completed fuel runs).** Under the per-body obligation, every completed run of the
    total core at every fuel, from a `CInv` state and canonical inputs, ends in a `CInv` state
    with a canonical result. -/
theorem canon_transfer (hbody : BodyCanon) :
    ∀ n c s, Completes (evalFuel n c) s → CInv s → CallPreC c →
      CInv ((evalFuel n c).runState s).2 ∧
        ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPostC c x := by
  intro n
  induction n with
  | zero => intro c s hc; exact absurd rfl hc
  | succ n ih =>
    intro c s hc vs pc
    have hpart := completedPart_canon n ih
    have hstep := evalStep_monotone _ _ (evalFuel_approx_completedPart n) c s
    have hne := (evalFuel_completes_iff (n + 1) c s).1 hc
    rw [evalFuel_succ] at hne ⊢
    by_cases hraw : ((evalStep (evalFuel n) c).runState s).1 = .error .fuelExhausted
    · rw [normalize_of_incomplete _ s hraw] at hne; exact absurd rfl hne
    · rw [normalize_of_complete _ s hraw]
      rcases hstep with hi | he
      · exfalso; apply hraw; unfold EvalM.IsIncompleteAt at hi; rw [hi]
      · rw [he]; exact hbody _ hpart c pc s vs

/-- **PRODUCTION.** Every production operation `evalUnbounded c` keeps the contract on EVERY
    outcome: a completed run is a completed core run at some fuel (`production_completes_iff`); a
    non-completing one returns its entry state (`production_incomplete_state`). -/
theorem production_canon (hbody : BodyCanon) (c : EvalCall) (pc : CallPreC c) :
    CSound (evalUnbounded c) (CallPostC c) := by
  intro s vs
  by_cases hc : ProductionCompletes (evalUnbounded c) s
  · obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
    rw [← hr]
    exact canon_transfer hbody m c s hm vs pc
  · rw [production_incomplete_state c s hc]
    exact ⟨vs, fun _ h => by cases h⟩

/-- The production answer keeps the contract (the `RecCanon` form). -/
theorem production_recCanon (hbody : BodyCanon) : RecCanon evalUnbounded :=
  fun c pc => production_canon hbody c pc

end KatLang.CanonicalValues
