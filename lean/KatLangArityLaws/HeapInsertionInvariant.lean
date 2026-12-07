import KatLangArityLaws.HeapInsertionCalleeRecords
import KatLangArityLaws.HeapInsertionConsumerExits
import KatLangArityLaws.HeapInsertionCellsBorn

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The state invariant of the heap insertion, and what production keeps of it (ledger E-18.11)

The `.Algorithm` bridges (`PlanAlgorithmBridge.lean`) and the collection-builtin fragments of the per-body
insertion obligation (`HeapInsertionBinderExits.lean`, `HeapInsertionPendingStages.lean`,
`HeapInsertionConsumerExits.lean`) are stated relative to an invariant `P` of the production state, of which
they ask:

* `P` implies `HeapInsertion.Frame base plan`: the plan cell lies below the insertion base, the heap reaches
  the base, and production holds no callee record for the plan cell (`PlanAlgorithmBridge.Unrecorded`);
* `P` implies `PlanAlgorithmBridge.PlanCallees`: a recorded callee belongs to a written invocation;
* `P` does not constrain the input records (`HeapInsertionBinderExits.CellInputsBlind`);
* `P` survives the consumer's own allocations (`HeapInsertionConsumerExits.ConsumerAdmissible`);
* `P` is kept by the production runs of the call domain (`PlanConservativity.BodyKeeps`).

THE INVARIANT is `Framed base plan`: `Frame base plan` and `PlanCallees`, nothing else. This module proves:

1. **The closure facts** (§ 3): `Framed` implies both facts by definition, places the base within the heap
   (`Framed.base_le`), is blind to the input records (`cellInputsBlind_framed`), and survives every push of a
   cell without a callee record (`framed_push`), hence the consumer's allocations
   (`consumerAdmissible_framed`). It is NOT closed under arbitrary pushes (`not_pushClosed_framed`).
2. **WHOLE-RUN, with no premise** (§ 4): every production operation and every completed fuel run relates its
   entry heap to its exit heap by `RecHeapKept` (`evalUnbounded_recorded`, `evalFuel_recorded`): every cell
   stays at its address with its suspension, a callee record present at the entry is the same at the exit, a
   record made during the run sits on a written invocation, and every cell allocated during the run satisfies
   the `PlanCallees` clause. So `PlanCallees` and the base bound are kept by every production operation
   (`planCallees_production`, `base_le_production`), every request of a run is entered in a state related to
   the run's entry state (`history_recorded`), and every request of every public run is entered in a state
   satisfying `PlanCallees` (`public_entries_planCallees`).
3. **THE REDUCTION** (§ 4): from a state of `Framed base plan`, a production operation ends in
   `Framed base plan` exactly when it ends with the plan cell unrecorded (`framed_iff_unrecorded`,
   `keeps_framed_production`, `keeps_framed_fuel`). Preservation of the invariant is preservation of
   `Unrecorded plan`.
4. **PER BODY** (§ 5): the 68 requests of `CalleeRecords.RecordFree` keep every heap predicate closed under
   callee-less pushes and frame writes whenever their recursive answers do (`keeps_of_recordFree`), in
   `PlanConservativity.Keeps`' own form; in particular they keep `Framed base plan`
   (`framed_bodyKeepsAt`). Both calls of a collection builtin, the binder and the consumer, are among them
   (`collection_recordFree`). On a call domain closed under the recursive requests of its record-free bodies,
   `bodyKeeps_framed_iff` reduces `BodyKeeps` to the remaining bodies in that domain. The collection
   fragments of the insertion obligation hold at the invariant with their
   state premises discharged (`collection_bodyInsertedAt_framed`, `bind_bodyInsertedAt_born_framed`).
5. **THE OTHER 14 BODIES** reach `NeedPlan.calleeCell` in their own code. In relational form the intrinsic
   records at the plan its receiver VALUE names and the VALUE demand at its own cell
   (`algorithmOfValue_unrecorded`, `demandNeedRecursive_unrecorded`); the remaining target is the plan a
   receiver VALUE or a loop adapter names. An answer can return such a reference while preserving every state predicate.
6. **THE BRIDGES** (§ 6): `PlanCallees` at the tail entries follows from `PlanCallees` on the entry domain
   (`tail_entries_planCallees`); the transfer from the per-body insertion obligation takes its keeping premise
   at fuel level (`simulates_production_of_keeps`, `inserted_production_framed`), where it is the preservation
   of `Unrecorded plan` alone.
7. **THE INVARIANT IS PRODUCTION-REACHABLE** (§ 7): it holds at every flight whose state satisfies `PlanCallees`
   (`framed_at_flight`), hence at every request of every public run, at the state's own heap size and each
   cell without a callee record (`public_entries_framed`). The four written forms of the bridge from an
   invariant hold at it with `P` at the flight, `P → Frame` and `P → PlanCallees` discharged
   (`algorithm_bridge_dot_framed`, `algorithm_bridge_grouped_framed`, `algorithm_bridge_dot_param_framed`,
   `algorithm_bridge_grouped_param_framed`): they keep the flight facts, the insertion contract and the
   preservation of `Unrecorded`.

NOT proved here, and not a consequence: that a production run from a reachable flight state keeps
`Unrecorded plan`. A run that decodes the plan cell's own reference records its callee
(`PlanAlgorithmBridge.self_reference_records_callee`); excluding that is a contract on the VALUES recursive
answers return. Keeping `Framed` alone places no restriction on those values (ledger E-18.3, E-18.4;
`HeapInsertionInvariantGuards.lean` refutes the state-only form at the link VALUE). The per-body keeping
statement of § 5 is conditional on the recursive answers; only § 4 is a whole-run theorem. The retained-collector
probe's fuel bound (`HeapInsertionProbeSettles.lean`) and the numeric private paths
(`HeapInsertionPrivatePaths.lean`) are separate premises and are unchanged.
-/

namespace KatLang.HeapInsertionInvariant

open KatLang.HeapInsertion (Frame Insertion embed)
open KatLang.PlanAlgorithmBridge (PlanCallees Unrecorded KeepsOn After Simulates BodySimulates BodyInserted
  simulates_normalize)
open KatLang.PlanConservativity (Keeps PushClosed)
open KatLang.CalleeRecords (Records Disc RecordFree recordsCallee evalStep_disc_of_recordFree evalFuel_disc
  evalUnbounded_disc)
open KatLang.EvaluatorDialogue
open KatLang.HeapInsertionCellsBorn (Contract Asks override override_at override_off asks_or_stops PublicEntry
  public_entry)
open KatLang.HeapInsertionBinderExits (CellInputsBlind BinderCalls ProbeFuel isIncomplete_eq_false)
open KatLang.HeapInsertionConsumerExits (ConsumerAdmissible ConsumerCalls collection_bodyInsertedAt)
open KatLang.HeapInsertionPendingStages (BodyInsertedAt)
open KatLang.RecursiveMapWholeRead (matAlloc)

/-! ## 1. The relation that tracks callee records -/

/-- **What one cell keeps across a computation**: its suspension; a callee record it had; and, when it had
    none, any record made is permitted (`w`) and the cell is a written invocation. -/
structure RecKept (w : Prop) (c c' : NeedCell) : Prop where
  suspension : c'.suspension = c.suspension
  kept : ∀ k, c.callee = some k → c'.callee = some k
  fresh : c.callee = none → c'.callee.isSome → w ∧ (NeedPlan.ofSuspension? c.suspension).isSome

theorem RecKept.refl (w : Prop) (c : NeedCell) : RecKept w c c :=
  ⟨rfl, fun _ h => h, fun hn hs => by rw [hn] at hs; cases hs⟩

theorem RecKept.trans {w : Prop} {c d e : NeedCell} (h1 : RecKept w c d) (h2 : RecKept w d e) : RecKept w c e where
  suspension := h2.suspension.trans h1.suspension
  kept := fun k h => h2.kept k (h1.kept k h)
  fresh := fun hn hs => by
    cases hd : d.callee with
    | none =>
      have h := h2.fresh hd hs
      exact ⟨h.1, by rw [← h1.suspension]; exact h.2⟩
    | some k => exact h1.fresh hn (by rw [hd]; rfl)

/-- **The entry heap `h` and the exit heap `h'` of a computation that writes callee records only where `W`
    permits.** Every cell of `h` is still at its address, `RecKept`; and every cell `h'` holds beyond `h`
    satisfies the `PlanCallees` clause: a callee record sits on a written invocation. -/
def RecHeapKept (W : Nat → Prop) (h h' : Array NeedCell) : Prop :=
  (∀ a c, h[a]? = some c → ∃ c', h'[a]? = some c' ∧ RecKept (W a) c c') ∧
    ∀ a c', h.size ≤ a → h'[a]? = some c' → c'.callee.isSome → (NeedPlan.ofSuspension? c'.suspension).isSome

theorem RecHeapKept.refl (W : Nat → Prop) (h : Array NeedCell) : RecHeapKept W h h :=
  ⟨fun _ c hc => ⟨c, hc, RecKept.refl _ c⟩, fun _ _ ha hc' _ => absurd (valid_of_get hc') (Nat.not_lt.mpr ha)⟩

theorem RecHeapKept.trans {W : Nat → Prop} {h1 h2 h3 : Array NeedCell} (k1 : RecHeapKept W h1 h2)
    (k2 : RecHeapKept W h2 h3) : RecHeapKept W h1 h3 := by
  refine ⟨fun a c hc => ?_, fun a c'' ha hc'' hs => ?_⟩
  · obtain ⟨d, hd, kd⟩ := k1.1 a c hc
    obtain ⟨e, he, ke⟩ := k2.1 a d hd
    exact ⟨e, he, kd.trans ke⟩
  · by_cases hlt : a < h2.size
    · -- a cell of `h2` allocated after `h1`
      have hd : h2[a]? = some h2[a] := Array.getElem?_eq_getElem hlt
      obtain ⟨e, he, ke⟩ := k2.1 a _ hd
      have hee : e = c'' := Option.some.inj (he.symm.trans hc'')
      subst hee
      rw [ke.suspension]
      cases hcal : (h2[a]).callee with
      | some k => exact k1.2 a _ ha hd (by rw [hcal]; rfl)
      | none => exact (ke.fresh hcal hs).2
    · exact k2.2 a c'' (Nat.le_of_not_lt hlt) hc'' hs

/-- An allocation: the pushed cell holds no callee record. -/
theorem RecHeapKept.push (W : Nat → Prop) (h : Array NeedCell) (c : NeedCell) (hc : c.callee = none) :
    RecHeapKept W h (h.push c) := by
  refine ⟨fun a d hd => ⟨d, ?_, RecKept.refl _ d⟩, fun a c' ha hc' hs => ?_⟩
  · rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (valid_of_get hd))]
    exact hd
  · rw [Array.getElem?_push] at hc'
    by_cases hsz : a = h.size
    · rw [ite_eq_left hsz] at hc'
      have hcc : c = c' := Option.some.inj hc'
      subst hcc
      rw [hc] at hs
      cases hs
    · rw [ite_eq_right hsz] at hc'
      exact absurd (valid_of_get hc') (Nat.not_lt.mpr ha)

/-- A write at one address that keeps the cell's suspension and callee record. -/
theorem RecHeapKept.frame (W : Nat → Prop) (h : Array NeedCell) (a : Nat) (g : NeedCell → NeedCell)
    (hs : ∀ c, (g c).suspension = c.suspension) (hc : ∀ c, (g c).callee = c.callee) :
    RecHeapKept W h (h.modify a g) := by
  refine ⟨fun b d hd => ?_, fun b c' hb hc' _ => ?_⟩
  · by_cases hab : a = b
    · subst hab
      refine ⟨g d, by rw [modify_get, ite_eq_left rfl, hd]; rfl, hs d, fun k h => by rw [hc d]; exact h,
        fun hn hsome => ?_⟩
      rw [hc d, hn] at hsome
      cases hsome
    · exact ⟨d, by rw [modify_get, ite_eq_right hab]; exact hd, RecKept.refl _ d⟩
  · have hlt := valid_of_get hc'
    rw [Array.size_modify] at hlt
    exact absurd hlt (Nat.not_lt.mpr hb)

/-- **The callee record** of a cell that was an unrecorded written invocation in the entry heap `h0`, at a
    permitted address, over any heap `h1` the computation has reached from `h0`. -/
theorem RecHeapKept.record {W : Nat → Prop} {h0 h1 : Array NeedCell} (a k : Nat) (c0 : NeedCell)
    (hc0 : h0[a]? = some c0) (hnone : c0.callee = none)
    (hplan : (NeedPlan.ofSuspension? c0.suspension).isSome) (hW : W a) (k01 : RecHeapKept W h0 h1) :
    RecHeapKept W h0 (h1.modify a (fun c => { c with callee := some k })) := by
  refine ⟨fun b d hd => ?_, fun b c' hb hc' hsome => ?_⟩
  · obtain ⟨d1, hd1, kd⟩ := k01.1 b d hd
    by_cases hab : a = b
    · subst hab
      have hdd : c0 = d := Option.some.inj (hc0.symm.trans hd)
      subst hdd
      refine ⟨{ d1 with callee := some k }, by rw [modify_get, ite_eq_left rfl, hd1]; rfl, kd.suspension,
        fun k' h => ?_, fun _ _ => ⟨hW, hplan⟩⟩
      rw [hnone] at h
      cases h
    · exact ⟨d1, by rw [modify_get, ite_eq_right hab]; exact hd1, kd⟩
  · have hne : a ≠ b := fun h => by
      subst h
      exact absurd (valid_of_get hc0) (Nat.not_lt.mpr hb)
    rw [modify_get, ite_eq_right hne] at hc'
    exact k01.2 b c' hb hc' hsome

/-- `RecHeapKept W` meets the interface of `HeapInsertionCalleeRecords.lean`, with `W` as its permission. -/
instance (W : Nat → Prop) : Records (RecHeapKept W) W where
  refl := RecHeapKept.refl W
  trans := RecHeapKept.trans
  push := RecHeapKept.push W
  frame := fun h a g hs hc _ => RecHeapKept.frame W h a g hs hc
  stateWrite := fun h a _ _ => RecHeapKept.frame W h a _ (fun _ => rfl) (fun _ => rfl)
  record := RecHeapKept.record

/-! ## 2. What the relation carries -/

/-- The exit heap is at least as long. -/
theorem RecHeapKept.size_le {W : Nat → Prop} {h h' : Array NeedCell} (k : RecHeapKept W h h') :
    h.size ≤ h'.size := by
  rcases Nat.eq_zero_or_pos h.size with h0 | hpos
  · omega
  · have hlt : h.size - 1 < h.size := by omega
    obtain ⟨c', hc', _⟩ := k.1 (h.size - 1) h[h.size - 1] (Array.getElem?_eq_getElem hlt)
    have := valid_of_get hc'
    omega

/-- A callee record present at entry has the same value at exit. -/
theorem RecHeapKept.callee_kept {W : Nat → Prop} {h h' : Array NeedCell} (k : RecHeapKept W h h') {a x : Nat}
    {c : NeedCell} (hc : h[a]? = some c) (hx : c.callee = some x) :
    ∃ c', h'[a]? = some c' ∧ c'.callee = some x := by
  obtain ⟨c', hc', kc⟩ := k.1 a c hc
  exact ⟨c', hc', kc.kept x hx⟩

/-- **`PlanCallees` is carried**: by the cells of the entry heap, whose new records sit on written invocations,
    and by the cells allocated since. -/
theorem planCallees_of_recorded {W : Nat → Prop} {s t : EvalState} (k : RecHeapKept W s.needs t.needs)
    (hs : PlanCallees s) : PlanCallees t := by
  intro b cell hb hsome
  by_cases hlt : b < s.needs.size
  · have hsb : s.needs[b]? = some s.needs[b] := Array.getElem?_eq_getElem hlt
    obtain ⟨c', hc', kc⟩ := k.1 b _ hsb
    have hcc : c' = cell := Option.some.inj (hc'.symm.trans hb)
    subst hcc
    rw [kc.suspension]
    cases hcal : (s.needs[b]).callee with
    | some x => exact hs b _ hsb (by rw [hcal]; rfl)
    | none => exact (kc.fresh hcal hsome).2
  · exact k.2 b cell (Nat.le_of_not_lt hlt) hb hsome

/-- **`Unrecorded plan` is carried** when the relation does not permit a record at the plan cell, a cell of
    the entry heap. -/
theorem unrecorded_of_recorded {W : Nat → Prop} {s t : EvalState} {plan : Nat}
    (k : RecHeapKept W s.needs t.needs) (hW : ¬ W plan) (hlt : plan < s.needs.size) (hs : Unrecorded plan s) :
    Unrecorded plan t := by
  have hsp : s.needs[plan]? = some s.needs[plan] := Array.getElem?_eq_getElem hlt
  obtain ⟨c', hc', kc⟩ := k.1 plan _ hsp
  unfold Unrecorded at hs ⊢
  rw [hsp] at hs
  rw [hc']
  have hnone : (s.needs[plan]).callee = none := hs
  show c'.callee = none
  cases hcal : c'.callee with
  | none => rfl
  | some x => exact absurd (kc.fresh hnone (by rw [hcal]; rfl)).1 hW

/-- **`Frame` is carried** when the relation does not permit a record at the plan cell. -/
theorem frame_of_recorded {W : Nat → Prop} {s t : EvalState} {base plan : Nat}
    (k : RecHeapKept W s.needs t.needs) (hW : ¬ W plan) (hs : Frame base plan s) : Frame base plan t :=
  ⟨hs.1, Nat.le_trans hs.2.1 k.size_le, unrecorded_of_recorded k hW (Nat.lt_of_lt_of_le hs.1 hs.2.1) hs.2.2⟩

/-! ## 3. The invariant and its closure facts -/

/-- **THE STATE INVARIANT OF THE HEAP INSERTION** at base `base` and plan cell `plan`: the insertion frame
    (the plan cell below the base, the base within the heap, no callee record for the plan cell) and
    `PlanCallees`. It reads the heap alone, and of the heap only its size and each cell's suspension and
    callee record. -/
def Framed (base plan : Nat) (s : EvalState) : Prop := Frame base plan s ∧ PlanCallees s

theorem Framed.frame {base plan : Nat} {s : EvalState} (h : Framed base plan s) : Frame base plan s := h.1

theorem Framed.planCallees {base plan : Nat} {s : EvalState} (h : Framed base plan s) : PlanCallees s := h.2

/-- The insertion base lies within the heap. -/
theorem Framed.base_le {base plan : Nat} {s : EvalState} (h : Framed base plan s) : base ≤ s.needs.size := h.1.2.1

theorem Framed.unrecorded {base plan : Nat} {s : EvalState} (h : Framed base plan s) : Unrecorded plan s := h.1.2.2

/-- The invariant reads the heap alone. -/
theorem framed_of_needs {base plan : Nat} {s t : EvalState} (h : t.needs = s.needs) (hs : Framed base plan s) :
    Framed base plan t := by
  unfold Framed Frame PlanCallees at *
  rw [h]
  exact hs

/-- The invariant across a computation that records no callee at the plan cell. -/
theorem framed_of_recorded {W : Nat → Prop} {base plan : Nat} {s t : EvalState} (hs : Framed base plan s)
    (k : RecHeapKept W s.needs t.needs) (hW : ¬ W plan) : Framed base plan t :=
  ⟨frame_of_recorded k hW hs.1, planCallees_of_recorded k hs.2⟩

/-- **THE REDUCTION, at one pair of states**: across a computation that may record callees anywhere, the
    invariant is kept exactly when the plan cell is still unrecorded. -/
theorem framed_iff_unrecorded {W : Nat → Prop} {base plan : Nat} {s t : EvalState} (hs : Framed base plan s)
    (k : RecHeapKept W s.needs t.needs) : Framed base plan t ↔ Unrecorded plan t :=
  ⟨fun h => h.unrecorded,
    fun hu => ⟨⟨hs.1.1, Nat.le_trans hs.1.2.1 k.size_le, hu⟩, planCallees_of_recorded k hs.2⟩⟩

/-- **The invariant does not constrain the input records.** -/
theorem cellInputsBlind_framed (base plan : Nat) : CellInputsBlind (Framed base plan) :=
  fun _ _ hs => framed_of_needs rfl hs

/-- **The invariant survives every allocation**: a pushed cell holds no callee record. -/
theorem framed_push {base plan : Nat} {s : EvalState} (c : NeedCell) (hc : c.callee = none)
    (hs : Framed base plan s) : Framed base plan { s with needs := s.needs.push c } :=
  framed_of_recorded (W := fun _ => False) hs (RecHeapKept.push _ _ c hc) (fun h => h)

/-- **The invariant survives the consumer's own allocations**: the three cells of a top-level materialization
    and a Ready start. -/
theorem consumerAdmissible_framed (base plan : Nat) : ConsumerAdmissible (Framed base plan) where
  materialize s v hs _ := by
    refine framed_of_recorded (W := fun _ => False) hs ?_ (fun h => h)
    rw [KatLang.HeapInsertionPrivatePaths.matAlloc_needs]
    exact (RecHeapKept.push _ _ _ rfl).trans ((RecHeapKept.push _ _ _ rfl).trans (RecHeapKept.push _ _ _ rfl))
  ready _ _ hs := framed_push _ rfl hs

/-- A cell that holds a callee record without being a written invocation. -/
def strayCell : NeedCell := { suspension := .ready (.atom 0, 1), callee := some 0 }

/-- **The invariant is not closed under arbitrary pushes** (`PlanConservativity.PushClosed`, which the
    reference-exclusion predicates of E-18.2 fail too): a pushed cell may hold a callee record. The allocation
    premises it meets are the ones stated for cells the evaluator allocates. -/
theorem not_pushClosed_framed {base plan : Nat} {s : EvalState} (hs : Framed base plan s) :
    ¬ PushClosed (Framed base plan) := fun h => by
  have hpush := (h.1 s strayCell hs).2 s.needs.size strayCell (by simp) rfl
  cases hpush

/-! ## 4. Whole runs: what every production operation keeps, with no premise -/

/-- **EVERY PRODUCTION OPERATION** relates its entry heap to its exit heap, from every state and whatever its
    outcome: every cell stays at its address with its suspension, a callee record present at the entry is the
    same at the exit, a record made during the run sits on a written invocation, and every cell allocated
    during the run satisfies the `PlanCallees` clause. -/
theorem evalUnbounded_recorded (c : EvalCall) (s : EvalState) :
    RecHeapKept (fun _ => True) s.needs ((evalUnbounded c).runState s).2.needs :=
  evalUnbounded_disc (R := RecHeapKept (fun _ => True)) (fun _ => trivial) c s

/-- The same for every completed run of the total core, at every fuel. -/
theorem evalFuel_recorded (n : Nat) (c : EvalCall) (s : EvalState) (hc : Completes (evalFuel n c) s) :
    RecHeapKept (fun _ => True) s.needs ((evalFuel n c).runState s).2.needs :=
  evalFuel_disc (R := RecHeapKept (fun _ => True)) (fun _ => trivial) n c s hc

/-- **`PlanCallees` IS KEPT BY EVERY PRODUCTION OPERATION**, from every state and on every outcome. -/
theorem planCallees_production (c : EvalCall) (s : EvalState) (hs : PlanCallees s) :
    PlanCallees ((evalUnbounded c).runState s).2 :=
  planCallees_of_recorded (evalUnbounded_recorded c s) hs

theorem keeps_planCallees_production (c : EvalCall) : Keeps PlanCallees (evalUnbounded c) :=
  fun s hs _ => planCallees_production c s hs

theorem keeps_planCallees_fuel (n : Nat) (c : EvalCall) : Keeps PlanCallees (evalFuel n c) :=
  fun s hs hne => planCallees_of_recorded (evalFuel_recorded n c s ((evalFuel_completes_iff n c s).2 hne)) hs

/-- **THE INSERTION BASE STAYS WITHIN THE HEAP** across every production operation. -/
theorem base_le_production (c : EvalCall) (s : EvalState) {base : Nat} (hs : base ≤ s.needs.size) :
    base ≤ ((evalUnbounded c).runState s).2.needs.size :=
  Nat.le_trans hs (evalUnbounded_recorded c s).size_le

/-- A production operation preserves the value of each callee record already present at its entry. -/
theorem callee_kept_production (c : EvalCall) (s : EvalState) {a x : Nat} {cell : NeedCell}
    (hc : s.needs[a]? = some cell) (hx : cell.callee = some x) :
    ∃ cell', ((evalUnbounded c).runState s).2.needs[a]? = some cell' ∧ cell'.callee = some x :=
  (evalUnbounded_recorded c s).callee_kept hc hx

/-- **THE REDUCTION, for production**: from a state of the invariant, a production operation ends in the
    invariant exactly when it ends with the plan cell unrecorded. -/
theorem framed_production_iff {base plan : Nat} (c : EvalCall) (s : EvalState) (hs : Framed base plan s) :
    Framed base plan ((evalUnbounded c).runState s).2 ↔ Unrecorded plan ((evalUnbounded c).runState s).2 :=
  framed_iff_unrecorded hs (evalUnbounded_recorded c s)

/-- **Keeping the invariant IS keeping `Unrecorded plan`**, for every production operation. -/
theorem keeps_framed_production {base plan : Nat} (c : EvalCall)
    (hu : KeepsOn (Framed base plan) (Unrecorded plan) (evalUnbounded c)) :
    Keeps (Framed base plan) (evalUnbounded c) :=
  fun s hs hne => (framed_production_iff c s hs).2 (hu s hs hne)

/-- The same at every fuel. -/
theorem keeps_framed_fuel {base plan : Nat} (n : Nat) (c : EvalCall)
    (hu : KeepsOn (Framed base plan) (Unrecorded plan) (evalFuel n c)) :
    Keeps (Framed base plan) (evalFuel n c) :=
  fun s hs hne =>
    (framed_iff_unrecorded hs (evalFuel_recorded n c s ((evalFuel_completes_iff n c s).2 hne))).2 (hu s hs hne)

/-! ### Request entries

The relation at exits says nothing of the states in which a run's requests are ENTERED. Those are related to
the run's entry state too: a request entered in an unrelated state could be answered incomplete in that very
state, and the body would return it — contradicting the body's own relation. -/

/-- Along answers that agree with `rec'` wherever a request is made inside `P`, a dialogue whose requests along
    `rec` are made inside `P` runs the same. -/
theorem run_congr_of_asks {rec rec' : EvalRec} {P : EvalCall → EvalState → Prop}
    (hagree : ∀ c s, P c s → (rec' c).runState s = (rec c).runState s) {α : Type} :
    ∀ d : Dialogue α, Asks rec P d → d.run rec' = d.run rec
  | .done _, _ => rfl
  | .ask c s k, h => by
    simp only [Dialogue.run, hagree c s h.1]
    split
    · rfl
    · rename_i hinc
      exact run_congr_of_asks hagree _ (h.2 (Bool.eq_false_iff.mpr hinc))

open Classical in
/-- `rec`, answering incomplete in the entry state wherever `G` fails. -/
noncomputable def guarded (G : EvalState → Prop) (rec : EvalRec) : EvalRec := fun c =>
  ⟨fun s => if G s then (rec c).runState s else (.error .fuelExhausted, s)⟩

theorem guarded_on {G : EvalState → Prop} (rec : EvalRec) (c : EvalCall) {s : EvalState} (h : G s) :
    (guarded G rec c).runState s = (rec c).runState s := by
  simp [guarded, h]

theorem guarded_off {G : EvalState → Prop} (rec : EvalRec) (c : EvalCall) {s : EvalState} (h : ¬ G s) :
    (guarded G rec c).runState s = (.error .fuelExhausted, s) := by
  simp [guarded, h]

/-- The request contract of the relation from a root heap `root`: a request is entered in a state related to
    the root, and its answer ends in a state related to its entry. -/
def recordedContract (root : Array NeedCell) : Contract where
  Pre _ s := RecHeapKept (fun _ => True) root s.needs
  Post _ s r := RecHeapKept (fun _ => True) s.needs r.2.needs

/-- **Every body keeps the contract of the relation**, whenever its recursive answer keeps it on the states
    related to the root. -/
theorem recordedContract_body (root : Array NeedCell) : (recordedContract root).Body := by
  intro rec hrec c s _ hpre
  let G : EvalState → Prop := fun t => RecHeapKept (fun _ => True) root t.needs
  have hdisc : ∀ r : EvalRec, (∀ c' t, G t → RecHeapKept (fun _ => True) t.needs ((r c').runState t).2.needs) →
      ∀ c', Disc (RecHeapKept (fun _ => True)) (guarded G r c') := by
    intro r hr c' t
    by_cases hg : G t
    · rw [guarded_on r c' hg]
      exact hr c' t hg
    · rw [guarded_off r c' hg]
      exact RecHeapKept.refl _ _
  have hstep : ∀ r : EvalRec, (∀ c', Disc (RecHeapKept (fun _ => True)) (r c')) →
      RecHeapKept (fun _ => True) s.needs ((evalStep r c).runState s).2.needs :=
    fun r hr => KatLang.CalleeRecords.evalStep_disc r hr (fun _ => trivial) c s
  -- every request of the body along the guarded answer is made in a state related to the root
  have hasks : Asks (guarded G rec) (fun _ t => G t) (body c s) := by
    rcases asks_or_stops (guarded G rec) (fun _ t => G t) (body c s) with ok | ⟨c₀, s₀, hn, hrun⟩
    · exact ok
    · exfalso
      apply hn
      have hover : ∀ c', Disc (RecHeapKept (fun _ => True)) (override (guarded G rec) c₀ s₀ s₀ c') := by
        intro c' t
        by_cases hat : c' = c₀ ∧ t = s₀
        · obtain ⟨rfl, rfl⟩ := hat
          rw [override_at]
          exact RecHeapKept.refl _ _
        · rw [override_off _ _ _ _ _ _ hat]
          exact hdisc rec hrec c' t
      have hrel := hstep _ hover
      rw [← body_run, hrun s₀] at hrel
      exact RecHeapKept.trans hpre hrel
  have hrun : (evalStep (guarded G rec) c).runState s = (evalStep rec c).runState s := by
    rw [← body_run, ← body_run]
    exact (run_congr_of_asks (rec := guarded G rec) (rec' := rec) (P := fun _ t => G t)
      (fun c' t hg => (guarded_on rec c' hg).symm) (body c s) hasks).symm
  have hrel := hstep _ (hdisc rec hrec)
  rw [hrun] at hrel
  exact hrel

/-- Every request entry, and the exit of a completed fuel run, contains the root's cells with their
    original suspensions and any callee records already present at the root. Each later cell satisfies
    the `PlanCallees` clause at that observation. -/
theorem history_recorded (n : Nat) (c : EvalCall) (s : EvalState) :
    (∀ e ∈ (history (fun _ _ => false) n c s).entries, RecHeapKept (fun _ => True) s.needs e.state.needs) ∧
      (Completes (evalFuel n c) s → RecHeapKept (fun _ => True) s.needs ((evalFuel n c).runState s).2.needs) :=
  (recordedContract s.needs).history_entries (recordedContract_body s.needs)
    (fun _ t _ => ⟨{ t with needs := t.needs.push strayCell }, fun h => by
      have hstray := h.2 t.needs.size strayCell (Nat.le_refl _) (by simp) rfl
      cases hstray⟩)
    (fun _ _ _ => RecHeapKept.refl _ _) n c s (RecHeapKept.refl _ _)

/-- **`PlanCallees` AND THE INVARIANT'S INDUCTIVE PART AT EVERY REQUEST OF A RUN** from a state that has
    them. -/
theorem history_planCallees (n : Nat) (c : EvalCall) (s : EvalState) (hs : PlanCallees s) :
    ∀ e ∈ (history (fun _ _ => false) n c s).entries, PlanCallees e.state ∧ s.needs.size ≤ e.state.needs.size :=
  fun e he =>
    ⟨planCallees_of_recorded ((history_recorded n c s).1 e he) hs, ((history_recorded n c s).1 e he).size_le⟩

/-- The empty state satisfies `PlanCallees`: it holds no cell. -/
theorem planCallees_empty : PlanCallees EvalState.empty := fun _ _ h => by simp [EvalState.empty] at h

/-- **`PlanCallees` AT EVERY REQUEST OF EVERY PUBLIC RUN.** Every public program, with its actual root-row
    input facts, from the empty state: the wrapper refuses before its first request, or every request the run
    makes, at every fuel, is entered in a state satisfying `PlanCallees`. No premise remains. -/
theorem public_entries_planCallees (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries, PlanCallees e.state := by
  rcases public_entry program rows with ⟨err, he⟩ | ⟨root, k, _, _, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  · exact .inr ⟨root, k, fun rec => he rec _,
      fun n e hmem => (history_planCallees n root EvalState.empty planCallees_empty e hmem).1⟩

/-! ## 5. Per body -/

/-- A heap predicate closed under what a record-free body writes: the push of a cell without a callee record
    and a write at one address that keeps the cell's suspension and callee record. -/
class FrameClosed (PH : Array NeedCell → Prop) : Prop where
  push : ∀ h (c : NeedCell), c.callee = none → PH h → PH (h.push c)
  frame : ∀ h a (g : NeedCell → NeedCell), (∀ c, (g c).suspension = c.suspension) →
    (∀ c, (g c).callee = c.callee) → PH h → PH (h.modify a g)

/-- "`PH` at the entry heap gives `PH` at the exit heap", as a heap relation. -/
def Keeping (PH : Array NeedCell → Prop) (h h' : Array NeedCell) : Prop := PH h → PH h'

/-- The relation of a frame-closed predicate meets the interface with the EMPTY permission: it is kept by the
    bodies that write no callee record, and no statement is made of the others. -/
instance (PH : Array NeedCell → Prop) [FrameClosed PH] : Records (Keeping PH) (fun _ => False) where
  refl := fun _ h => h
  trans := fun k1 k2 h => k2 (k1 h)
  push := fun h c hc => FrameClosed.push h c hc
  frame := fun h a g hs hc _ => FrameClosed.frame h a g hs hc
  stateWrite := fun h a _ _ => FrameClosed.frame h a _ (fun _ => rfl) (fun _ => rfl)
  record := fun _ _ _ _ _ _ hW _ => hW.elim

/-- `rec`, with its incomplete answers stopping in their entry state. -/
def stay (rec : EvalRec) : EvalRec := fun c =>
  ⟨fun s => if ((rec c).runState s).1.isIncomplete then (.error .fuelExhausted, s) else (rec c).runState s⟩

/-- A dialogue that completes along `rec` runs the same along `stay rec`: no incomplete answer was met. -/
theorem run_stay (rec : EvalRec) {α : Type} :
    ∀ d : Dialogue α, (d.run rec).1.isIncomplete = false → d.run (stay rec) = d.run rec
  | .done _, _ => rfl
  | .ask c s k, h => by
    simp only [Dialogue.run] at h ⊢
    by_cases hinc : ((rec c).runState s).1.isIncomplete = true
    · rw [ite_eq_left hinc] at h
      cases h
    · have hst : (stay rec c).runState s = (rec c).runState s := by
        simp only [stay, hinc]
        rfl
      rw [ite_eq_right hinc] at h
      rw [hst, ite_eq_right hinc, ite_eq_right hinc]
      exact run_stay rec _ h

/-- **A RECORD-FREE BODY KEEPS EVERY FRAME-CLOSED HEAP PREDICATE** whenever its recursive answers keep it, in
    `PlanConservativity.Keeps`' own form: the per-body keeping obligation `BodyKeeps` at one of the 68 requests
    of `RecordFree`, for recursive answers that keep the predicate on every call. -/
theorem keeps_of_recordFree (PH : Array NeedCell → Prop) [FrameClosed PH] (rec : EvalRec)
    (hrec : ∀ c, Keeps (fun s => PH s.needs) (rec c)) (c : EvalCall) (hc : RecordFree c) :
    Keeps (fun s => PH s.needs) (evalStep rec c) := by
  intro s hs hne
  have hstay : ∀ c', Disc (Keeping PH) (stay rec c') := by
    intro c' t ht
    show PH ((stay rec c').runState t).2.needs
    by_cases hinc : ((rec c').runState t).1.isIncomplete = true
    · have hst : (stay rec c').runState t = (.error .fuelExhausted, t) := by simp only [stay, hinc]; rfl
      rw [hst]
      exact ht
    · have hst : (stay rec c').runState t = (rec c').runState t := by simp only [stay, hinc]; rfl
      rw [hst]
      refine hrec c' t ht (fun hfuel => hinc ?_)
      rw [hfuel]
      rfl
  have hkeep := evalStep_disc_of_recordFree (R := Keeping PH) (stay rec) hstay c hc s hs
  have hrun : (evalStep (stay rec) c).runState s = (evalStep rec c).runState s := by
    rw [← body_run, ← body_run]
    refine run_stay rec (body c s) ?_
    rw [body_run]
    exact isIncomplete_eq_false hne
  rw [hrun] at hkeep
  exact hkeep

/-- The invariant as a predicate of the heap. -/
def FramedH (base plan : Nat) (h : Array NeedCell) : Prop := Framed base plan { needs := h }

theorem framed_iff_heap (base plan : Nat) (s : EvalState) : Framed base plan s ↔ FramedH base plan s.needs :=
  ⟨framed_of_needs rfl, framed_of_needs rfl⟩

instance (base plan : Nat) : FrameClosed (FramedH base plan) where
  push := fun h c hc hs =>
    framed_of_recorded (W := fun _ => False) (s := { needs := h }) (t := { needs := h.push c }) hs
      (RecHeapKept.push _ _ c hc) (fun x => x)
  frame := fun h a g hsusp hcal hs =>
    framed_of_recorded (W := fun _ => False) (s := { needs := h }) (t := { needs := h.modify a g }) hs
      (RecHeapKept.frame _ _ a g hsusp hcal) (fun x => x)

/-- **THE 68 RECORD-FREE BODIES KEEP THE INVARIANT** whenever their recursive answers do: the per-body keeping
    obligation of `Framed base plan` at every request of `RecordFree`. The premise speaks of the recursive
    answers on every call; it is not discharged for the 14 other requests, so this is no whole-run
    statement. -/
theorem framed_bodyKeepsAt (base plan : Nat) (rec : EvalRec) (hrec : ∀ c, Keeps (Framed base plan) (rec c))
    (c : EvalCall) (hc : RecordFree c) : Keeps (Framed base plan) (evalStep rec c) := by
  intro s hs hne
  have h := keeps_of_recordFree (FramedH base plan) rec
    (fun c' t ht hne' => (framed_iff_heap base plan _).1 (hrec c' t ((framed_iff_heap base plan t).2 ht) hne'))
    c hc s ((framed_iff_heap base plan s).1 hs) hne
  exact (framed_iff_heap base plan _).2 h

/-- On a domain closed under the requests of its record-free bodies, the outstanding cases of
    `BodyKeeps Q` are exactly its remaining bodies. Closure is needed because the induction
    hypothesis supplies recursive answers only on `Q`. -/
theorem bodyKeeps_framed_iff (Q : EvalCall → Prop) (base plan : Nat)
    (hclosed : ∀ (rec : EvalRec), (∀ q, Q q → Keeps (Framed base plan) (rec q)) →
      ∀ c, Q c → RecordFree c → ∀ s, Framed base plan s → Asks rec (fun q _ => Q q) (body c s)) :
    KatLang.PlanConservativity.BodyKeeps Q (Framed base plan) ↔
      ∀ (rec : EvalRec), (∀ q, Q q → Keeps (Framed base plan) (rec q)) →
        ∀ c, Q c → ¬ RecordFree c → Keeps (Framed base plan) (evalStep rec c) := by
  classical
  constructor
  · exact fun h rec hr c hc _ => h rec hr c hc
  · intro h rec hr c hq
    by_cases hc : RecordFree c
    · let safe : EvalRec := fun q => if Q q then rec q else EvalM.incomplete
      have hk : ∀ q, Keeps (Framed base plan) (safe q) := by
        intro q
        by_cases hq' : Q q
        · simpa only [safe, ite_eq_left hq'] using hr q hq'
        · simp only [safe, ite_eq_right hq']
          exact fun _ _ hne => absurd rfl hne
      intro s hs hne
      have heq : (evalStep safe c).runState s = (evalStep rec c).runState s := by
        rw [← body_run, ← body_run]
        exact run_congr_of_asks (rec := rec) (rec' := safe) (P := fun q _ => Q q)
          (fun q _ h => by simp only [safe, ite_eq_left h]) _ (hclosed rec hr c hq hc s hs)
      have keep := framed_bodyKeepsAt base plan safe hk c hc s hs
      rw [heq] at keep
      exact keep hne
    · exact h rec hr c hq hc

/-- In the collection branch of `applyBuiltinCounted`, only its consumer answer needs to keep `P`. -/
theorem collection_dispatch_keeps (P : EvalState → Prop) (rec : EvalRec) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (hmeta : sequenceBuiltinMetadata? b = some metadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hk : Keeps P (rec (.applyBuiltinCountedSequence b metadata args ctx env))) :
    Keeps P (evalStep rec (.applyBuiltinCounted b args ctx env)) := by
  rw [KatLang.HeapInsertionCellsBorn.applyBuiltinCounted_sequence rec b metadata hmeta]
  exact KatLang.PlanAlgorithmBridge.keeps_nested hk

/-- Both calls of a collection builtin are record-free: the binder and the consumer. -/
theorem collection_recordFree (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    RecordFree (.bindSequenceBuiltinArguments b metadata args ctx env) ∧
      RecordFree (.applyBuiltinCountedSequence b metadata args ctx env) :=
  ⟨rfl, rfl⟩

/-- **THE BINDER AND THE CONSUMER KEEP THE INVARIANT** whenever their recursive answers do. -/
theorem collection_bodyKeepsAt (base plan : Nat) (rec : EvalRec) (hrec : ∀ c, Keeps (Framed base plan) (rec c))
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    Keeps (Framed base plan) (evalStep rec (.bindSequenceBuiltinArguments b metadata args ctx env)) ∧
      Keeps (Framed base plan) (evalStep rec (.applyBuiltinCountedSequence b metadata args ctx env)) :=
  ⟨framed_bodyKeepsAt base plan rec hrec _ (collection_recordFree b metadata args ctx env).1,
    framed_bodyKeepsAt base plan rec hrec _ (collection_recordFree b metadata args ctx env).2⟩

/-- **A COLLECTION BUILTIN'S TWO FRAGMENTS OF THE INSERTION OBLIGATION, AT THE INVARIANT**
    (`HeapInsertionConsumerExits.collection_bodyInsertedAt` with `P := Framed base plan`): the frame, the
    consumer's allocations and the input records are discharged. What remains is the call domain and, for the
    binder, the fuel selection of its retained-collector probe. -/
theorem collection_bodyInsertedAt_framed (Q : EvalCall → Prop) (base count plan : Nat) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hQ : Q (.bindSequenceBuiltinArguments b metadata args ctx env))
    (hbinder : BinderCalls Q b metadata args ctx env) (hcalls : ConsumerCalls Q b metadata ctx env) :
    BodyInsertedAt Q (Framed base plan) base count plan (.bindSequenceBuiltinArguments b metadata args ctx env)
        (fun reco s => ProbeFuel reco b args count s) ∧
      BodyInsertedAt Q (Framed base plan) base count plan (.applyBuiltinCountedSequence b metadata args ctx env)
        (fun _ _ => True) :=
  collection_bodyInsertedAt Q (Framed base plan) base count plan b metadata args ctx env hQ hbinder hcalls
    (fun _ hs => hs.frame) (consumerAdmissible_framed base plan) (fun _ => cellInputsBlind_framed base plan)

/-- The binder's fragment at the invariant on every born state, for the evaluator's own recursive answers
    (`HeapInsertionProbeSettles.bind_bodyInsertedAt_production`): no fuel selection remains. -/
theorem bind_bodyInsertedAt_born_framed (Q : EvalCall → Prop) (base count plan : Nat) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hbinder : BinderCalls Q b metadata args ctx env) :
    BodyInsertedAt Q (Framed base plan) base count plan (.bindSequenceBuiltinArguments b metadata args ctx env)
      (fun reco s => KatLang.HeapInsertionProbeSettles.CellsBorn s ∧
        (reco = evalUnbounded ∨ ∃ n, reco = evalFuel n)) :=
  KatLang.HeapInsertionProbeSettles.bind_bodyInsertedAt_production Q (Framed base plan) base count plan b metadata
    args ctx env hbinder (fun _ hs => hs.base_le) (fun _ => cellInputsBlind_framed base plan)

/-! ### The recording bodies, in relational form -/

/-- **THE `.Algorithm` INTRINSIC AWAY FROM THE PLAN CELL.** Over a receiver VALUE that is not the plan cell's
    own reference, the intrinsic's body records no callee for the plan cell, whenever its recursive answers
    record none. The excluded value does record it (`PlanAlgorithmBridge.self_reference_records_callee`). -/
theorem algorithmOfValue_unrecorded (plan : Nat) (rec : EvalRec)
    (hrec : ∀ c, Disc (RecHeapKept (fun a => a ≠ plan)) (rec c)) (val : Result) (hval : val ≠ .callRef plan)
    (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc (RecHeapKept (fun a => a ≠ plan)) (evalStep rec (.algorithmOfValue val argsOpt ctx env)) :=
  KatLang.CalleeRecords.EvalBody.algorithmOfValue_disc_at rec hrec val argsOpt ctx env
    (fun a ha hap => hval (by rw [ha, hap]))

/-- **THE VALUE DEMAND AWAY FROM THE PLAN CELL.** The demand of another cell records no callee for the plan
    cell in its shell and its plan execution, whenever its recursive answers and the planned callee read
    (`EvalBody.plannedLinkCallable`) record none. The planned callee read decodes a receiver VALUE: its target
    is the open part. -/
theorem demandNeedRecursive_unrecorded (plan : Nat) (rec : EvalRec)
    (hrec : ∀ c, Disc (RecHeapKept (fun a => a ≠ plan)) (rec c)) (address : Nat) (haddr : address ≠ plan)
    (hproject : ∀ link, Disc (RecHeapKept (fun a => a ≠ plan)) (EvalBody.plannedLinkCallable rec link)) :
    Disc (RecHeapKept (fun a => a ≠ plan)) (evalStep rec (.demandNeedRecursive address)) :=
  KatLang.CalleeRecords.EvalBody.demandNeedRecursive_disc_at rec hrec address haddr hproject

/-- A computation that records no callee for the plan cell keeps the invariant, from every state. -/
theorem framed_of_disc {base plan : Nat} {α : Type} {m : EvalM α}
    (h : Disc (RecHeapKept (fun a => a ≠ plan)) m) (s : EvalState) (hs : Framed base plan s) :
    Framed base plan (m.runState s).2 :=
  framed_of_recorded hs (h s) (fun hne => hne rfl)

/-! ## 6. The bridges' premises -/

/-- **The production receiver read** relates its entry heap to its exit heap. -/
theorem receiverRead_recorded (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc (RecHeapKept (fun _ => True)) (invocationReceiverValue receiver ctx env) := by
  rw [KatLang.PlanRouteBridge.invocationReceiverValue_eq]
  refine Disc.bind (evalUnbounded_disc (fun _ => trivial) (.resolveDotReceiver? receiver ctx)) (fun alg? => ?_)
  cases alg? with
  | none =>
    refine Disc.withNestedMissingOutput ?_
    show Disc _ (evalUnbounded (.evalCounted receiver ctx env) >>= fun out => pure out.fst)
    exact Disc.bind (evalUnbounded_disc (fun _ => trivial) (.evalCounted receiver ctx env))
      (fun _ => KatLang.CalleeRecords.disc_pure _)
  | some g => exact evalUnbounded_disc (fun _ => trivial) (.referenceReceiverValue receiver g ctx env)

/-- **`PlanCallees` AT THE TAIL ENTRIES** (the premise `hentry` of every `.Algorithm` bridge, and `hplans` of
    the forms from an invariant) follows from `PlanCallees` on the entry domain: the receiver read keeps it. -/
theorem tail_entries_planCallees {E : EvalState → Prop} (receiver : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hE : ∀ s, E s → PlanCallees s) :
    ∀ v t, After E (invocationReceiverValue receiver ctx env) v t → PlanCallees t := by
  rintro v t ⟨s, hs, hr⟩
  have k := receiverRead_recorded receiver ctx env s
  rw [hr] at k
  exact planCallees_of_recorded k (hE s hs)

/-- The transfer of a simulation at every fuel, with its keeping premise taken at fuel level
    (`PlanAlgorithmBridge.simulates_fuel` takes it as the per-body obligation `BodyKeeps`). -/
theorem simulates_fuel_of_keeps (Q : EvalCall → Prop) (P : EvalState → Prop) (T : EvalState → EvalState)
    (κ : EvalCall → EvalCall) (R : (c : EvalCall) → Except Error c.Ret → Except Error (κ c).Ret → Prop)
    (hkeep : ∀ n c, Q c → Keeps P (evalFuel n c)) (hbody : BodySimulates Q P T κ R) :
    ∀ n c, Q c → Simulates P T (R c) (evalFuel n (κ c)) (evalFuel n c) := by
  intro n
  induction n with
  | zero =>
    intro c _ s _
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  | succ n ih =>
    intro c hq
    exact simulates_normalize P T (R c) _ _ (hbody _ _ (hkeep n) ih c hq)

/-- The transfer to production, with its keeping premise at fuel level. -/
theorem simulates_production_of_keeps (Q : EvalCall → Prop) (P : EvalState → Prop) (T : EvalState → EvalState)
    (κ : EvalCall → EvalCall) (R : (c : EvalCall) → Except Error c.Ret → Except Error (κ c).Ret → Prop)
    (hkeep : ∀ n c, Q c → Keeps P (evalFuel n c)) (hbody : BodySimulates Q P T κ R) (c : EvalCall) (hq : Q c) :
    Simulates P T (R c) (evalUnbounded (κ c)) (evalUnbounded c) := by
  intro s hP
  have hfuel := fun m => simulates_fuel_of_keeps Q P T κ R hkeep hbody m c hq s hP
  by_cases hc : ProductionCompletes (evalUnbounded c) s
  · obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
    have hne : ((evalFuel m c).runState s).1 ≠ .error .fuelExhausted := (evalFuel_completes_iff m c s).1 hm
    obtain ⟨hiff, hrun⟩ := hfuel m
    have hnep : ((evalFuel m (κ c)).runState (T s)).1 ≠ .error .fuelExhausted := fun hp => hne (hiff.1 hp)
    have hmp : Completes (evalFuel m (κ c)) (T s) := (evalFuel_completes_iff m (κ c) (T s)).2 hnep
    obtain ⟨hprod, hpc⟩ := (production_completes_iff (κ c) (T s) _).2 ⟨m, rfl, hmp⟩
    rw [hprod, ← hr]
    exact ⟨⟨fun hp => absurd hp hnep, fun ho => absurd ho hne⟩, fun _ => hrun hne⟩
  · have hs := production_incomplete_state c s hc
    have hcp : ¬ ProductionCompletes (evalUnbounded (κ c)) (T s) := by
      intro hcp
      obtain ⟨m, _, hm⟩ := (production_completes_iff (κ c) (T s) _).1 ⟨rfl, hcp⟩
      have hnep : ((evalFuel m (κ c)).runState (T s)).1 ≠ .error .fuelExhausted :=
        (evalFuel_completes_iff m (κ c) (T s)).1 hm
      obtain ⟨hiff, _⟩ := hfuel m
      have hne : ((evalFuel m c).runState s).1 ≠ .error .fuelExhausted := fun ho => hnep (hiff.2 ho)
      exact hc ((production_completes_iff c s _).2 ⟨m, rfl, (evalFuel_completes_iff m c s).2 hne⟩).2
    rw [hs, production_incomplete_state (κ c) (T s) hcp]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩

/-- **THE TRANSFER AT THE INVARIANT.** Given the per-body insertion obligation over the invariant, every
    production operation of the domain satisfies the insertion contract against its shifted call as soon as
    the fuel runs of the domain keep `Unrecorded plan` from the invariant. That preservation is the ONE keeping
    premise at fuel level. The transfer uses the actual fuel evaluator at each depth. -/
theorem inserted_production_framed (Q : EvalCall → Prop) (base count plan : Nat)
    (hu : ∀ n c, Q c → KeepsOn (Framed base plan) (Unrecorded plan) (evalFuel n c))
    (hbody : BodyInserted Q (Framed base plan) base count plan) (c : EvalCall) (hq : Q c)
    (ι : Insertion) (hb : ι.base = base) (hc : ι.cells.length = count) (hp : ι.plan = plan) :
    Simulates (Framed base plan) (embed ι)
      (fun o₁ o₂ => o₂ = Except.map (KatLang.HeapInsertion.shiftRet ι.site c) o₁)
      (evalUnbounded (KatLang.HeapInsertion.shiftCall ι.site c)) (evalUnbounded c) :=
  simulates_production_of_keeps Q (Framed base plan) (embed ι) (KatLang.HeapInsertion.shiftCall ι.site)
    (fun c o₁ o₂ => o₂ = Except.map (KatLang.HeapInsertion.shiftRet ι.site c) o₁)
    (fun n c hq => keeps_framed_fuel n c (hu n c hq)) (hbody ι hb hc hp) c hq

/-! ## 7. The bridges at the invariant

The forms of the `.Algorithm` bridges from an invariant (`PlanAlgorithmBridge.algorithm_bridge_*_of_invariant`)
take `P` at the comparison state, `P → Frame`, `P → PlanCallees` and `Keeps P` for the receiver read and the tail.
At `P := Framed x.needs.size a` the first three hold at every flight whose state satisfies `PlanCallees`, and the
two keeping premises are the preservation of `Unrecorded a` alone. What the bridges still take beside the flight
facts is that preservation and the insertion contract. -/

section Bridges

open KatLang.PlanAlgorithmBridge KatLang.PlanRouteBridge
open KatLang.AddressInvariant (Inv)
open KatLang.HeapInsertion (shiftResult shiftCounted)
open KatLang.MemberStability (parameterAddressIn)

/-- **THE INVARIANT HOLDS AT A FLIGHT.** At a state satisfying `PlanCallees` whose cell `a` holds no callee
    record, at the state's own heap size as the insertion base. Every request of every public run is entered in
    a state satisfying `PlanCallees` (`public_entries_planCallees`), so the invariant holds at every such flight
    of a public run. -/
theorem framed_at_flight {x : EvalState} {a : Nat} {ca : NeedCell} (ha : x.needs[a]? = some ca)
    (hnone : ca.callee = none) (hplans : PlanCallees x) : Framed x.needs.size a x := by
  refine ⟨⟨valid_of_get ha, Nat.le_refl _, ?_⟩, hplans⟩
  rw [ha]
  exact hnone

/-- The receiver read keeps the invariant as soon as it keeps the plan cell unrecorded. -/
theorem keeps_framed_receiverRead {base plan : Nat} (receiver : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hu : KeepsOn (Framed base plan) (Unrecorded plan) (invocationReceiverValue receiver ctx env)) :
    Keeps (Framed base plan) (invocationReceiverValue receiver ctx env) :=
  fun s hs hne => (framed_iff_unrecorded hs (receiverRead_recorded receiver ctx env s)).2 (hu s hs hne)

/-- The tail keeps the invariant from a domain inside it as soon as it keeps the plan cell unrecorded. -/
theorem keepsOn_framed_tail {base plan : Nat} {D : EvalState → Prop} (hD : ∀ s, D s → Framed base plan s)
    (v : Result) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hu : KeepsOn D (Unrecorded plan) (algorithmOfValue v (some args) ctx env)) :
    KeepsOn D (Framed base plan) (algorithmOfValue v (some args) ctx env) :=
  fun s hs hne =>
    (framed_iff_unrecorded (hD s hs) (evalUnbounded_recorded (.algorithmOfValue v (some args) ctx env) s)).2
      (hu s hs hne)

/-- **THE `.Algorithm` BRIDGE, dot form, AT THE INVARIANT** (`algorithm_bridge_dot_of_invariant` with
    `P := Framed x.needs.size a`). `P` at the flight, `P → Frame` and `P → PlanCallees` are discharged from
    `PlanCallees x`; the keeping premises are the preservation of `Unrecorded a`. -/
theorem algorithm_bridge_dot_framed (a : Nat) (target fallback : Expr) (args : OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) (x x' : EvalState) (alg? : Option Algorithm) (ca : NeedCell)
    (hnp : ∀ p, target ≠ .param p)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember target "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? target ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx target "Algorithm" alg? = .ok (.miss .algorithm))
    (hinv : Inv x) (hplans : PlanCallees x)
    (kread : KeepsOn (Framed x.needs.size a) (Unrecorded a) (invocationReceiverValue target ctx env))
    (cread : InsertedOn (Framed x.needs.size a) x.needs.size 2 a shiftResult
      (invocationReceiverValue target ctx env) (invocationReceiverValue target ctx env))
    (ktail : ∀ v, KeepsOn (After (Framed x.needs.size a) (invocationReceiverValue target ctx env) v)
      (Unrecorded a) (algorithmOfValue v (some args) ctx env))
    (ctail : ∀ v, InsertedOn (After (Framed x.needs.size a) (invocationReceiverValue target ctx env) v)
      x.needs.size 2 a shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes (evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env) x) :
    Bridged (finalInsertion x a (dotShape target fallback args ctx env) target)
      ((ordinaryCall productionPlanRoute a (dotShape target fallback args ctx env) .algorithm).runState x)
      ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState x) :=
  have hk := keeps_framed_receiverRead target ctx env kread
  algorithm_bridge_dot_of_invariant (Framed x.needs.size a) a target fallback args ctx env x x' alg? ca hnp ha hsus
    hroute hnone hprobe hmiss hinv (framed_at_flight ha hnone hplans) (fun _ h => h.frame)
    (fun _ h => h.planCallees) hk cread
    (fun v => keepsOn_framed_tail (fun _ hs => hs.keeps hk) v args ctx env (ktail v)) ctail hprod

/-- **THE `.Algorithm` BRIDGE, grouped form, AT THE INVARIANT** (`algorithm_bridge_grouped_of_invariant` with
    `P := Framed x.needs.size a`). -/
theorem algorithm_bridge_grouped_framed (a : Nat) (receiver fallback : Expr) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell)
    (hnp : ∀ p, receiver ≠ .param p)
    (hdecided : (withCtx (CtxMsg.call (.dotMember receiver "Algorithm" fallback none))
      (algorithmIntrinsicRoute receiver ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember receiver "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hplans : PlanCallees x)
    (kread : KeepsOn (Framed x.needs.size a) (Unrecorded a) (invocationReceiverValue receiver ctx env))
    (cread : InsertedOn (Framed x.needs.size a) x.needs.size 2 a shiftResult
      (invocationReceiverValue receiver ctx env) (invocationReceiverValue receiver ctx env))
    (ktail : ∀ v, KeepsOn (After (Framed x.needs.size a) (invocationReceiverValue receiver ctx env) v)
      (Unrecorded a) (algorithmOfValue v (some args) ctx env))
    (ctail : ∀ v, InsertedOn (After (Framed x.needs.size a) (invocationReceiverValue receiver ctx env) v)
      x.needs.size 2 a shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env) s) :
    Bridged (finalInsertion x a (groupedShape receiver fallback args ctx env) receiver)
      ((ordinaryCall productionPlanRoute a (groupedShape receiver fallback args ctx env) .algorithm).runState x)
      ((reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s) :=
  have hk := keeps_framed_receiverRead receiver ctx env kread
  algorithm_bridge_grouped_of_invariant (Framed x.needs.size a) a receiver fallback args ctx env s x ca hnp hdecided
    ha hsus hroute hnone hinv (framed_at_flight ha hnone hplans) (fun _ h => h.frame) (fun _ h => h.planCallees)
    hk cread (fun v => keepsOn_framed_tail (fun _ hs => hs.keeps hk) v args ctx env (ktail v)) ctail hprod

/-- **THE `.Algorithm` BRIDGE over a PARAMETER receiver, dot form, AT THE INVARIANT**
    (`algorithm_bridge_dot_param_of_invariant` with `P := Framed x.needs.size a`; ONE inserted cell). -/
theorem algorithm_bridge_dot_param_framed (a : Nat) (name : Ident) (fallback : Expr) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (x x' : EvalState) (alg? : Option Algorithm) (ca : NeedCell) (b : Nat)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? (.param name) ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx (.param name) "Algorithm" alg? = .ok (.miss .algorithm))
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hplans : PlanCallees x)
    (kread : KeepsOn (Framed x.needs.size a) (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (cread : InsertedOn (Framed x.needs.size a) x.needs.size 1 a shiftResult
      (invocationReceiverValue (.param name) ctx env) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (ktail : ∀ v, KeepsOn (After (Framed x.needs.size a) (invocationReceiverValue (.param name) ctx env) v)
      (Unrecorded a) (algorithmOfValue v (some args) ctx env))
    (ctail : ∀ v, InsertedOn (After (Framed x.needs.size a) (invocationReceiverValue (.param name) ctx env) v)
      x.needs.size 1 a shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env) x) :
    Bridged (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
      ((ordinaryCall productionPlanRoute a (dotShape (.param name) fallback args ctx env) .algorithm).runState x)
      ((reCountValueBoundary <$>
        evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x) :=
  have hk := keeps_framed_receiverRead (.param name) ctx env kread
  algorithm_bridge_dot_param_of_invariant (Framed x.needs.size a) a name fallback args ctx env x x' alg? ca b ha hsus
    hroute hnone hprobe hmiss hbound hq hbk hinv (framed_at_flight ha hnone hplans) (fun _ h => h.frame)
    (fun _ h => h.planCallees) hk cread hmemo
    (fun v => keepsOn_framed_tail (fun _ hs => hs.keeps hk) v args ctx env (ktail v)) ctail hprod

/-- **THE `.Algorithm` BRIDGE over a PARAMETER receiver, grouped form, AT THE INVARIANT**
    (`algorithm_bridge_grouped_param_of_invariant` with `P := Framed x.needs.size a`; ONE inserted cell). -/
theorem algorithm_bridge_grouped_param_framed (a : Nat) (name : Ident) (fallback : Expr) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell) (b : Nat)
    (hdecided : (withCtx (CtxMsg.call (.dotMember (.param name) "Algorithm" fallback none))
      (algorithmIntrinsicRoute (.param name) ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember (.param name) "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hplans : PlanCallees x)
    (kread : KeepsOn (Framed x.needs.size a) (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (cread : InsertedOn (Framed x.needs.size a) x.needs.size 1 a shiftResult
      (invocationReceiverValue (.param name) ctx env) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (ktail : ∀ v, KeepsOn (After (Framed x.needs.size a) (invocationReceiverValue (.param name) ctx env) v)
      (Unrecorded a) (algorithmOfValue v (some args) ctx env))
    (ctail : ∀ v, InsertedOn (After (Framed x.needs.size a) (invocationReceiverValue (.param name) ctx env) v)
      x.needs.size 1 a shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env) s) :
    Bridged (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
      ((ordinaryCall productionPlanRoute a (groupedShape (.param name) fallback args ctx env) .algorithm).runState x)
      ((reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s) :=
  have hk := keeps_framed_receiverRead (.param name) ctx env kread
  algorithm_bridge_grouped_param_of_invariant (Framed x.needs.size a) a name fallback args ctx env s x ca b hdecided
    ha hsus hroute hnone hbound hq hbk hinv (framed_at_flight ha hnone hplans) (fun _ h => h.frame)
    (fun _ h => h.planCallees) hk cread hmemo
    (fun v => keepsOn_framed_tail (fun _ hs => hs.keeps hk) v args ctx env (ktail v)) ctail hprod

/-- **THE INVARIANT AT EVERY REQUEST OF EVERY PUBLIC RUN.** Every public program, with its actual root-row input
    facts, from the empty state: the wrapper refuses before its first request, or every request the run makes, at
    every fuel, is entered in a state of `Framed` at its own heap size and at each of its cells that holds no
    callee record. The invariant is production-reachable at every flight; what a run must still keep of it is
    `Unrecorded` (`keeps_framed_production`). -/
theorem public_entries_framed (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        ∀ a ca, e.state.needs[a]? = some ca → ca.callee = none → Framed e.state.needs.size a e.state := by
  rcases public_entries_planCallees program rows with h | ⟨root, k, he, hent⟩
  · exact .inl h
  · exact .inr ⟨root, k, he, fun n e hmem a ca ha hnone => framed_at_flight ha hnone (hent n e hmem)⟩

end Bridges

end KatLang.HeapInsertionInvariant
