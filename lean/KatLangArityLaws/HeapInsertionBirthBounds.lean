import KatLangArityLaws.HeapInsertionCellsBorn

/-!
# Reusing the E-5 address contract in the birth proof (ledger E-18.11)

`bodyAt_of_bounds` lets a body prove just birth, stored scope bounds, activation growth and
result bounds. E-5 supplies address validity at recursive requests and on exit. To justify
using the two contracts together, restrict the recursive evaluator to their shared precondition.
If the scope proof could issue an out-of-contract request, interrupting that dialogue with an
address-valid, non-born heap would contradict the enclosing body's postcondition. The artificial
heap below is used only in this argument about arbitrary recursive evaluators.
-/

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue
open KatLang.AddressInvariant KatLang.HeapInsertionCellsBorn

namespace KatLang.HeapInsertionCellsBorn.AddressLayer

private def selfReference : NeedCell :=
  { suspension := .expression (.num 0) { callStack := [], needEnv := [("x", 0)] } [] }

private def fallback (n : Nat) : EvalState :=
  { needs := Array.replicate (n + 1) selfReference }

private theorem fallback_size (n : Nat) : n ≤ (fallback n).needs.size := by
  simp [fallback]

private theorem fallback_inv (n : Nat) : Inv (fallback n) := by
  constructor
  · intro a cell hc slice he
    simp [fallback, Array.getElem?_replicate] at hc
    obtain ⟨_, rfl⟩ := hc
    cases he
  · intro a cell hc
    simp [fallback, Array.getElem?_replicate] at hc
    obtain ⟨_, rfl⟩ := hc
    refine ⟨⟨?_, VEV.nil⟩, trivial, trivial, OptAddr.nil, OptAddr.nil⟩
    intro p hp
    cases List.mem_singleton.mp hp
    simp [fallback]
  · intro i act h
    simp [fallback] at h
  · intro _ h
    cases h
  · intro _ h
    cases h

variable [AliasDomain]

private theorem fallback_not_born (n : Nat) : ¬ HeapInsertionProbeSettles.CellsBorn (fallback n) := by
  intro h
  have hc := h 0 selfReference (by simp [fallback])
  exact Nat.not_lt_zero 0 (hc.1 _ List.mem_cons_self)

open Classical in
private noncomputable def restrictOracle (rec : EvalRec) : EvalRec := fun c =>
  ⟨fun s => if bornContract.Pre c s then (rec c).runState s else (.incomplete, s)⟩

/-- Recursive calls in the bound proof require a reached state and bounded scope data. The
    address argument of the request is supplied separately by the E-5 dialogue. -/
def BoundedRec (rec : EvalRec) : Prop :=
  ∀ c s, Reached s → CallPreB s.lexicalActivations.size c →
    bornContract.Post c s ((rec c).runState s)

theorem call_bounded {rec : EvalRec} (hr : BoundedRec rec) (c : EvalCall) {P : EvalState → Prop}
    (hp : ∀ s, P s → CallPreB s.lexicalActivations.size c) :
    BSound P (rec c) (fun x s => CallPost c x s.needs ∧ CallPostB s.lexicalActivations.size c x) :=
  fun s hs h => hr c s hs (hp s h)

private theorem restricted_born {rec : EvalRec} (hr : bornContract.Rec rec) :
    BoundedRec (restrictOracle rec) := by
  intro c s hs _
  by_cases hp : bornContract.Pre c s
  · simpa [restrictOracle, hp] using hr c s hp
  · change Reached _ ∧ _ ∧ _
    simp only [restrictOracle, ite_eq_right hp]
    exact ⟨hs, Grows.refl _, fun _ h => by cases h⟩

private theorem restricted_address {rec : EvalRec} (hr : bornContract.Rec rec) :
    addressContract.Rec (restrictOracle rec) := by
  intro c s hp
  by_cases hb : bornContract.Pre c s
  · have v := hr c s hb
    change Inv _ ∧ _ ∧ _
    simp only [restrictOracle, ite_eq_left hb]
    exact ⟨v.1.inv, v.2.1.1, fun x hx => (v.2.2 x hx).1⟩
  · change Inv _ ∧ _ ∧ _
    simp only [restrictOracle, ite_eq_right hb]
    exact ⟨hp.1, Nat.le_refl _, fun _ h => by cases h⟩

private theorem run_agrees {α : Type} (rec : EvalRec) :
    ∀ d : Dialogue α, Asks (restrictOracle rec) bornContract.Pre d →
      d.run rec = d.run (restrictOracle rec)
  | .done _, _ => rfl
  | .ask c s k, ⟨hp, ht⟩ => by
    have eq : (restrictOracle rec c).runState s = (rec c).runState s := by simp [restrictOracle, hp]
    simp only [Dialogue.run, eq]
    split
    · rfl
    · rename_i h
      rw [eq] at ht
      exact run_agrees rec _ (ht (Bool.eq_false_iff.mpr h))

private theorem combine_asks (rec : EvalRec) {α : Type} :
    ∀ d : Dialogue α, Asks rec addressContract.Pre d →
      Asks rec (fun c s => Reached s ∧ CallPreB s.lexicalActivations.size c) d →
      Asks rec bornContract.Pre d
  | .done _, _, _ => trivial
  | .ask _ _ _, a, b => ⟨⟨b.1.1, a.1.2, b.1.2⟩, fun hc => combine_asks rec _ (a.2 hc) (b.2 hc)⟩

/-- The outstanding part of the postcondition after E-5 has provided final address validity
    and heap growth. It applies to ordinary errors and to incomplete replies as well as successes. -/
def BoundsPost (c : EvalCall) (s : EvalState) (r : Answer c.Ret) : Prop :=
  HeapInsertionProbeSettles.CellsBorn r.2 ∧
  (∀ (a : Nat) (cell : NeedCell), r.2.needs[a]? = some cell → bnd r.2.lexicalActivations.size cell) ∧
  (∀ row ∈ r.2.aliasCells, AliasDomain.allows row.1.declaration (!row.1.carrier)) ∧
  s.lexicalActivations.size ≤ r.2.lexicalActivations.size ∧
  ∀ x, r.1 = .ok x → CallPostB r.2.lexicalActivations.size c x

/-- A proof for a body may take E-5 for its recursive answers, use only scope bounds to
    invoke those answers, and omit E-5's conclusions from its own exit. -/
theorem bodyAt_of_bounds {domain : EvalCall → Prop}
    (h : ∀ rec, BoundedRec rec → addressContract.Rec rec → ∀ c s, domain c →
      bornContract.Pre c s → BoundsPost c s ((evalStep rec c).runState s)) :
    bornContract.BodyAt domain := by
  intro rec hr c s hd hp
  let safe := restrictOracle rec
  have hs : BoundedRec safe := restricted_born hr
  have ha : addressContract.Rec safe := restricted_address hr
  have pa : addressContract.Pre c s := ⟨hp.1.inv, hp.2.1⟩
  have addresses := addressContract.asks addressContract_body
    (fun _ _ _ => ⟨outsideInv, fun v => outsideInv_not_inv v.1⟩) safe ha c s trivial pa
  let pre := fun (q : EvalCall) (t : EvalState) => Reached t ∧ CallPreB t.lexicalActivations.size q
  have bounds : Asks safe pre (body c s) := by
    rcases asks_or_stops safe pre (body c s) with good | ⟨call, st, badEntry, stop⟩
    · exact good
    · let f := fallback st.needs.size
      let special := override safe call st f
      have sb : BoundedRec special := by
        intro q t hqt hbt
        have off : ¬ (q = call ∧ t = st) := fun e => badEntry (by rw [← e.1, ← e.2]; exact ⟨hqt, hbt⟩)
        exact (override_off safe call st f q t off) ▸ hs q t hqt hbt
      have sa : addressContract.Rec special := by
        intro q t hqt
        by_cases hit : q = call ∧ t = st
        · rcases hit with ⟨rfl, rfl⟩
          change addressContract.Post q t ((override safe q t f q).runState t)
          rw [override_at]
          exact ⟨fallback_inv _, fallback_size _, fun _ he => by cases he⟩
        · exact (override_off safe call st f q t hit) ▸ ha q t hqt
      have result := h special sb sa c s hd hp
      rw [← body_run, stop f] at result
      exact False.elim (fallback_not_born st.needs.size result.1)
  have heq := run_agrees rec _ (combine_asks safe _ addresses bounds)
  rw [← body_run, heq, body_run]
  have addr := addressContract_body safe ha c s trivial pa
  obtain ⟨born, stored, aliases, growth, bpost⟩ := h safe hs ha c s hd hp
  exact ⟨⟨addr.1, born, stored, aliases⟩, ⟨addr.2.1, growth⟩, fun x hx => ⟨addr.2.2 x hx, bpost x hx⟩⟩

end KatLang.HeapInsertionCellsBorn.AddressLayer
