import KatLangArityLaws.HeapInsertionCellsBorn

/-!
# Locating a non-descending probe hop in the entry heap (ledger E-18.11)

E-5 supplies a live starting address at every public addressed collection binder. A successful
walk that exhausts this bound must revisit or increase an address on at least one hop. The
original entry heap already contains the suspension responsible for such a hop. A distinguishing
extra walk must also change the full residual answer given by `distinguishes_iff`. At any reached
addressed public probe, `public_probeFuel_iff_bounded` reduces stability for every insertion length
to the first positive lengths through the residual heap size.
-/

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue
open KatLang.HeapInsertionProbeSettles KatLang.HeapInsertionBinderExits

namespace KatLang.HeapInsertionProbeBoundary

/-- A trace of successful reference hops preserves the original suspensions and the activation prefix. -/
private theorem residual_keeps {rec : EvalRec} (hk : RecKeeps rec) : ∀ n a s b t,
    residual? rec n a s = some (b, t) → Kept s t
  | 0, _, s, _, _, h => by cases h; exact Kept.refl s
  | Nat.succ n, a, s, b, t, h => by
    unfold residual? at h
    cases hc : s.needs[a]? with
    | none => simp [hc] at h
    | some c =>
      cases hs : c.suspension with
      | ready | collector | applied | viewTarget => simp [hc, hs] at h
      | expression src caller values =>
        rcases hr : (EvalBody.transparentRetainedCell? rec src caller).runState s with ⟨o, u⟩
        cases o with
        | error e => simp [hc, hs, hr] at h
        | ok v =>
          cases v with
          | none => simp [hc, hs, hr] at h
          | some x =>
            have keep := keepsNF_hop hk src caller s
            rw [hr] at keep
            exact (keep (fun e => nomatch e)).trans (residual_keeps hk n x u b t (by simpa [hc, hs, hr] using h))
        | incomplete => simp [hc, hs, hr] at h

/-- The state and address before a successful hop, and the precise suspension that returned it. -/
def NonDescendingHop (rec : EvalRec) (a : Nat) (s : EvalState) (x : Nat) (i : Nat) : Prop :=
  ∃ u c src caller values y v, residual? rec i a s = some (x, u) ∧ u.needs[x]? = some c ∧
    c.suspension = .expression src caller values ∧
    (EvalBody.transparentRetainedCell? rec src caller).runState u = (.ok (some y), v) ∧ x ≤ y

/-- A walk starting at address `a` can make at most `a` strictly descending reference hops. -/
private theorem nonDescending_of_residual (rec : EvalRec) : ∀ n a s b t, a < n →
    residual? rec n a s = some (b, t) →
    ∃ i x, i ≤ a ∧ x ≤ a ∧ NonDescendingHop rec a s x i
  | 0, _, _, _, _, h, _ => by omega
  | Nat.succ n, a, s, b, t, ha, h => by
    cases hc : s.needs[a]? with
    | none => simp [residual?, hc] at h
    | some c =>
      cases hs : c.suspension with
      | ready | collector | applied | viewTarget => simp [residual?, hc, hs] at h
      | expression src caller values =>
        rcases hr : (EvalBody.transparentRetainedCell? rec src caller).runState s with ⟨o, u⟩
        cases o with
        | error e => simp [residual?, hc, hs, hr] at h
        | ok v =>
          cases v with
          | none => simp [residual?, hc, hs, hr] at h
          | some next =>
            by_cases up : a ≤ next
            · exact ⟨0, a, Nat.zero_le _, Nat.le_refl _, ⟨s, c, src, caller, values, next, u, rfl, hc, hs, hr, up⟩⟩
            obtain ⟨i, x, hi, hx, ⟨v, cell, e, ctx, env, y, w, trace, cellAt, susp, hop, high⟩⟩ :=
              nonDescending_of_residual rec n next u b t (by omega) (by simpa [residual?, hc, hs, hr] using h)
            exact ⟨i + 1, x, by omega, by omega, ⟨v, cell, e, ctx, env, y, w,
              by simpa [residual?, hc, hs, hr] using trace, cellAt, susp, hop, high⟩⟩
        | incomplete => simp [residual?, hc, hs, hr] at h

/-- An exhausted walk from a live address exposes a non-born cell that was already present
    before the probe began. The witness indexes a real hop on this very walk. -/
theorem exhausted_birth {a : Nat} {s t : EvalState} {b : Nat} (live : a < s.needs.size)
    (exhausted : residual? evalUnbounded s.needs.size a s = some (b, t)) :
    ∃ (i x : Nat) (cell : NeedCell), i ≤ a ∧ x ≤ a ∧ NonDescendingHop evalUnbounded a s x i ∧
      s.needs[x]? = some cell ∧ ¬ BornSusp s.lexicalActivations x cell.suspension := by
  obtain ⟨i, x, hi, hx, up⟩ := nonDescending_of_residual _ _ _ _ _ _ live exhausted
  obtain ⟨u, c, src, ctx, env, y, w, steps, cellAt, susp, hop, high⟩ := (show NonDescendingHop _ _ _ _ _ from up)
  have bound : x < s.needs.size := Nat.lt_of_le_of_lt hx live
  have before : s.needs[x]? = some s.needs[x] := Array.getElem?_eq_getElem bound
  have kept := residual_keeps recKeeps_evalUnbounded _ _ _ _ _ steps
  obtain ⟨later, lookup, eq⟩ := kept.1 x _ before
  rw [cellAt] at lookup
  cases lookup
  refine ⟨i, x, _, hi, hx, up, before, fun born => ?_⟩
  have hb := BornSusp.mono kept.2 born
  rw [← eq.suspension, susp] at hb
  exact Nat.not_lt_of_ge high (hop_descends recStatic_evalUnbounded recKeeps_evalUnbounded hb y hop)

/-- An actual difference supplies the residual address and full state at the original bound,
    the different extra walk at the given length, and the original cell responsible for an upward or self hop. -/
theorem distinguishing_birth {k a : Nat} {s : EvalState} (live : a < s.needs.size)
    (diff : ¬ FuelStable evalUnbounded k a s) :
    ∃ b t, residual? evalUnbounded s.needs.size a s = some (b, t) ∧
      (EvalBody.retainedCellSlice? evalUnbounded k b).runState t ≠ (.ok none, t) ∧
      ∃ i x cell, i ≤ a ∧ x ≤ a ∧ NonDescendingHop evalUnbounded a s x i ∧
        s.needs[x]? = some cell ∧ ¬ BornSusp s.lexicalActivations x cell.suspension := by
  obtain ⟨b, t, steps, extra⟩ := (distinguishes_iff evalUnbounded k a s).1 diff
  exact ⟨b, t, steps, extra, exhausted_birth live steps⟩

open HeapInsertionCellsBorn in
/-- Public request histories exclude an out-of-range start. If the original bound is exhausted,
    a non-descending hop points to a specific violation of the birth invariant in the entry heap. -/
theorem public_probe_boundary (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ entry ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        ∀ b md args ctx ci rest a,
          entry.call = .bindSequenceBuiltinArguments b md args ctx →
          collectSequenceCallableCallItems args = ci :: rest → ci.need = a →
          a < entry.state.needs.size ∧
            ∀ next t, residual? evalUnbounded entry.state.needs.size a entry.state = some (next, t) →
              ∃ i x cell, i ≤ a ∧ x ≤ a ∧ NonDescendingHop evalUnbounded a entry.state x i ∧
                entry.state.needs[x]? = some cell ∧ ¬ BornSusp entry.state.lexicalActivations x cell.suspension := by
  rcases public_entries_inv program rows with h | ⟨root, k, hk, entries⟩
  · exact .inl h
  refine .inr ⟨root, k, hk, ?_⟩
  intro n e he b md args ctx ci rest a call items addr
  have valid := (entries n e he).2
  rw [call] at valid
  have allItems := AddressInvariant.collectItems_valid valid.1
  rw [items] at allItems
  have live : a < e.state.needs.size := addr ▸ (allItems ci List.mem_cons_self).1
  exact ⟨live, fun _ _ exhausted => exhausted_birth live exhausted⟩

private abbrev Neutral (rec : EvalRec) (t : EvalState) (a k : Nat) : Prop :=
  (EvalBody.retainedCellSlice? rec k a).runState t = (.ok none, t)

private def FirstDifference (rec : EvalRec) (t : EvalState) (a k : Nat) : Prop :=
  ¬ Neutral rec t a k ∧ ∀ j < k, Neutral rec t a j

private theorem firstDifference_unique {rec t a n m}
    (hn : FirstDifference rec t a n) (hm : FirstDifference rec t a m) : n = m := by
  rcases Nat.lt_trichotomy n m with lt | eq | gt
  · exact False.elim (hn.1 (hm.2 _ lt))
  · exact eq
  · exact False.elim (hm.1 (hn.2 _ gt))

private theorem firstDifference_live {rec t a k} (h : FirstDifference rec t a k) : a < t.needs.size := by
  apply Classical.byContradiction
  intro absent
  have he : t.needs[a]? = none := Array.getElem?_eq_none (by omega)
  cases k with
  | zero => exact h.1 rfl
  | succ k =>
    apply h.1
    unfold Neutral
    rw [EvalBody.retainedCellSlice?, get_bind_run, he]
    rfl

/-- Before the first distinguishing inspection, each step is a hop that leaves the
    full state unchanged. Its successor has first difference exactly one inspection sooner. -/
private theorem firstDifference_next {rec t a n} (h : FirstDifference rec t a (n+2)) :
    ∃ b, FirstDifference rec t b (n+1) := by
  have one := h.2 1 (by omega)
  cases hr : residual? rec 1 a t with
  | none =>
    exact False.elim (h.1 ((settles_run (settles_of_no_residual rec 1 a t hr) _ (by omega)).trans one))
  | some p =>
    obtain ⟨b, u⟩ := p
    have zero := run_at_residual rec 1 a t b u hr 0
    have same := congrArg Prod.snd (one.symm.trans zero)
    change t = u at same
    subst u
    have step (k : Nat) : Neutral rec t a (k+1) ↔ Neutral rec t b k := by
      unfold Neutral
      rw [Nat.add_comm k 1, run_at_residual rec 1 a t b t hr k]
    exact ⟨b, fun neutral => h.1 ((step _).2 neutral),
      fun j lt => (step _).1 (h.2 _ (by omega))⟩

private theorem firstDifference_length {rec t} :
    ∀ n a, FirstDifference rec t a n → ∀ available : List Nat,
      (∀ b j, FirstDifference rec t b j → j ≤ n → b ∈ available) → n ≤ available.length
  | 0, _, _, _, _ => Nat.zero_le _
  | 1, a, h, available, all => by
    have member := all a 1 h (Nat.le_refl _)
    cases available with
    | nil => cases member
    | cons x xs => simp
  | Nat.succ (Nat.succ n), a, h, available, all => by
    obtain ⟨b, next⟩ := firstDifference_next h
    have ha := all a _ h (Nat.le_refl _)
    have bound := firstDifference_length (n+1) b next (available.erase a) (fun x j hj le => by
      have ne : x ≠ a := by
        intro eq
        subst x
        have := firstDifference_unique h hj
        omega
      exact (List.mem_erase_of_ne ne).2 (all x j hj (by omega)))
    have len := List.length_erase_of_mem ha
    omega

/-- A residual walk differs from the original miss at some extra fuel exactly when one
    of the first heap-size positive extra fuels differs. Equality here includes the full state. -/
theorem residual_difference_iff_bounded (rec : EvalRec) (t : EvalState) (a : Nat) :
    (∃ k, (EvalBody.retainedCellSlice? rec k a).runState t ≠ (.ok none, t)) ↔
      ∃ k, 0 < k ∧ k ≤ t.needs.size ∧ (EvalBody.retainedCellSlice? rec k a).runState t ≠ (.ok none, t) := by
  constructor
  · rintro ⟨k, bad⟩
    have first : ∀ n, ¬ Neutral rec t a n → ∃ j, FirstDifference rec t a j := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases prev : ∃ j < n, ¬ Neutral rec t a j
        · obtain ⟨j, lt, hj⟩ := prev
          exact ih j lt hj
        · exact ⟨n, hn, fun j lt => Classical.byContradiction (fun hj => prev ⟨j, lt, hj⟩)⟩
    obtain ⟨j, hj⟩ := first k bad
    have bound := firstDifference_length j a hj (List.range t.needs.size)
      (fun _ _ h _ => List.mem_range.mpr (firstDifference_live h))
    have pos : 0 < j := by
      cases j with
      | zero => exact False.elim (hj.1 rfl)
      | succ _ => omega
    exact ⟨j, pos, by simpa using bound, hj.1⟩
  · rintro ⟨k, _, _, bad⟩
    exact ⟨k, bad⟩

/-- If extending the original probe distinguishes at any length, there is a positive
    distinguishing length bounded by the residual heap. The prefix of original inspections
    may change the state, so the bound uses the heap after that prefix. -/
theorem distinguishes_iff_bounded (rec : EvalRec) (a : Nat) (s : EvalState) :
    (∃ k, ¬ FuelStable rec k a s) ↔
      ∃ b t k, residual? rec s.needs.size a s = some (b, t) ∧ 0 < k ∧ k ≤ t.needs.size ∧
        (EvalBody.retainedCellSlice? rec k b).runState t ≠ (.ok none, t) := by
  constructor
  · rintro ⟨k, bad⟩
    obtain ⟨b, t, hr, h⟩ := (distinguishes_iff rec k a s).1 bad
    obtain ⟨j, pos, len, diff⟩ := (residual_difference_iff_bounded rec t b).1 ⟨k, h⟩
    exact ⟨b, t, j, hr, pos, len, diff⟩
  · rintro ⟨b, t, k, hr, _, _, diff⟩
    exact ⟨k, (distinguishes_iff rec k a s).2 ⟨b, t, hr, diff⟩⟩

/-- A finite full-state criterion for every reached addressed probe, including exhausted
    misses after an uncovered request. Both the public entry and its root-row inputs are
    the ordinary evaluator's. No replay or heap invariant is needed. -/
theorem public_probeFuel_iff_bounded (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (cont : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= cont).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (EvaluatorDialogue.history (fun _ _ => false) n root EvalState.empty).entries,
        ∀ b md args ctx ci rest a,
        e.call = .bindSequenceBuiltinArguments b md args ctx →
        collectSequenceCallableCallItems args = ci :: rest → rest.length = md.suffixArgs.length →
        b.readsRetainedCollector = true → ci.need = a →
        a < e.state.needs.size ∧ ((∀ k, ProbeFuel evalUnbounded b args k e.state) ↔
          ∀ next t, residual? evalUnbounded e.state.needs.size a e.state = some (next, t) →
            ∀ j, 0 < j → j ≤ t.needs.size →
              (EvalBody.retainedCellSlice? evalUnbounded j next).runState t = (.ok none, t)) := by
  rcases public_probe_boundary program rows with refuses | ⟨root, cont, pub, entries⟩
  · exact .inl refuses
  refine .inr ⟨root, cont, pub, ?_⟩
  intro n e he b md args ctx ci rest a call items _arity reads address
  refine ⟨(entries n e he b md args ctx ci rest a call items address).1, ?_⟩
  constructor
  · intro stable next t hr j _ _
    exact (fuelStable_at_residual hr).1 (stable j ci rest a items reads address)
  · intro bounded k ci' rest' a' items' _ address'
    rw [items] at items'
    cases items'
    rw [address] at address'
    cases address'
    apply Classical.byContradiction
    intro bad
    obtain ⟨next, t, j, hr, pos, len, diff⟩ :=
      (distinguishes_iff_bounded evalUnbounded a e.state).1 ⟨k, bad⟩
    exact diff (bounded next t hr j pos len)

/-- info: 'KatLang.HeapInsertionProbeBoundary.public_probeFuel_iff_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_probeFuel_iff_bounded

end KatLang.HeapInsertionProbeBoundary
