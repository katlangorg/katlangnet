import KatLangArityLaws.HeapInsertionCellsBorn

/-!
# Locating a non-descending probe hop in the entry heap (ledger E-18.11)

E-5 supplies a live starting address at every public addressed collection binder. A successful
walk that exhausts this bound must revisit or increase an address on at least one hop. The
original entry heap already contains the suspension responsible for such a hop. A distinguishing
extra walk must also change the full residual answer given by `distinguishes_iff`.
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
      | ready | collector | applied => simp [hc, hs] at h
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
      | ready | collector | applied => simp [residual?, hc, hs] at h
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
        ∀ b md args ctx env ci rest a,
          entry.call = .bindSequenceBuiltinArguments b md args ctx env →
          collectSequenceCallableCallItems args = ci :: rest → ci.need? = some a →
          a < entry.state.needs.size ∧
            ∀ next t, residual? evalUnbounded entry.state.needs.size a entry.state = some (next, t) →
              ∃ i x cell, i ≤ a ∧ x ≤ a ∧ NonDescendingHop evalUnbounded a entry.state x i ∧
                entry.state.needs[x]? = some cell ∧ ¬ BornSusp entry.state.lexicalActivations x cell.suspension := by
  rcases public_entries_inv program rows with h | ⟨root, k, hk, entries⟩
  · exact .inl h
  refine .inr ⟨root, k, hk, ?_⟩
  intro n e he b md args ctx env ci rest a call items addr
  have valid := (entries n e he).2
  rw [call] at valid
  have allItems := AddressInvariant.collectItems_valid valid.1
  rw [items] at allItems
  have live := (allItems ci List.mem_cons_self).1 a addr
  exact ⟨live, fun _ _ exhausted => exhausted_birth live exhausted⟩

end KatLang.HeapInsertionProbeBoundary
