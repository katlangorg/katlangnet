import KatLangArityLaws.HeapInsertionCellsBornPrefix

/-!
# Locating a request in the certified public prefix (ledger E-18.11)

The interpreter tests the target before the coverage check at each entry. A target returns an incomplete
reply whose state carries a tag. Changing that tag can affect the public result only if the
target occurs in the ordinary history through its first uncovered request. Fuel exhaustion
before the target gives the same answer for both tags. No completed ordinary run is required.
`prefixRunWith` takes the coverage breakpoint as a parameter, and `prefix_target` locates the target from
any request made inside the combined contract.
-/

namespace KatLang.HeapInsertionCellsBorn

open EvaluatorCore EvaluatorDialogue

/-- The tagged interpreter over a coverage breakpoint `uncovered`: a target answers incomplete in a state
    that carries the tag, the first request at which `uncovered` fires answers incomplete in the empty
    state, and every other request runs its body one fuel lower. -/
def prefixRunWith (uncovered target : Stop) (tag : Nat) : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | Nat.succ n => fun c => ⟨fun s =>
      if target c s then (.error .fuelExhausted, { EvalState.empty with tickCounter := tag })
      else if uncovered c s then (.error .fuelExhausted, {})
      else (evalStep (prefixRunWith uncovered target tag n) c).runState s⟩

/-- The tagged interpreter at the decision procedure of `Covered`. -/
abbrev prefixRun (target : Stop) (tag : Nat) : Nat → EvalRec := prefixRunWith firstUncovered target tag

/-- In the absence of a target, the two runs agree exactly. Their completed child replies
    agree with the history, which determines the next request even on ordinary errors. -/
private def Agree {α : Type} (x y ordinary : Answer α) : Prop :=
  x = y ∧ x.1.isIncomplete = ordinary.1.isIncomplete ∧ (ordinary.1.isIncomplete = false → x = ordinary)

private theorem walk_agree {uncovered : Stop} {r₁ r₂ : EvalRec} {target : Stop} {n : Nat}
    (child : ∀ c s, (∀ e ∈ (history uncovered n c s).entries, target e.call e.state = false) →
      Agree ((r₁ c).runState s) ((r₂ c).runState s) (history uncovered n c s).answer)
    {α : Type} (d : Dialogue α) (quiet : ∀ e ∈ (d.walk (history uncovered n)).entries, target e.call e.state = false) :
    Agree (d.run r₁) (d.run r₂) (d.walk (history uncovered n)).answer := by
  induction d with
  | done r => exact ⟨rfl, rfl, fun _ => rfl⟩
  | ask c s k ih =>
    simp only [Dialogue.walk, History.continueWith, Dialogue.run] at quiet ⊢
    cases hi : (history uncovered n c s).answer.1.isIncomplete with
    | true =>
      simp only [hi, ↓reduceIte] at quiet ⊢
      obtain ⟨eq, inc, _⟩ := child c s quiet
      rw [hi] at inc
      simp only [← eq, inc, ↓reduceIte]
      exact ⟨rfl, rfl, fun no => nomatch no⟩
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at quiet ⊢
      obtain ⟨eq, _, complete⟩ := child c s (fun e h => quiet e (List.mem_append_left _ h))
      rw [← eq, complete hi]
      simp only [hi, Bool.false_eq_true, ↓reduceIte]
      exact ih _ (fun e h => quiet e (List.mem_append_right _ h))

private theorem prefixRun_quiet (uncovered target : Stop) (i j : Nat) : ∀ n c s,
    (∀ e ∈ (history uncovered n c s).entries, target e.call e.state = false) →
    Agree ((prefixRunWith uncovered target i n c).runState s) ((prefixRunWith uncovered target j n c).runState s)
      (history uncovered n c s).answer := by
  intro n
  induction n with
  | zero => intro c s _; exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    intro c s h
    cases stop : uncovered c s with
    | true =>
      simp only [history, stop, ↓reduceIte, List.mem_singleton, forall_eq] at h
      simp [Agree, prefixRunWith, h, stop, history, Except.isIncomplete]
    | false =>
      simp only [history, stop, Bool.false_eq_true, ↓reduceIte, History.enter, List.forall_mem_cons] at h
      obtain ⟨eq, inc, complete⟩ := walk_agree ih (body c s) h.2
      simp only [prefixRunWith, h.1, stop, Bool.false_eq_true, ↓reduceIte, history, History.enter, ← body_run]
      split
      · exact ⟨eq, inc.trans (by assumption), fun no => nomatch no⟩
      · exact ⟨eq, inc, complete⟩

/-- **A TAG-DEPENDENT ANSWER LOCATES A REQUEST IN THE CERTIFIED PREFIX**, from any request made inside the
    combined contract and for any coverage breakpoint that passes only covered requests: the target occurs
    in the ordinary history at this fuel no later than the first request at which the breakpoint fires, and
    it is entered inside the contract. Fuel exhaustion before the target gives one answer for both tags. -/
theorem prefix_target (uncovered : Stop) (within : ∀ c s, uncovered c s = false → Covered c) (target : Stop)
    (n i j : Nat) (c : EvalCall) (s : EvalState) (hp : bornContract.Pre c s)
    (hit : (prefixRunWith uncovered target i n c).runState s ≠ (prefixRunWith uncovered target j n c).runState s) :
    ∃ e ∈ ((history (fun _ _ => false) n c s).truncate uncovered).entries,
      target e.call e.state = true ∧ bornContract.Pre e.call e.state := by
  have certified := prefix_pre uncovered within n c s hp
  rw [← history_prefix] at certified ⊢
  apply Classical.byContradiction
  intro absent
  have quiet : ∀ e ∈ (history uncovered n c s).entries, target e.call e.state = false := by
    intro e he
    cases h : target e.call e.state with
    | false => rfl
    | true => exact False.elim (absent ⟨e, he, h, certified e he⟩)
  exact hit (prefixRun_quiet uncovered target i j n c s quiet).1

/-- A tag-dependent public answer identifies an actual request in the certified prefix at
    precisely this fuel and with these root-row inputs. The binder conclusion covers every k. -/
theorem public_prefix_target (program : Expr) (rows : RootRowInputs) (target : Stop)
    (n i j : Nat) (hit :
      (PublicRunBridge.runResultWith (prefixRun target i n) program rows).runState EvalState.empty ≠
      (PublicRunBridge.runResultWith (prefixRun target j n) program rows).runState EvalState.empty) :
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∃ e ∈ ((history (fun _ _ => false) n root EvalState.empty).truncate firstUncovered).entries,
        target e.call e.state = true ∧ bornContract.Pre e.call e.state ∧ EntryProbeFuel e := by
  rcases public_prefix_probeFuel program rows with ⟨err, early⟩ | ⟨root, k, run, entries⟩
  · exact False.elim (hit ((early _).trans (early _).symm))
  refine ⟨root, k, run, ?_⟩
  have certified := entries n
  rw [← history_prefix] at certified ⊢
  apply Classical.byContradiction
  intro absent
  have quiet : ∀ e ∈ (history firstUncovered n root EvalState.empty).entries, target e.call e.state = false := by
    intro e he
    cases h : target e.call e.state with
    | false => rfl
    | true => exact False.elim (absent ⟨e, he, h, certified e he⟩)
  apply hit
  rw [run, run, EvalM.bind_runState, EvalM.bind_runState, (prefixRun_quiet firstUncovered target i j n root _ quiet).1]

end KatLang.HeapInsertionCellsBorn
