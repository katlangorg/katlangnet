import KatLang

open KatLang

/-!
# Mapping over `EvalM`, and what preparing a collection keeps

`EvalM` has no global `LawfulMonad` instance. The heap insertion modules map the answer of a run and state here the
laws they use:

* mapping distributes over a sequence (`map_bind'`, `map_bind_left`), leaves an error unchanged (`map_error'`), and a
  mapped run that completes holds the image of the underlying answer (`map_runState_ok_inv`);
* preparing a builtin's collection keeps its items: the empty policy refuses or passes them on unchanged
  (`emptyPolicy_bind`) and the numeric check only adds a numeric view (`prepare_items_bind`, `prepare_items`). The
  callback items an ordinary binding supplies are therefore the collected ones, in order (ledger E-32).
-/

namespace KatLang.EvalMapLaws

theorem map_bind' {α β γ : Type} (f : β → γ) (x : EvalM α) (k : α → EvalM β) :
    f <$> (x >>= k) = x >>= fun a => f <$> k a := by
  show (x >>= k) >>= (fun b => pure (f b)) = _
  rw [EvalM.bind_assoc]; rfl

theorem error_bind' {α β : Type} (e : Error) (k : α → EvalM β) : (EvalM.error e >>= k) = EvalM.error e :=
  EvalM.ext fun s => by rw [EvalM.bind_runState]; rfl

theorem map_error' {α β : Type} (f : α → β) (e : Error) : f <$> (EvalM.error e : EvalM α) = EvalM.error e :=
  error_bind' e _

theorem map_bind_left {α β γ : Type} (f : α → β) (x : EvalM α) (k : β → EvalM γ) :
    ((f <$> x) >>= k) = x >>= fun a => k (f a) := by
  show ((x >>= fun a => pure (f a)) >>= k) = _
  rw [EvalM.bind_assoc]
  simp only [EvalM.pure_bind]

/-- A mapped computation completes with the image of the underlying answer and the same state. -/
theorem map_runState_ok_inv {α β : Type} {f : α → β} {x : EvalM α} {s s' : EvalState} {r : β}
    (h : (f <$> x).runState s = (.ok r, s')) : ∃ a, x.runState s = (.ok a, s') ∧ r = f a := by
  have e : (f <$> x).runState s = (x >>= fun a => pure (f a)).runState s := rfl
  rw [e, EvalM.bind_runState] at h
  rcases hx : x.runState s with ⟨err | a | _, t⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; cases h; exact ⟨a, rfl, rfl⟩
  · rw [hx] at h; cases h

/-- The empty policy refuses or passes the collection on unchanged. -/
theorem emptyPolicy_bind {α : Type} (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (collected : CollectedSequenceBuiltinInput) (k k' : CollectedSequenceBuiltinInput → EvalM α)
    (h : k collected = k' collected) :
    (applySequenceBuiltinEmptyPolicy b metadata collected >>= k) =
      (applySequenceBuiltinEmptyPolicy b metadata collected >>= k') := by
  unfold applySequenceBuiltinEmptyPolicy
  split
  · exact h
  · split
    · rw [error_bind', error_bind']
    · exact h
  · split
    · rw [error_bind', error_bind']
    · exact h

/-- A continuation reading the prepared items reads the collected ones. -/
theorem prepare_items_bind {α : Type} (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (collected : CollectedSequenceBuiltinInput) (k : PreparedSequenceBuiltinInput → List Result → EvalM α) :
    (prepareSequenceBuiltinInput b metadata collected >>= fun p => k p p.items) =
      (prepareSequenceBuiltinInput b metadata collected >>= fun p => k p collected.items) := by
  unfold prepareSequenceBuiltinInput
  simp only [EvalM.bind_assoc]
  apply emptyPolicy_bind
  split <;> simp only [EvalM.bind_assoc, EvalM.pure_bind]

/-- The preparation keeps the collected items. -/
theorem prepare_items (b : Builtin) (metadata : SequenceBuiltinMetadata) (collected : CollectedSequenceBuiltinInput)
    {s s' : EvalState} {p : PreparedSequenceBuiltinInput}
    (h : (prepareSequenceBuiltinInput b metadata collected).runState s = (.ok p, s')) :
    p.items = collected.items := by
  have e := congrArg (fun m : EvalM (List Result) => m.runState s)
    (prepare_items_bind b metadata collected (fun _ items => (pure items : EvalM (List Result))))
  simp only [EvalM.bind_runState, h] at e
  injection e with e
  injection e

end KatLang.EvalMapLaws
