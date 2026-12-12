import KatLangArityLaws.BreakpointReplay

open KatLang KatLang.EvaluatorCore

/-!
# The stage control check (ledger E-33)

A `map` or `filter` stage is built only over controls its metadata describes (owner decision of 2026-12-08, option 1).
Both engines make the STAGE CONTROL CHECK (`LazyList.checkStageCallback`, C# `CheckStageControls`) when they build the
stage. An empty ordinary Lean collection makes the check before returning. Other Lean constructions make it in
`LazyList.stageCallback` before obtaining the callback cell. A control list the metadata does not describe is refused
with the internal metadata error, over an empty collection too and for a stage that is never read, before any position
is read, cell allocated or request made.

* § 1 THE CHECK. It passes exactly the controls `StageControls` describes — as many as the descriptors, the first
  descriptor the callback slot, its control a supplied cell, and every further control of its declared kind — and then
  is `pure ()` (`check_ok`). The check and the stage adapter refuse every other control list with the same error
  (`check_refused`). The check reads, allocates and requests nothing (`check_stateless`).
* § 2 THE REFUSAL. On a `map` or `filter` binding answer whose controls fail the check, the consumer's outcome is the
  check's error in the state the binding answer left, for every oracle (`current_refuses`): nothing is read, allocated
  or requested after binding.
* § 3 WITNESSES: `map` over an EMPTY collection whose binding answer carries no control is refused
  (`Witness.current_fails`), and so is a supplied cell under metadata that declares no callback slot
  (`Witness.adapter_refuses`).

Behavioral runs, with the diagnostics' exact texts, are in `StageControlCheckGuards.lean`.
-/

namespace KatLang.StageControlCheck

/-! ## 1. The check -/

/-- A CALLBACK CONTROL: a supplied cell. -/
def isCallbackControl : PreparedSequenceBuiltinSuffixArg → Bool
  | .needAlgorithm _ => true
  | _ => false

/-- **THE CONTROLS THE CHECK PASSES**: as many controls as descriptors, the first descriptor the callback slot
    (`.algorithm`) with a callback control, and every further control of its declared kind. -/
def StageControls (descriptors : List SequenceBuiltinSuffixArgDescriptor)
    (controls : List PreparedSequenceBuiltinSuffixArg) : Prop :=
  descriptors.length = controls.length ∧
    ∃ d ds c cs, descriptors = d :: ds ∧ controls = c :: cs ∧ d.kind = .algorithm ∧
      isCallbackControl c = true ∧ LazyList.stageControlMismatch? ds cs 1 = none

/-- The builtins' own `map` and `filter` metadata with ONE supplied cell passes the check, as does any metadata whose
    suffix is exactly one callback slot. -/
theorem stageControls_one {d : SequenceBuiltinSuffixArgDescriptor} (hd : d.kind = .algorithm)
    (c : PreparedSequenceBuiltinSuffixArg) (hc : isCallbackControl c = true) : StageControls [d] [c] :=
  ⟨rfl, d, [], c, [], rfl, rfl, hd, hc, rfl⟩

/-- **THE CHECK PASSES** the controls `StageControls` describes, as `pure ()`: no state is read or changed. -/
theorem check_ok (b : Builtin) (metadata : SequenceBuiltinMetadata) (controls : List PreparedSequenceBuiltinSuffixArg)
    (h : StageControls metadata.suffixArgs controls) : LazyList.checkStageCallback b metadata controls = pure () := by
  obtain ⟨hlen, d, ds, c, cs, hd, rfl, hk, hcb, htail⟩ := h
  unfold LazyList.checkStageCallback expectPreparedSequenceBuiltinSuffixArgAt
  rw [hd] at hlen ⊢
  rw [ite_eq_right (by simp [hlen])]
  dsimp only [List.drop]
  rw [ite_eq_left hk]
  cases c with
  | needAlgorithm _ => simp only [List.tail_cons, htail]
  | value _ | wholeNumber _ | deferred _ => cases hcb

/-- **THE CHECK REFUSES** every other control list. The stage adapter returns the same error. -/
theorem check_refused (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg) (h : ¬ StageControls metadata.suffixArgs controls) :
    ∃ e, LazyList.checkStageCallback b metadata controls = EvalM.error e ∧
      LazyList.stageCallback b metadata controls = EvalM.error e := by
  suffices ∃ e, LazyList.checkStageCallback b metadata controls = EvalM.error e by
    obtain ⟨e, he⟩ := this
    exact ⟨e, he, by rw [LazyList.stageCallback, he]; rfl⟩
  unfold LazyList.checkStageCallback expectPreparedSequenceBuiltinSuffixArgAt
  generalize metadata.suffixArgs = ds at h ⊢
  by_cases hlen : (ds.length != controls.length) = true
  · rw [ite_eq_left hlen]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hlen]
    have hlen' : ds.length = controls.length := by simpa using hlen
    cases ds with
    | nil =>
      cases controls with
      | nil => exact ⟨_, rfl⟩
      | cons c cs => simp at hlen'
    | cons d ds' =>
      cases controls with
      | nil => simp at hlen'
      | cons c cs =>
        dsimp only [List.drop]
        by_cases hk : d.kind = .algorithm
        · rw [ite_eq_left hk]
          cases c with
          | needAlgorithm a =>
            cases ht : LazyList.stageControlMismatch? ds' cs 1 with
            | none => exact absurd ⟨hlen', d, ds', _, cs, rfl, rfl, hk, rfl, ht⟩ h
            | some message => exact ⟨_, by simp only [List.tail_cons, ht]; rfl⟩
          | value _ => exact ⟨_, rfl⟩
          | wholeNumber _ => exact ⟨_, rfl⟩
          | deferred _ => exact ⟨_, rfl⟩
        · rw [ite_eq_right hk]
          exact ⟨_, rfl⟩

/-- The check reads and changes no state: its outcome is the same from every state, which it leaves as it is. -/
theorem check_stateless (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg) :
    ∃ o, ∀ s, (LazyList.checkStageCallback b metadata controls).runState s = (o, s) := by
  by_cases h : StageControls metadata.suffixArgs controls
  · exact ⟨.ok (), fun s => by rw [check_ok b metadata controls h]; rfl⟩
  · obtain ⟨e, he, _⟩ := check_refused b metadata controls h
    exact ⟨.error e, fun s => by rw [he]; rfl⟩

/-- Under one callback slot, a supplied cell is the stage's callback cell: nothing is allocated, read or projected. -/
theorem callbackCell_one (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (hd : d.kind = .algorithm)
    (a : Nat) : LazyList.callbackCell b [d] [.needAlgorithm a] 0 = pure a := by
  obtain ⟨name, kind, deferred⟩ := d
  change kind = .algorithm at hd
  subst hd
  rfl

/-- … so the current adapter transfers a supplied cell wherever the metadata's suffix is that one slot. -/
theorem stageCallback_needAlgorithm (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (a : Nat) :
    LazyList.stageCallback b metadata [.needAlgorithm a] = pure a := by
  unfold LazyList.stageCallback
  have hshape : StageControls metadata.suffixArgs [.needAlgorithm a] := by
    rw [hmd]
    exact stageControls_one hd _ rfl
  rw [check_ok b metadata _ hshape, EvalM.pure_bind]
  rw [hmd]
  exact callbackCell_one b d hd a

/-! ## 2. The refusal -/

/-- The controls of a binding answer that builds a stage: an ordinary collection's or a pending list's. -/
def stageControls? : BoundSequenceBuiltinArguments → Option (List PreparedSequenceBuiltinSuffixArg)
  | .ordinary _ controls => some controls
  | .pendingCandidates _ controls => some controls
  | _ => none

/-- A binding answer whose `map` or `filter` controls pass the check. Every other answer qualifies. -/
def CheckedCallback (b : Builtin) (metadata : SequenceBuiltinMetadata) (bound : BoundSequenceBuiltinArguments) : Prop :=
  (b = .mapBuiltin ∨ b = .filterBuiltin) → ∀ controls, stageControls? bound = some controls →
    StageControls metadata.suffixArgs controls

/-- **THE CONSUMER REFUSES AT CONSTRUCTION** every `map` or `filter` binding answer whose controls the check
    refuses, for every oracle: its outcome is the check's error, in the state the binding answer left. No position is
    read, no cell allocated and no request made after binding, over an empty collection too. -/
theorem current_refuses (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s s' : EvalState}
    {bound : BoundSequenceBuiltinArguments} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hbind : (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s'))
    (hb : b = .mapBuiltin ∨ b = .filterBuiltin) (hcs : stageControls? bound = some controls)
    (hmal : ¬ StageControls metadata.suffixArgs controls) :
    ∃ e, LazyList.checkStageCallback b metadata controls = EvalM.error e ∧
      (EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env).runState s = (.error e, s') := by
  obtain ⟨e, hce, hsc⟩ := check_refused b metadata controls hmal
  refine ⟨e, hce, ?_⟩
  unfold EvalBody.applyBuiltinCountedSequence
  rw [EvalM.bind_runState, hbind]
  cases bound with
  | argumentView _ => cases hcs
  | retainedSlice _ _ => cases hcs
  | pendingCandidates cs controls' =>
    cases hcs
    rcases hb with rfl | rfl
    · simp only [hsc]; rfl
    · simp only [hsc]; rfl
  | ordinary input controls' =>
    cases hcs
    rcases input with ⟨items, numeric⟩
    rcases hb with rfl | rfl
    · cases items with
      | nil => simp only [hce]; rfl
      | cons x xs => simp only [hsc]; rfl
    · cases items with
      | nil => simp only [hce]; rfl
      | cons x xs => simp only [hsc]; rfl

/-! ## 3. Witnesses -/

namespace Witness

/-- `map`'s own metadata: ONE callback slot. -/
def mapMetadata : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? .mapBuiltin).getD {}

/-- The binding answer: an EMPTY ordinary collection, and no control. -/
def bound : BoundSequenceBuiltinArguments := .ordinary { items := [] } []

/-- An oracle that answers the binding request with `bound` and fails every other request with `e`. -/
def oracle (e : Error) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | _ => EvalM.error e

/-- The answer's controls fail the check: `map` declares one control and the answer carries none. -/
theorem not_checked : ¬ CheckedCallback .mapBuiltin mapMetadata bound := by
  intro h
  obtain ⟨hlen, _⟩ := h (.inl rfl) [] rfl
  cases hlen

/-- The consumer refuses that answer: the internal metadata error, `mismatched suffix arguments`. -/
theorem current_fails (e : Error) :
    ∃ e', ((EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty []).runState
      {}).1 = .error e' := ⟨_, rfl⟩

/-- Metadata that declares NO callback slot. -/
def noSlot : SequenceBuiltinMetadata := { suffixArgs := [] }

/-- The adapter refuses a supplied cell under it, allocating nothing. -/
theorem adapter_refuses :
    ∃ e, LazyList.stageCallback .mapBuiltin noSlot [.needAlgorithm 0] = EvalM.error e :=
  ⟨_, rfl⟩

end Witness

end KatLang.StageControlCheck
