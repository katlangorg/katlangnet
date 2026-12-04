import KatLangArityLaws.AliasBindingCellKeyCorrespondence
import KatLangArityLaws.CellInputsErasure
import KatLangArityLaws.MemberStability
import KatLangArityLaws.RuntimeAlias
import KatLangArityLaws.EvaluatorInstallation
import KatLangArityLaws.EvaluatorPublications
import KatLangArityLaws.AddressInvariantHelpers

open KatLang

/-!
# Typed alias binding-cell keys: the former state, transported (ledger E-36, December 2026)

`AliasBindingCellKeyCorrespondence.lean` relates the former textual binding-cell key and its typed
successor, and a former `String × Nat` table to the typed table row by row. This module carries the
STATE through that translation.

1. THE FORMER STATE (§ 1): `FormerEvalState` is HEAD `ad394a6f`'s `EvalState`, its alias table keyed by
   text. Translation (`FormerEvalState.toCurrent`, `toFormer`) maps the table row by row and keeps every
   other component — the heap, the property cache and its active owners, the activations, the counters
   and the R-1 input records. It is a bijection (`toFormer_toCurrent`, `toCurrent_toFormer`).
2. THE FORMER COMPUTATIONS (§ 2): `FormerEvalM` is HEAD's `EvalM` over the former state. A current
   computation runs on a former state through the translation (`lift`). `lift` commutes with `pure` and
   bind.
3. INSTALLATION (§ 3): the three definitions that read or write the table — `aliasBindingCellRecorded`,
   `aliasBindingCell` and `valueViewCell?` — are frozen over the former state and table. From EVERY former
   state, including duplicate and malformed rows, each is the current definition run through the
   translation: the same hit or miss, the same address, the same error and the same final state. The
   installed bare read of a runtime alias is the former cell followed by the unchanged reuse
   (`former_alias_value_installs`).
4. `NavKept` (§ 4): HEAD's relation over the former states is the current relation of the translated
   states, in both directions, so every production operation preserves the first match of every recorded key
   (`former_production_navKept`).
5. CANONICALITY (§ 5): the former cell is read from its record, shared by every use with the same FORMER
   key, and canonical on a valid chain — HEAD's statements over the former table, derived from the current
   ones.
6. PUBLICATION (§ 6): a former record written under a key absent at an earlier state is the current record
   under the translated key, absent in the translated table (`EvaluatorCacheLaws.WriteFrame.aliasAfter`).
   The property access preserves recorded lookups (`former_navKept_publication_step`). HEAD's address
   invariant over a former state is the current one of its translation, member for member, invalid
   addresses included (`formerInv_iff`), and every publication discipline transfers (`former_pubDisc`).
7. LEGACY RETRACTION (§ 7): the erasure of the frozen R-1 layer (`CellInputsErasure.LegacyEvalState.erase`)
   is HEAD's erasure followed by this translation, and its derivation is the translation followed by HEAD's
   derivation, so HEAD's retraction statements hold over the former states unchanged.
8. THE FORMER STATEMENTS (§ 8): the RuntimeAlias and HostScopeIdentity statements that named the textual
   key, restated over the frozen key with their original conclusions.

What is NOT proved: that the evaluator bodies outside the three frozen definitions are one computation over
both states. They never read or write the table: this is source evidence (the change to `KatLang.lean`
retypes the field, the key builders and the two lookups only).
-/

namespace KatLang.AliasBindingCellStateTransport

open KatLang.AliasBindingCellKeyCorrespondence
open KatLang.CallPlan (bind_run get_run modify_run pure_run)

/-! ## 1. The former state -/

/-- HEAD `ad394a6f`'s `EvalState`: every field as it stood, the alias table keyed by text. -/
structure FormerEvalState where
  needs : Array NeedCell := #[]
  zeroArgPropertyCache : ZeroArgPropertyCache := []
  activeZeroArgProperties : List ZeroArgPropertyCacheKey := []
  nextBindingContext : Nat := 1
  lexicalActivations : Array ParameterActivation := #[]
  nextRuntimeDeclaration : Nat := 0
  aliasCells : List (String × Nat) := []
  tickCounter : Nat := 0
  cellInputs : CellRecords := {}

/-- A former state as a current state: the alias table translated row by row, every other field kept. -/
def FormerEvalState.toCurrent (s : FormerEvalState) : EvalState :=
  { needs := s.needs, zeroArgPropertyCache := s.zeroArgPropertyCache,
    activeZeroArgProperties := s.activeZeroArgProperties, nextBindingContext := s.nextBindingContext,
    lexicalActivations := s.lexicalActivations, nextRuntimeDeclaration := s.nextRuntimeDeclaration,
    aliasCells := cellsOf s.aliasCells, tickCounter := s.tickCounter, cellInputs := s.cellInputs }

/-- A current state as a former state: the alias table written back as text, every other field kept. -/
def toFormer (s : EvalState) : FormerEvalState :=
  { needs := s.needs, zeroArgPropertyCache := s.zeroArgPropertyCache,
    activeZeroArgProperties := s.activeZeroArgProperties, nextBindingContext := s.nextBindingContext,
    lexicalActivations := s.lexicalActivations, nextRuntimeDeclaration := s.nextRuntimeDeclaration,
    aliasCells := textsOf s.aliasCells, tickCounter := s.tickCounter, cellInputs := s.cellInputs }

@[simp] theorem toFormer_toCurrent (s : FormerEvalState) : toFormer s.toCurrent = s := by
  cases s
  simp only [toFormer, FormerEvalState.toCurrent, textsOf_cellsOf]

@[simp] theorem toCurrent_toFormer (s : EvalState) : (toFormer s).toCurrent = s := by
  cases s
  simp only [toFormer, FormerEvalState.toCurrent, cellsOf_textsOf]

theorem toCurrent_injective {s t : FormerEvalState} (h : s.toCurrent = t.toCurrent) : s = t := by
  rw [← toFormer_toCurrent s, h, toFormer_toCurrent]

theorem toCurrent_eq_iff (s : FormerEvalState) (t : EvalState) : s.toCurrent = t ↔ s = toFormer t := by
  constructor
  · intro h
    rw [← h, toFormer_toCurrent]
  · intro h
    rw [h, toCurrent_toFormer]

/-- Every component but the alias table is kept, and the table is translated row by row. -/
@[simp] theorem toCurrent_aliasCells (s : FormerEvalState) : s.toCurrent.aliasCells = cellsOf s.aliasCells := rfl
@[simp] theorem toCurrent_needs (s : FormerEvalState) : s.toCurrent.needs = s.needs := rfl
@[simp] theorem toCurrent_zeroArgPropertyCache (s : FormerEvalState) :
    s.toCurrent.zeroArgPropertyCache = s.zeroArgPropertyCache := rfl
@[simp] theorem toCurrent_activeZeroArgProperties (s : FormerEvalState) :
    s.toCurrent.activeZeroArgProperties = s.activeZeroArgProperties := rfl
@[simp] theorem toCurrent_lexicalActivations (s : FormerEvalState) :
    s.toCurrent.lexicalActivations = s.lexicalActivations := rfl
@[simp] theorem toCurrent_nextRuntimeDeclaration (s : FormerEvalState) :
    s.toCurrent.nextRuntimeDeclaration = s.nextRuntimeDeclaration := rfl
@[simp] theorem toCurrent_cellInputs (s : FormerEvalState) : s.toCurrent.cellInputs = s.cellInputs := rfl
@[simp] theorem toFormer_aliasCells (s : EvalState) : (toFormer s).aliasCells = textsOf s.aliasCells := rfl
@[simp] theorem toFormer_needs (s : EvalState) : (toFormer s).needs = s.needs := rfl
@[simp] theorem toFormer_lexicalActivations (s : EvalState) :
    (toFormer s).lexicalActivations = s.lexicalActivations := rfl
@[simp] theorem toFormer_nextRuntimeDeclaration (s : EvalState) :
    (toFormer s).nextRuntimeDeclaration = s.nextRuntimeDeclaration := rfl

/-- A write of the former table is the write of the translated table. -/
theorem toCurrent_withCells (s : FormerEvalState) (t : List (String × Nat)) :
    ({ s with aliasCells := t } : FormerEvalState).toCurrent = { s.toCurrent with aliasCells := cellsOf t } := rfl

theorem toFormer_withCells (s : EvalState) (t : List (AliasBindingCellKey × Nat)) :
    toFormer { s with aliasCells := t } = { toFormer s with aliasCells := textsOf t } := rfl

/-- The empty states correspond. -/
theorem toCurrent_empty : ({} : FormerEvalState).toCurrent = EvalState.empty := rfl

/-! ## 2. The former computations -/

/-- HEAD's `EvalM`, over the former state; its instances are HEAD's, verbatim. -/
structure FormerEvalM (α : Type) where
  runState : ExceptT Error (StateM FormerEvalState) α

instance : Monad FormerEvalM where
  pure a := ⟨pure a⟩
  bind m f := ⟨m.runState >>= fun a => (f a).runState⟩

instance : MonadStateOf FormerEvalState FormerEvalM where
  get := ⟨get⟩
  set s := ⟨set s⟩
  modifyGet f := ⟨modifyGet f⟩

theorem FormerEvalM.ext {α : Type} {m n : FormerEvalM α} (h : ∀ s, m.runState s = n.runState s) : m = n := by
  cases m
  cases n
  congr
  funext s
  exact h s

theorem FormerEvalM.bind_runState {α β : Type} (m : FormerEvalM α) (f : α → FormerEvalM β) (s : FormerEvalState) :
    (m >>= f).runState s =
      (match m.runState s with
       | (.ok a, next) => (f a).runState next
       | (.error e, next) => (.error e, next)) := by
  show (ExceptT.bind m.runState (fun a => (f a).runState)).run s = _
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, bind, StateT.bind]
  rcases m.runState s with ⟨r, next⟩
  cases r <;> rfl

theorem former_pure_runState {α : Type} (a : α) (s : FormerEvalState) :
    (pure a : FormerEvalM α).runState s = (.ok a, s) := rfl

theorem former_get_runState (s : FormerEvalState) :
    (get : FormerEvalM FormerEvalState).runState s = (.ok s, s) := rfl

theorem former_modify_runState (f : FormerEvalState → FormerEvalState) (s : FormerEvalState) :
    (modify f : FormerEvalM Unit).runState s = (.ok (), f s) := rfl

/-- A current computation over the former states: run from the translated state, its final state written
    back. -/
def lift {α : Type} (m : EvalM α) : FormerEvalM α :=
  ⟨fun s => ((m.runState s.toCurrent).1, toFormer (m.runState s.toCurrent).2)⟩

theorem lift_runState {α : Type} (m : EvalM α) (s : FormerEvalState) :
    (lift m).runState s = ((m.runState s.toCurrent).1, toFormer (m.runState s.toCurrent).2) := rfl

/-- A lifted run's outcome and final state are the current run's, translated. -/
theorem lift_runState_eq_iff {α : Type} (m : EvalM α) (s t : FormerEvalState) (o : Except Error α) :
    (lift m).runState s = (o, t) ↔ m.runState s.toCurrent = (o, t.toCurrent) := by
  rw [lift_runState]
  rcases m.runState s.toCurrent with ⟨r, u⟩
  dsimp only
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [toCurrent_toFormer]
  · intro h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    rw [h2, toFormer_toCurrent]

theorem lift_pure {α : Type} (a : α) : lift (pure a : EvalM α) = pure a :=
  FormerEvalM.ext fun s => by
    rw [lift_runState, former_pure_runState, pure_run, toFormer_toCurrent]

theorem lift_bind {α β : Type} (m : EvalM α) (f : α → EvalM β) :
    lift (m >>= f) = lift m >>= fun a => lift (f a) :=
  FormerEvalM.ext fun s => by
    rw [lift_runState, FormerEvalM.bind_runState, lift_runState, bind_run]
    rcases m.runState s.toCurrent with ⟨r, t⟩
    cases r with
    | error e => rfl
    | ok a => simp only [lift_runState, toCurrent_toFormer]

/-- The `get` of a current computation reads the translated state. -/
theorem lift_get_bind {α : Type} (f : EvalState → EvalM α) :
    lift ((get : EvalM EvalState) >>= f) = (get : FormerEvalM FormerEvalState) >>= fun s => lift (f s.toCurrent) :=
  FormerEvalM.ext fun s => by
    rw [lift_runState, FormerEvalM.bind_runState, former_get_runState, bind_run, get_run]
    rfl

/-! ## 3. Installation: the three definitions over the table, frozen (HEAD `ad394a6f`)

The copies differ from HEAD's text in their names, in the former key (`legacyAliasBindingCellKey`), in
reading the key and the row's context from the translated state (both read the activation array alone,
`legacyAliasBindingCellKey_activations`), and in running the steps that never touch the table — entering
the alias's body, supplying the row and opening its input record — as the current steps through the
translation (`lift`). -/

/-- `aliasBindingCellRecorded` at HEAD `ad394a6f`, over the former table. -/
def formerAliasBindingCellRecorded (wired : Algorithm) (target : Expr) (ctx : EvalCtx) : FormerEvalM Nat := do
  let state ← get
  let key := legacyAliasBindingCellKey wired ctx state.toCurrent
  match lookupAssoc key state.aliasCells with
  | some address => pure address
  | none =>
    let declaringCtx ← lift (enterAlgorithmBody wired (aliasCellContext wired ctx state.toCurrent) [])
    let entered ← get
    let address ← lift (supplyNeed target { declaringCtx with inputRecord := some entered.needs.size } [])
    lift (recordCellInputs address state.lexicalActivations.size (aliasReuseRefusal wired))
    modify fun s => { s with aliasCells := (key, address) :: s.aliasCells }
    pure address

/-- `aliasBindingCell` at HEAD `ad394a6f`, over the former table. -/
def formerAliasBindingCell (wired : Algorithm) (target : Expr) (ctx : EvalCtx) : FormerEvalM Nat :=
  match target with
  | .param _ => lift (supplyNeed target (ctx.push wired) [])
  | _ => formerAliasBindingCellRecorded wired target ctx

/-- `valueViewCell?` at HEAD `ad394a6f`, over the former table. -/
def formerValueViewCell? (a : Algorithm) (ctx : EvalCtx) : FormerEvalM (Option Nat) := do
  match a with
  | .mk _ [] _ _ [_] _ =>
      let state ← get
      pure (lookupAssoc (legacyAliasBindingCellKey a ctx state.toCurrent) state.aliasCells)
  | _ => pure none

/-- The lookup of a use in a translated state is the former lookup in the former table. -/
theorem lookup_toCurrent (wired : Algorithm) (ctx : EvalCtx) (s : FormerEvalState) :
    lookupAliasCell (aliasBindingCellKey wired ctx s.toCurrent) s.toCurrent.aliasCells =
      lookupAssoc (legacyAliasBindingCellKey wired ctx s.toCurrent) s.aliasCells :=
  lookup_aliasBindingCellKey wired ctx s.toCurrent s.aliasCells

/-- **THE FORMER INSTALLATION IS THE CURRENT ONE, TRANSLATED**, from every former state: a recorded former key
    is read (the first matching row, whatever duplicates or malformed rows the table holds), and a missing
    one is established exactly as the current definition does, the former record holding the former key. -/
theorem formerAliasBindingCellRecorded_eq (wired : Algorithm) (target : Expr) (ctx : EvalCtx) :
    formerAliasBindingCellRecorded wired target ctx = lift (aliasBindingCellRecorded wired target ctx) :=
  FormerEvalM.ext fun s => by
    rw [lift_runState]
    simp only [formerAliasBindingCellRecorded, aliasBindingCellRecorded, FormerEvalM.bind_runState,
      former_get_runState, bind_run, get_run, lookup_toCurrent]
    cases hl : lookupAssoc (legacyAliasBindingCellKey wired ctx s.toCurrent) s.aliasCells with
    | some address =>
      simp only [former_pure_runState, pure_run, toFormer_toCurrent]
    | none =>
      simp only [FormerEvalM.bind_runState, former_get_runState, lift_runState, bind_run, get_run]
      rcases (enterAlgorithmBody wired (aliasCellContext wired ctx s.toCurrent) []).runState s.toCurrent
        with ⟨_ | declaringCtx, t₁⟩
      · rfl
      · dsimp only
        simp only [toCurrent_toFormer, toFormer_needs]
        rcases (supplyNeed target { declaringCtx with inputRecord := some t₁.needs.size } []).runState t₁
          with ⟨_ | address, t₂⟩
        · rfl
        · dsimp only
          simp only [toCurrent_toFormer, toCurrent_lexicalActivations]
          rcases (recordCellInputs address s.lexicalActivations.size (aliasReuseRefusal wired)).runState t₂
            with ⟨_ | u, t₃⟩
          · rfl
          · dsimp only
            simp only [former_modify_runState, modify_run, former_pure_runState, pure_run, toFormer_withCells,
              textsOf_install]
            rfl

theorem formerAliasBindingCell_eq (wired : Algorithm) (target : Expr) (ctx : EvalCtx) :
    formerAliasBindingCell wired target ctx = lift (aliasBindingCell wired target ctx) := by
  cases target <;> first
    | rfl
    | exact formerAliasBindingCellRecorded_eq wired _ ctx

theorem formerValueViewCell_eq (a : Algorithm) (ctx : EvalCtx) :
    formerValueViewCell? a ctx = lift (valueViewCell? a ctx) :=
  FormerEvalM.ext fun s => by
    rw [lift_runState]
    unfold formerValueViewCell? valueViewCell?
    split
    · simp only [FormerEvalM.bind_runState, former_get_runState, former_pure_runState, bind_run, get_run,
        pure_run, lookup_toCurrent, toFormer_toCurrent]
    · simp only [former_pure_runState, pure_run, toFormer_toCurrent]

/-- **THE INSTALLED BARE READ.** The bare read of a runtime alias whose row is no parameter, run on a former
    state, is the FORMER binding cell followed by the reuse of that cell, which never reads the table. -/
theorem former_alias_value_installs (rec : EvalRec) (p : Option ScopeCtx) (o : List Expr) (pr : List PropDef)
    (target : Expr) (d : Option PropertyIdentity) (reference : Bool) (ctx : EvalCtx) (env : ValEnv)
    (h : ∀ x, target ≠ .param x) :
    lift (EvalBody.aliasValue rec (.alias p o pr target d reference) ctx env) =
      (formerAliasBindingCell (.alias p o pr target d reference) target ctx >>= fun cell =>
        lift (reuseRetainedCell cell ctx (rec.demandNeedRecursive cell))) := by
  rw [KatLang.EvaluatorInstallation.alias_value_installs rec p o pr target d reference ctx env h, lift_bind,
    formerAliasBindingCell_eq]

/-- The callable path projects the same recorded address. Reuse preserves the reader's refusal,
    projection failure, terminal absence or selected target identity, together with the final state. -/
theorem former_runtimeAliasStepWith (project : Nat → EvalM (Option Algorithm)) (owner : Algorithm)
    (target : Expr) (ctx : EvalCtx) :
    lift (runtimeAliasStepWith project owner target ctx) = (do
      let cell ← formerAliasBindingCell owner target ctx
      match ← lift (reuseRetainedCell cell ctx (project cell)) with
      | none => pure .terminal
      | some identity => pure (.continue identity) : FormerEvalM RuntimeAliasStep) := by
  simp only [runtimeAliasStepWith, lift_bind, formerAliasBindingCell_eq]
  congr 1
  funext cell
  congr 1
  funext outcome
  cases outcome <;> exact lift_pure _

/-! ## 4. `NavKept` -/

/-- `MemberStability.NavKept` at HEAD `ad394a6f`, over the former states. -/
def FormerNavKept (s t : FormerEvalState) : Prop :=
  (∀ (key : String) (a : Nat), lookupAssoc key s.aliasCells = some a → lookupAssoc key t.aliasCells = some a) ∧
  s.nextRuntimeDeclaration ≤ t.nextRuntimeDeclaration

/-- HEAD's relation and the current relation preserve the same first matching addresses, including
    lookups in tables with duplicates and malformed keys. -/
theorem formerNavKept_iff (s t : FormerEvalState) :
    FormerNavKept s t ↔ MemberStability.NavKept s.toCurrent t.toCurrent := by
  constructor
  · rintro ⟨hk, hn⟩
    refine ⟨fun key a h => ?_, hn⟩
    rw [toCurrent_aliasCells, ← fromText_keyText key, lookup_cellsOf] at h ⊢
    exact hk _ a h
  · rintro ⟨hk, hn⟩
    refine ⟨fun key a h => ?_, hn⟩
    have := hk (fromText key) a (by rw [toCurrent_aliasCells, lookup_cellsOf]; exact h)
    rwa [toCurrent_aliasCells, lookup_cellsOf] at this

theorem navKept_iff_former (s t : EvalState) :
    MemberStability.NavKept s t ↔ FormerNavKept (toFormer s) (toFormer t) := by
  rw [formerNavKept_iff, toCurrent_toFormer, toCurrent_toFormer]

/-- Every current computation that keeps `NavKept` keeps HEAD's relation through the translation. -/
theorem former_navKept_of_preserves {α : Type} {m : EvalM α} (hm : EvaluatorCore.Preserves MemberStability.NavKept m)
    (s : FormerEvalState) : FormerNavKept s ((lift m).runState s).2 := by
  rw [formerNavKept_iff, lift_runState]
  dsimp only
  rw [toCurrent_toFormer]
  exact hm s.toCurrent

/-- Every production operation preserves successful former lookups and never moves the
    runtime-declaration counter back. -/
theorem former_production_navKept (c : EvalCall) (s : FormerEvalState) :
    FormerNavKept s ((lift (evalUnbounded c)).runState s).2 :=
  former_navKept_of_preserves (MemberStability.production_navKept c) s

/-- HEAD's deletion witness, over the former table: a state holding a row is not kept by the state
    without its table. -/
theorem former_not_kept_withoutCells {s : FormerEvalState} {key : String} {a : Nat}
    (h : lookupAssoc key s.aliasCells = some a) : ¬ FormerNavKept s { s with aliasCells := [] } := by
  intro e
  have := e.1 key a h
  cases this

/-- Navigation extensions preserve the first address of every former text, including raw keys. -/
theorem formerNavExt_aliasCell {s t : FormerEvalState} (h : MemberStability.NavExt s.toCurrent t.toCurrent)
    {key : String} {a : Nat} (hk : lookupAssoc key s.aliasCells = some a) :
    lookupAssoc key t.aliasCells = some a :=
  ((formerNavKept_iff s t).mpr h.kept).1 key a hk

theorem formerNavExt_not_withoutAliasCells {s : FormerEvalState} {key : String} {a : Nat}
    (h : lookupAssoc key s.aliasCells = some a) :
    ¬ MemberStability.NavExt s.toCurrent ({ s with aliasCells := [] } : FormerEvalState).toCurrent :=
  fun ext => former_not_kept_withoutCells h ((formerNavKept_iff _ _).mpr ext.kept)

/-! ## 5. Canonicality, over the former table -/

/-- A recorded former key is read: nothing is supplied, allocated, entered or written. -/
theorem formerAliasBindingCell_recorded (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s : FormerEvalState)
    (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : lookupAssoc (legacyAliasBindingCellKey wired ctx s.toCurrent) s.aliasCells = some a) :
    (formerAliasBindingCell wired target ctx).runState s = (.ok a, s) := by
  rw [formerAliasBindingCell_eq, lift_runState_eq_iff]
  apply KatLang.RuntimeAliasLaws.aliasBindingCell_recorded wired target ctx s.toCurrent a hnp
  rw [lookup_toCurrent]
  exact h

/-- The full miss equation over the former state, including the fresh address, the supplied row,
    its input record and the first table entry. -/
theorem formerAliasBindingCell_establishes (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s : FormerEvalState)
    (hnp : ∀ n, target ≠ .param n)
    (hl : lookupAssoc (legacyAliasBindingCellKey wired ctx s.toCurrent) s.aliasCells = none) :
    ∃ c u, (lift (enterAlgorithmBody wired (aliasCellContext wired ctx s.toCurrent) [])).runState s = (.ok c, u)
      ∧ u.needs = s.needs ∧ u.aliasCells = s.aliasCells
      ∧ KatLang.OwnerContextStability.ActivationPrefix s.toCurrent u.toCurrent
      ∧ (formerAliasBindingCell wired target ctx).runState s =
          (.ok u.needs.size, { u with
            needs := u.needs.push { suspension := .expression target { c with inputRecord := some u.needs.size } [] },
            cellInputs := { u.cellInputs with records :=
              (u.needs.size, { watermark := s.lexicalActivations.size, refusal := aliasReuseRefusal wired }) ::
                u.cellInputs.records },
            aliasCells := (legacyAliasBindingCellKey wired ctx s.toCurrent, u.needs.size) :: u.aliasCells }) := by
  obtain ⟨c, u, he, hn, ht, hp, hr⟩ := RuntimeAliasLaws.aliasBindingCell_establishes wired target ctx s.toCurrent hnp
    ((lookup_toCurrent wired ctx s).trans hl)
  refine ⟨c, toFormer u, ?_, hn, ?_, ?_, ?_⟩
  · simp only [lift_runState, he]
  · rw [toFormer_aliasCells, ht, toCurrent_aliasCells, textsOf_cellsOf]
  · simpa only [toCurrent_toFormer] using hp
  · simp only [formerAliasBindingCell_eq, lift_runState, hr]
    simp only [toFormer, textsOf_cons, keyText_aliasBindingCellKey, toCurrent_lexicalActivations]

/-- **One cell per former key.** After a successful use, every use whose FORMER key in the resulting state is
    that use's former key returns the same cell and changes nothing. -/
theorem formerAliasBindingCell_shared (wired wired' : Algorithm) (target : Expr) (ctx ctx' : EvalCtx)
    (s t : FormerEvalState) (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : (formerAliasBindingCell wired target ctx).runState s = (.ok a, t))
    (hkey : legacyAliasBindingCellKey wired' ctx' t.toCurrent = legacyAliasBindingCellKey wired ctx s.toCurrent) :
    (formerAliasBindingCell wired' target ctx').runState t = (.ok a, t) := by
  rw [formerAliasBindingCell_eq, lift_runState_eq_iff] at h ⊢
  exact KatLang.RuntimeAliasLaws.aliasBindingCell_shared wired wired' target ctx ctx' s.toCurrent t.toCurrent a hnp h
    (aliasBindingCellKey_eq_of_legacy hkey)

/-- **Canonical binding cell, over the former table**, on a declaring chain whose searches are valid. -/
theorem formerAliasBindingCell_canonical (wired : Algorithm) (target : Expr) (ctx : EvalCtx) (s t : FormerEvalState)
    (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (hv : KatLang.OwnerContextStability.OwnerSearchValid wired.parent s.toCurrent)
    (hi : KatLang.InnerPropertyLifetime.InvocationSearchValid wired.parent s.toCurrent)
    (h : (formerAliasBindingCell wired target ctx).runState s = (.ok a, t)) :
    (formerAliasBindingCell wired target ctx).runState t = (.ok a, t) := by
  rw [formerAliasBindingCell_eq, lift_runState_eq_iff] at h ⊢
  exact KatLang.RuntimeAliasLaws.aliasBindingCell_canonical wired target ctx s.toCurrent t.toCurrent a hnp hv hi h

theorem formerAliasBindingCell_canonical_exported (wired : Algorithm) (target : Expr) (ctx : EvalCtx)
    (s t : FormerEvalState) (a : Nat) (hnp : ∀ n, target ≠ .param n) (hexp : aliasCellIsExported wired = true)
    (hi : KatLang.InnerPropertyLifetime.InvocationSearchValid wired.parent s.toCurrent)
    (h : (formerAliasBindingCell wired target ctx).runState s = (.ok a, t)) :
    (formerAliasBindingCell wired target ctx).runState t = (.ok a, t) := by
  rw [formerAliasBindingCell_eq, lift_runState_eq_iff] at h ⊢
  exact RuntimeAliasLaws.aliasBindingCell_canonical_exported wired target ctx _ _ a hnp hexp hi h

/-- The value view reads exactly its alias's former row, and changes nothing. -/
theorem formerValueViewCell_reads_only (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) (ctx : EvalCtx) (s : FormerEvalState) :
    (formerValueViewCell? (Algorithm.alias p op pr target id reference).aliasPropertyView ctx).runState s
      = (.ok (lookupAssoc (legacyAliasBindingCellKey (Algorithm.alias p op pr target id reference) ctx s.toCurrent)
          s.aliasCells), s) := by
  rw [formerValueViewCell_eq, lift_runState_eq_iff, KatLang.RuntimeAliasLaws.valueViewCell_reads_only,
    lookup_toCurrent]

/-! ## 6. Publication -/

/-- THE RECORD OF A CELL: a former row written after a former miss is the current row under the translated
    key, after a miss in the translated table (`EvaluatorCacheLaws.WriteFrame.aliasAfter`'s write). -/
theorem toCurrent_record (t : FormerEvalState) (key : String) (address : Nat) :
    ({ t with aliasCells := (key, address) :: t.aliasCells } : FormerEvalState).toCurrent =
      { t.toCurrent with aliasCells := (fromText key, address) :: t.toCurrent.aliasCells } := rfl

theorem former_fresh_iff (s : FormerEvalState) (key : String) :
    lookupAliasCell (fromText key) s.toCurrent.aliasCells = none ↔ lookupAssoc key s.aliasCells = none := by
  rw [toCurrent_aliasCells, lookup_cellsOf]

/-- Every write-framed relation accepts the former record under a former key absent at an earlier related
    state, read through the translation. -/
theorem former_aliasAfter {R : EvalState → EvalState → Prop} [KatLang.EvaluatorCacheLaws.WriteFrame R]
    (s t : FormerEvalState) (key : String) (address : Nat) (h : R s.toCurrent t.toCurrent)
    (hfresh : lookupAssoc key s.aliasCells = none) :
    R s.toCurrent ({ t with aliasCells := (key, address) :: t.aliasCells } : FormerEvalState).toCurrent := by
  rw [toCurrent_record]
  exact KatLang.EvaluatorCacheLaws.WriteFrame.aliasAfter _ _ _ _ h ((former_fresh_iff s key).mpr hfresh)

/-- Property publication preserves every successful former lookup. Its own writes touch the cache and
    its owner set, and the recursive answer covers its calculation. -/
theorem former_navKept_publication_step (rec : EvalRec)
    (hrec : ∀ c, EvaluatorCore.Preserves MemberStability.NavKept (rec c))
    (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef)
    (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest)
    (s : FormerEvalState) :
    FormerNavKept s ((lift (EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm
      ctx env request)).runState s).2 :=
  former_navKept_of_preserves
    (MemberStability.navKept_publication_step rec hrec accessKind owner binding resolvedAlgorithm ctx env request) s

/-- `AddressInvariant.Inv` at HEAD `ad394a6f`, over the former states. -/
structure FormerInv (s : FormerEvalState) : Prop where
  collectors : KatLang.NeedControl.Allocation.ValidCollectorHeap s.needs
  cells : ∀ (a : Nat) (c : NeedCell), s.needs[a]? = some c → AddressInvariant.CellV s.needs c
  activations : ∀ (i : Nat) (act : ParameterActivation), s.lexicalActivations[i]? = some act →
    AddressInvariant.ActV s.needs act
  cache : ∀ p ∈ s.zeroArgPropertyCache, AddressInvariant.CRV s.needs p.2
  aliasCells : ∀ p ∈ s.aliasCells, p.2 < s.needs.size

/-- **ADDRESS VALIDITY, member for member**: HEAD's invariant of a former state is the current invariant of its
    translation, for every former state, rows with invalid addresses included. -/
theorem formerInv_iff (s : FormerEvalState) : FormerInv s ↔ AddressInvariant.Inv s.toCurrent := by
  constructor
  · rintro ⟨c1, c2, c3, c4, c5⟩
    refine ⟨c1, c2, c3, c4, ?_⟩
    rintro ⟨k, a⟩ m
    exact c5 (keyText k, a) ((mem_cellsOf s.aliasCells k a).mp m)
  · rintro ⟨c1, c2, c3, c4, c5⟩
    refine ⟨c1, c2, c3, c4, ?_⟩
    rintro ⟨k, a⟩ m
    exact c5 (fromText k, a) ((mem_cellsOf s.aliasCells (fromText k) a).mpr (by rw [text_fromText]; exact m))

theorem formerInv_aliasCell {s : FormerEvalState} (vs : FormerInv s) (key : String) (a : Nat)
    (ha : a < s.needs.size) : FormerInv { s with aliasCells := (key, a) :: s.aliasCells } := by
  apply (formerInv_iff _).mpr
  rw [toCurrent_record]
  exact AddressInvariant.inv_aliasCell ((formerInv_iff s).mp vs) (fromText key) a ha

theorem formerGotV_aliasCell {s : FormerEvalState} {heap : Array NeedCell}
    (v : AddressInvariant.GotV s.toCurrent heap) {key : String} {a : Nat}
    (e : lookupAssoc key s.aliasCells = some a) : a < heap.size := by
  apply AddressInvariant.GotV.aliasCell v (k := fromText key)
  rwa [toCurrent_aliasCells, lookup_cellsOf]

/-- The publication of CALLABLE identities reads the heap alone: every publication discipline of a current
    computation holds through the translation. -/
theorem former_pubDisc {α : Type} {m : EvalM α} (hm : Publications.PubDisc m) (s : FormerEvalState) :
    Publications.PubHeapKept s.needs ((lift m).runState s).2.needs :=
  hm s.toCurrent

/-! ## 7. The retraction of the frozen R-1 layer -/

/-- `CellInputsErasure.LegacyEvalState.erase` at HEAD `ad394a6f`: into the former state, the table kept. -/
def formerErase (s : CellInputsErasure.LegacyEvalState) : FormerEvalState :=
  { needs := s.needs, zeroArgPropertyCache := s.zeroArgPropertyCache,
    activeZeroArgProperties := s.activeZeroArgProperties, nextBindingContext := s.nextBindingContext,
    lexicalActivations := s.lexicalActivations, nextRuntimeDeclaration := s.nextRuntimeDeclaration,
    aliasCells := s.aliasCells, tickCounter := s.tickCounter, cellInputs := s.cellInputs.erase }

/-- `CellInputsErasure.withLeastState` at HEAD `ad394a6f`: from the former state, the table kept. -/
def formerWithLeastState (s : FormerEvalState) : CellInputsErasure.LegacyEvalState :=
  { needs := s.needs, zeroArgPropertyCache := s.zeroArgPropertyCache,
    activeZeroArgProperties := s.activeZeroArgProperties, nextBindingContext := s.nextBindingContext,
    lexicalActivations := s.lexicalActivations, nextRuntimeDeclaration := s.nextRuntimeDeclaration,
    aliasCells := s.aliasCells, tickCounter := s.tickCounter,
    cellInputs := CellInputsErasure.withLeastInputs s.cellInputs }

/-- The erasure is HEAD's erasure followed by the translation of the table. -/
theorem erase_eq_formerErase (s : CellInputsErasure.LegacyEvalState) : s.erase = (formerErase s).toCurrent := rfl

/-- The derivation is the translation of the table followed by HEAD's derivation. -/
theorem withLeastState_eq_former (s : EvalState) :
    CellInputsErasure.withLeastState s = formerWithLeastState (toFormer s) := rfl

/-- HEAD's right inverse, over the former states. -/
theorem formerErase_formerWithLeastState (s : FormerEvalState) : formerErase (formerWithLeastState s) = s := by
  cases s
  simp only [formerErase, formerWithLeastState, CellInputsErasure.erase_withLeastInputs]

/-- HEAD's statement of `CellInputsErasure.erase_aliasCells`, over the former erasure. -/
theorem formerErase_aliasCells (s : CellInputsErasure.LegacyEvalState) : (formerErase s).aliasCells = s.aliasCells := rfl

/-- HEAD's characterization of the consistent states, over the former erasure. -/
theorem former_consistent_state_iff_derived (s : CellInputsErasure.LegacyEvalState) :
    s.Consistent ↔ formerWithLeastState (formerErase s) = s := by
  rw [CellInputsErasure.consistent_state_iff_derived, erase_eq_formerErase, withLeastState_eq_former,
    toFormer_toCurrent]

/-- The current retraction and HEAD's agree on every former state. -/
theorem withLeastState_erase_eq_former (s : CellInputsErasure.LegacyEvalState) :
    CellInputsErasure.withLeastState s.erase = formerWithLeastState (formerErase s) := by
  rw [erase_eq_formerErase, withLeastState_eq_former, toFormer_toCurrent]

/-! ## 8. The former statements over the frozen key

`HostScopeIdentity` and `RuntimeAlias` keep their names and statements, now over the typed key. Each
statement below is the one that named the textual key at HEAD `ad394a6f`, with the frozen key in its
place and the same conclusion, derived from its typed successor. -/

theorem legacyAliasBindingCellKey_separates (a b : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (h : hostMarks 0 (ScopeCtx.hostChainOf a.parent) ≠ hostMarks 0 (ScopeCtx.hostChainOf b.parent)) :
    legacyAliasBindingCellKey a ctx s ≠ legacyAliasBindingCellKey b ctx' s' :=
  fun e => HostScopeIdentity.aliasBindingCellKey_separates a b ctx ctx' s s' h (aliasBindingCellKey_eq_of_legacy e)

theorem legacyAliasBindingCellKey_separates_ancestor (a b : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (i t : Nat) (l : ScopeCtx)
    (hl : a.parent.bind (fun sc => sc.ancestor? i) = some l) (ht : l.declarationId = some (.host t))
    (hl' : ∀ l', b.parent.bind (fun sc => sc.ancestor? i) = some l' → l'.declarationId ≠ some (.host t)) :
    legacyAliasBindingCellKey a ctx s ≠ legacyAliasBindingCellKey b ctx' s' :=
  fun e => HostScopeIdentity.aliasBindingCellKey_separates_ancestor a b ctx ctx' s s' i t l hl ht hl'
    (aliasBindingCellKey_eq_of_legacy e)

theorem legacyAliasBindingCellKey_separates_components (a b : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (h : hostMarks 0 (ScopeCtx.componentChainOf a.parent) ≠ hostMarks 0 (ScopeCtx.componentChainOf b.parent)) :
    legacyAliasBindingCellKey a ctx s ≠ legacyAliasBindingCellKey b ctx' s' :=
  fun e => HostScopeIdentity.aliasBindingCellKey_separates_components a b ctx ctx' s s' h
    (aliasBindingCellKey_eq_of_legacy e)

theorem legacyAliasBindingCellKey_eq_of_components (a b : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (hm : hostMarks 0 (ScopeCtx.hostChainOf a.parent) = hostMarks 0 (ScopeCtx.hostChainOf b.parent))
    (hc : hostMarks 0 (ScopeCtx.componentChainOf a.parent) = hostMarks 0 (ScopeCtx.componentChainOf b.parent))
    (hd : PropertyIdentity.callableDeclaration a.declarationId = PropertyIdentity.callableDeclaration b.declarationId)
    (hs : aliasBindingCellScopeOwnerKey a = aliasBindingCellScopeOwnerKey b)
    (hb : aliasCellBindingContext a ctx s = aliasCellBindingContext b ctx' s') :
    legacyAliasBindingCellKey a ctx s = legacyAliasBindingCellKey b ctx' s' :=
  legacy_eq_of_aliasBindingCellKey
    (HostScopeIdentity.aliasBindingCellKey_eq_of_components a b ctx ctx' s s' hm hc hd hs hb)

theorem legacyAliasBindingCellKey_of_owner_context (wired : Algorithm) (ctx : EvalCtx) (s t : EvalState)
    (h : propertyOwnerBindingContext wired.parent t = propertyOwnerBindingContext wired.parent s)
    (hi : propertyOwnerInvocation wired.parent t = propertyOwnerInvocation wired.parent s) :
    legacyAliasBindingCellKey wired ctx t = legacyAliasBindingCellKey wired ctx s :=
  legacy_eq_of_aliasBindingCellKey (RuntimeAliasLaws.aliasBindingCellKey_of_owner_context wired ctx s t h hi)

theorem legacyAliasBindingCellKey_stable (wired : Algorithm) (ctx : EvalCtx) {s t : EvalState}
    (hp : KatLang.OwnerContextStability.ActivationPrefix s t)
    (hv : KatLang.OwnerContextStability.OwnerSearchValid wired.parent s)
    (hi : KatLang.InnerPropertyLifetime.InvocationSearchValid wired.parent s) :
    legacyAliasBindingCellKey wired ctx t = legacyAliasBindingCellKey wired ctx s :=
  legacy_eq_of_aliasBindingCellKey (RuntimeAliasLaws.aliasBindingCellKey_stable wired ctx hp hv hi)

/-- HEAD's `aliasBindingCellKey_exported`, over the frozen key: the scope text, `@`, the printed owning
    invocation. -/
theorem legacyAliasBindingCellKey_exported (wired : Algorithm) (ctx : EvalCtx) (s : EvalState)
    (hexp : aliasCellIsExported wired = true) :
    legacyAliasBindingCellKey wired ctx s =
      legacyAliasBindingCellScopeKey wired ++ "@" ++ reprStr (propertyOwnerInvocation wired.parent s) := by
  rw [← keyText_aliasBindingCellKey, RuntimeAliasLaws.aliasBindingCellKey_exported wired ctx s hexp,
    keyText_withContext, scopeText_aliasBindingCellScopeKey]

theorem legacyAliasBindingCellKey_exported_same_invocation (wired wired' : Algorithm) (ctx ctx' : EvalCtx)
    (s s' : EvalState)
    (hexp : aliasCellIsExported wired = true) (hexp' : aliasCellIsExported wired' = true)
    (hscope : legacyAliasBindingCellScopeKey wired = legacyAliasBindingCellScopeKey wired')
    (hinv : propertyOwnerInvocation wired.parent s = propertyOwnerInvocation wired'.parent s') :
    legacyAliasBindingCellKey wired ctx s = legacyAliasBindingCellKey wired' ctx' s' :=
  legacy_eq_of_aliasBindingCellKey (RuntimeAliasLaws.aliasBindingCellKey_exported_same_invocation wired wired'
    ctx ctx' s s' hexp hexp' ((aliasBindingCellScopeKey_eq_iff wired wired').mpr hscope) hinv)

theorem legacyAliasBindingCellKey_exported_run_scoped (wired wired' : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState)
    (hexp : aliasCellIsExported wired = true) (hexp' : aliasCellIsExported wired' = true)
    (hscope : legacyAliasBindingCellScopeKey wired = legacyAliasBindingCellScopeKey wired')
    (hnone : propertyOwnerInvocation wired.parent s = none)
    (hnone' : propertyOwnerInvocation wired'.parent s' = none) :
    legacyAliasBindingCellKey wired ctx s = legacyAliasBindingCellKey wired' ctx' s' :=
  legacyAliasBindingCellKey_exported_same_invocation wired wired' ctx ctx' s s' hexp hexp' hscope
    (hnone.trans hnone'.symm)

theorem legacyAliasBindingCellKey_exported_calls_differ (wired wired' : Algorithm) (ctx ctx' : EvalCtx)
    (s s' : EvalState)
    (hexp : aliasCellIsExported wired = true) (hexp' : aliasCellIsExported wired' = true)
    (hscope : legacyAliasBindingCellScopeKey wired = legacyAliasBindingCellScopeKey wired')
    (hinv : reprStr (propertyOwnerInvocation wired.parent s) ≠ reprStr (propertyOwnerInvocation wired'.parent s')) :
    legacyAliasBindingCellKey wired ctx s ≠ legacyAliasBindingCellKey wired' ctx' s' :=
  fun e => RuntimeAliasLaws.aliasBindingCellKey_exported_calls_differ wired wired' ctx ctx' s s' hexp hexp'
    ((aliasBindingCellScopeKey_eq_iff wired wired').mpr hscope) hinv (aliasBindingCellKey_eq_of_legacy e)

theorem legacyAliasBindingCellScopeKey_declaration (scope : ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) :
    legacyAliasBindingCellScopeKey (.alias (some scope.declaration) op pr target id reference) =
      legacyAliasBindingCellScopeKey (.alias (some scope) op pr target id reference) := by
  rw [← scopeText_aliasBindingCellScopeKey, ← scopeText_aliasBindingCellScopeKey,
    RuntimeAliasLaws.aliasBindingCellScopeKey_declaration]

theorem legacyAliasBindingCellScopeKey_withActivation (scope : ScopeCtx) (v : Nat) (op : List Expr)
    (pr : List PropDef) (target : Expr) (id : Option PropertyIdentity) (reference : Bool) :
    legacyAliasBindingCellScopeKey (.alias (some (scope.withActivation v)) op pr target id reference) =
      legacyAliasBindingCellScopeKey (.alias (some scope) op pr target id reference) := by
  rw [← scopeText_aliasBindingCellScopeKey, ← scopeText_aliasBindingCellScopeKey,
    RuntimeAliasLaws.aliasBindingCellScopeKey_withActivation]

theorem legacyAliasBindingCellKey_agree (wired wired' : Algorithm) (ctx ctx' : EvalCtx) (s : EvalState)
    (hscope : legacyAliasBindingCellScopeKey wired = legacyAliasBindingCellScopeKey wired')
    (hexp : aliasCellIsExported wired = aliasCellIsExported wired')
    (hctx : propertyOwnerBindingContext wired.parent s = propertyOwnerBindingContext wired'.parent s)
    (hinv : propertyOwnerInvocation wired.parent s = propertyOwnerInvocation wired'.parent s)
    (hfound : (propertyOwnerBindingContext wired.parent s).isSome = true ∨ ctx.bindingContext = ctx'.bindingContext) :
    legacyAliasBindingCellKey wired ctx s = legacyAliasBindingCellKey wired' ctx' s :=
  legacy_eq_of_aliasBindingCellKey (RuntimeAliasLaws.aliasBindingCellKey_agree wired wired' ctx ctx' s
    ((aliasBindingCellScopeKey_eq_iff wired wired').mpr hscope) hexp hctx hinv hfound)

theorem legacyAliasBindingCellKey_read_entry (a : Algorithm) (boundCtx ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    {m : Nat} (hrec : KatLang.WhileRoundProduction.recordsActivation a = true)
    (hr : KatLang.OwnerContextStability.RetainedAt a.parent s m)
    (op : List Expr) (pr : List PropDef) (target : Expr) (id : Option PropertyIdentity) (reference : Bool)
    (use use' : EvalCtx) :
    let entered := KatLang.WhileRoundProduction.enteredState a
      { boundCtx with bindingContext := KatLang.PropertyOwnerContext.inheritedContext a ctx s,
                      enteringInvocation := false } env s
    legacyAliasBindingCellKey (.alias (some (KatLang.OwnerContextStability.enteredScope a s))
        op pr target id reference) use entered =
      legacyAliasBindingCellKey (.alias (some a.asScopeCtx) op pr target id reference) use' entered :=
  legacy_eq_of_aliasBindingCellKey (RuntimeAliasLaws.aliasBindingCellKey_read_entry a boundCtx ctx env s
    hrec hr op pr target id reference use use')

theorem formerAliasBindingCell_agree (wired wired' : Algorithm) (target : Expr) (ctx ctx' : EvalCtx)
    (s t : FormerEvalState) (a : Nat) (hnp : ∀ n, target ≠ .param n)
    (h : (formerAliasBindingCell wired target ctx).runState s = (.ok a, t))
    (hstable : legacyAliasBindingCellKey wired ctx t.toCurrent = legacyAliasBindingCellKey wired ctx s.toCurrent)
    (hscope : legacyAliasBindingCellScopeKey wired' = legacyAliasBindingCellScopeKey wired)
    (hexp : aliasCellIsExported wired' = aliasCellIsExported wired)
    (hctx : propertyOwnerBindingContext wired'.parent t.toCurrent = propertyOwnerBindingContext wired.parent t.toCurrent)
    (hinv : propertyOwnerInvocation wired'.parent t.toCurrent = propertyOwnerInvocation wired.parent t.toCurrent)
    (hfound : (propertyOwnerBindingContext wired'.parent t.toCurrent).isSome = true ∨
      ctx'.bindingContext = ctx.bindingContext) :
    (formerAliasBindingCell wired' target ctx').runState t = (.ok a, t) :=
  formerAliasBindingCell_shared wired wired' target ctx ctx' s t a hnp h
    ((legacyAliasBindingCellKey_agree wired' wired ctx' ctx t.toCurrent hscope hexp hctx hinv hfound).trans hstable)

/-- HEAD's `valueView_reads_the_binding_cell`, over the frozen key. -/
theorem legacy_valueView_reads_the_binding_cell (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef)
    (target : Expr) (id : Option PropertyIdentity) (reference : Bool) (ctx : EvalCtx) (s : EvalState) :
    legacyAliasBindingCellKey (Algorithm.alias p op pr target id reference).aliasPropertyView ctx s
      = legacyAliasBindingCellKey (Algorithm.alias p op pr target id reference) ctx s := rfl

end KatLang.AliasBindingCellStateTransport
