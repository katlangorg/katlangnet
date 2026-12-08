import KatLangArityLaws.HeapInsertionPrivatePathsRun
import KatLangArityLaws.VerdictProvenanceProduction

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsBody KatLang.HeapInsertionPrivatePathsAt KatLang.HeapInsertionPrivatePathsRun
open KatLang.AddressInvariant (Inv RV Mentions CellV CRV ActV VEV)
open KatLang.HeapAddressValidity (ValidNeedEnv ValidCtx ValidSourced ValidAddresses)
open KatLang.RecursiveMapWholeRead (matAlloc matSusp pathValue suppliedArg markEvaluating markCompleted)

/-!
# Private paths through foreign replies: history, privacy and the bridge from replies (E-18.11)

`HeapInsertionPrivatePathsRun` relates production's materializer along its own steps and leaves FOREIGN replies:
the VALUE demands of positions and verdict cells (`demandReq`), the source read of a born application whose value is
a bare position (`sourceReq`), and the bridge's receiver read and tail (`algorithm_core_bridge_of_replies`). A
`ReplyAt` exit says only that the records still hold their paths (`PathsFrame`). This module states what a reply
must keep for the records to stay PRIVATE and for their ALLOCATION PROVENANCE to survive a completed run, carries
that through the replies, and instantiates the bridge in every written form.

* § 1 WHAT A CELL NAMES (`CellNames`, `ActNames`): E-5's address fields, as a predicate per address. E-5's validity
  is exactly a bound on it (`cellV_names`, `actV_names`).
* § 2 PRIVATE RECORDS (`Hidden S t`): every record's path cell is named by its own application only, and by no
  activation, cached value or alias cell. `ValuePrivate S v`: a value names no record. The materializer's writes keep
  `Hidden`: a state write whose state names no record (`Hidden.write`) and the allocation itself, from E-5's
  `Inv`, a valid value and a private source (`Hidden.allocate`).
* § 3 THE RUN HISTORY (`RunHistory`): `HeapInsertionPrivatePaths.PathHistory` with every non-allocating event a
  `step` that EXTENDS the heap (`VerdictProvenance.HeapExt`: every cell keeps its suspension) and keeps the records
  `Hidden`. Every path history is one (`RunHistory.ofPath`). Along a history the records stay hidden
  (`RunHistory.hidden`), each record's source, path and application still hold the suspensions its allocation
  installed (`RunHistory.installed`, by `VerdictProvenance.HoldsAt.mono`), each was born by its own allocation
  and retains that allocation's original source value (`RunHistory.birth`), above the entry heap
  (`RunHistory.entry_bounds`).
* § 4 REPLIES WITH AN EXIT DOMAIN (`ReplyIn X`): `ReplyAt` whose every completed exit also lies in `X`. `ReplyAt` is
  `ReplyIn` of the full domain (`replyIn_true_iff`). The kit: production, equal runs, maps, nesting, the demand
  shell's exit.
* § 5 THE TRACKED DOMAIN (`Tracked entry prior`): a run history from `entry` that extends the events `prior`.
  `replyIn_extends_history` passes the incoming history to the next reply and requires it to extend those events.
  `Tracked.write`, `Tracked.allocate`, and THE MATERIALIZER'S OWN WRITES: the born application's entry, path read and
  source read (`tracked_afterPath`, `tracked_afterSource`) and its completion (`tracked_complete`, through
  `replyIn_finish`). `born_demand_tracked` and `rest_of_tail_tracked` are `HeapInsertionPrivatePathsRun`'s
  `born_demand_of_rest` and `rest_of_tail` over the tracked domain: the born application's VALUE demand keeps the
  history whenever the rest of its arm does from the (tracked) entry it is handed, and the rest whenever the tail
  does.
* § 6 THE FOREIGN REPLIES' INVARIANT. Of what a tracked reply must keep, E-24 (viii)'s whole-evaluator pass already
  gives every production call from its `Inv` the invariant at the exit, the heap EXTENSION and an address-valid
  result (`VerdictProvenance.production_sound_all`). What remains of a foreign reply is exactly: it adds no record,
  its exit keeps the records `Hidden`, and its value names no record (`replyIn_tracked_of_sound`;
  `demandReq_tracked`, `sourceReq_tracked`). THE HEAP ORDER DOES NOT GIVE PRIVACY: a heap extension can add a cell
  naming a record (`HeapInsertionPrivatePathsRepliesGuards.TrackedBirth.extension_unhides`), and neither invariant excludes it. A
  whole-run privacy theorem therefore needs its own value pass; here privacy stays the residual premise.
* § 7 THE BRIDGE FROM REPLIES IN EVERY FORM. `algorithm_core_bridge_of_repliesIn` is
  `HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths` with its two contracts as replies with an exit domain
  `X`, and the final records in `X` (`insertedPathsAt_of_replyIn`); the former bridge is its full-domain case
  (`algorithm_core_bridge_of_replies'`). The dot, grouped and both parameter-receiver forms follow, each with an
  exit domain (`algorithm_bridge_dot_of_repliesIn` and the rest) and with `ReplyAt` contracts (`X` the full
  domain: `algorithm_bridge_dot_of_replies`, `algorithm_bridge_grouped_of_replies`,
  `algorithm_core_bridge_param_of_replies`, `algorithm_bridge_dot_param_of_replies`,
  `algorithm_bridge_grouped_param_of_replies`). Over the tracked domain the conclusion gives the final records'
  history, privacy and installed triples (`tracked_bridge_private`; the core form `algorithm_core_bridge_tracked`).
  The bridge's path-history domain lies in the tracked one (`tracked_of_historyFrom`).

The replies stay premises. Their privacy along a whole admitted run is the open obligation of E-18.11.
`HeapInsertionPrivatePathsForeign` states the residual facts for the replies the chain reaches, allowing births that
are allocations of the history (`TrackedReply`, `demand_reached_tracked`), and carries the history through
`Nested.prod` (`NestedT.prod`); the bodies of the other suspensions stay premises.
-/

namespace KatLang.HeapInsertionPrivatePathsReplies

/-! ## 1. What a cell names -/

/-- A suspension NAMES `a`: the caller's need tier, a bound value, a collector's slice, a Ready payload, an
    application's cells (the fields `AddressInvariant.SuspV` bounds). -/
def SuspNames (a : Nat) : NeedSuspension → Prop
  | .expression _ caller values => (∃ p ∈ caller.needEnv, p.2 = a) ∨ ∃ p ∈ values, Mentions p.2 a
  | .collector slice => a ∈ slice
  | .ready value => Mentions value.1 a
  | .applied _ cells caller values _ =>
    (∃ p ∈ cells, p.1 = a) ∨ (∃ p ∈ caller.needEnv, p.2 = a) ∨ ∃ p ∈ values, Mentions p.2 a

/-- A completed VALUE outcome names `a`. -/
def StateNames (a : Nat) : NeedState → Prop
  | .completed (.ok r) => Mentions r.1 a
  | _ => False

/-- A prepared plan supply names `a`. -/
def PlanNames (a : Nat) : NeedPlanSupply → Prop
  | .prepared (.ok cells) => ∃ p ∈ cells, p.1 = a
  | _ => False

/-- A stored cell NAMES `a` (the fields `AddressInvariant.CellV` bounds). -/
def CellNames (a : Nat) (c : NeedCell) : Prop :=
  SuspNames a c.suspension ∨ StateNames a c.state ∨ PlanNames a c.plan ∨ c.callee = some a ∨ c.receiver = some a

/-- A recorded activation names `a`. -/
def ActNames (a : Nat) (act : ParameterActivation) : Prop :=
  (∃ p ∈ act.needs, p.2 = a) ∨ ∃ p ∈ act.values, Mentions p.2 a

/-- **E-5's cell validity bounds every address a cell names.** -/
theorem cellV_names {h : Array NeedCell} {c : NeedCell} (hc : CellV h c) {a : Nat} (hn : CellNames a c) :
    a < h.size := by
  obtain ⟨hs, hst, hp, hcal, hrec⟩ := hc
  rcases hn with hn | hn | hn | hn | hn
  · cases hsusp : c.suspension with
    | expression _ caller values =>
      rw [hsusp] at hs hn
      rcases hn with ⟨p, hp', e⟩ | ⟨p, hp', m⟩
      · exact e ▸ hs.1 p hp'
      · exact hs.2 p hp' a m
    | collector slice =>
      rw [hsusp] at hs hn
      exact hs a hn
    | ready value =>
      rw [hsusp] at hs hn
      exact hs a hn
    | applied _ cells caller values _ =>
      rw [hsusp] at hs hn
      rcases hn with ⟨p, hp', e⟩ | ⟨p, hp', e⟩ | ⟨p, hp', m⟩
      · exact e ▸ hs.1 p hp'
      · exact e ▸ hs.2.1 p hp'
      · exact hs.2.2 p hp' a m
  · cases hstate : c.state with
    | completed o =>
      rw [hstate] at hst hn
      cases o with
      | ok r => exact hst a hn
      | error _ => exact hn.elim
    | suspended | evaluating => rw [hstate] at hn; exact hn.elim
  · cases hplan : c.plan with
    | prepared o =>
      rw [hplan] at hp hn
      cases o with
      | ok cells =>
        obtain ⟨p, hp', e⟩ := hn
        exact e ▸ hp p hp'
      | error _ => exact hn.elim
    | unprepared | preparing => rw [hplan] at hn; exact hn.elim
  · exact hcal a hn
  · exact hrec a hn

/-- E-5's activation validity bounds every address an activation names. -/
theorem actV_names {h : Array NeedCell} {act : ParameterActivation} (hv : ActV h act) {a : Nat}
    (hn : ActNames a act) : a < h.size := by
  rcases hn with ⟨p, hp, e⟩ | ⟨p, hp, m⟩
  · exact e ▸ hv.1 p hp
  · exact hv.2 p hp a m

/-! ## 2. Private records -/

/-- **PRIVATE RECORDS.** In `t`, the path cell of every record is named by no cell but its own application (the cell
    after it), and by no recorded activation, cached value or alias cell. -/
def Hidden (S : List PathCell) (t : EvalState) : Prop :=
  ∀ r ∈ S, (∀ (i : Nat) (c : NeedCell), t.needs[i]? = some c → CellNames r.cell c → i = r.cell + 1) ∧
    (∀ (i : Nat) (act : ParameterActivation), t.lexicalActivations[i]? = some act → ¬ ActNames r.cell act) ∧
    (∀ p ∈ t.zeroArgPropertyCache, ¬ Mentions p.2.1 r.cell) ∧ (∀ p ∈ t.aliasCells, p.2 ≠ r.cell)

/-- A value names no record. -/
def ValuePrivate (S : List PathCell) (v : Result) : Prop := ∀ r ∈ S, ¬ Mentions v r.cell

theorem hidden_nil (t : EvalState) : Hidden [] t := fun _ h => absurd h List.not_mem_nil

theorem valuePrivate_nil (v : Result) : ValuePrivate [] v := fun _ h => absurd h List.not_mem_nil

theorem stateNames_evaluating (a : Nat) : ¬ StateNames a .evaluating := id

theorem stateNames_error (a : Nat) (e : Error) : ¬ StateNames a (.completed (.error e)) := id

theorem stateNames_path (a : Nat) (vis : List Nat) : ¬ StateNames a (.completed (.ok (pathValue vis, 1))) :=
  pathValue_mentions vis a

/-- **A state write keeps the records hidden** when the state it writes names no record. -/
theorem Hidden.write {S : List PathCell} {t : EvalState} (h : Hidden S t) (a : Nat) (st : NeedState)
    (hst : ∀ r ∈ S, ¬ StateNames r.cell st) : Hidden S (HeapInsertionPrivatePathsRun.writeState t a st) := by
  intro r hr
  obtain ⟨hc, hact, hcache, halias⟩ := h r hr
  refine ⟨?_, hact, hcache, halias⟩
  intro i c hi hn
  by_cases hia : a = i
  · subst hia
    rw [writeState_get_self] at hi
    cases hu : t.needs[a]? with
    | none => rw [hu] at hi; cases hi
    | some c0 =>
      rw [hu, Option.map_some, Option.some.injEq] at hi
      subst hi
      rcases hn with hn | hn | hn | hn | hn
      · exact hc a c0 hu (Or.inl hn)
      · exact absurd hn (hst r hr)
      · exact hc a c0 hu (Or.inr (Or.inr (Or.inl hn)))
      · exact hc a c0 hu (Or.inr (Or.inr (Or.inr (Or.inl hn))))
      · exact hc a c0 hu (Or.inr (Or.inr (Or.inr (Or.inr hn))))
  · rw [writeState_get_ne t st hia] at hi
    exact hc i c hi hn

/-- The application `materializeVia` allocates names its source and its path only. -/
theorem matSusp_names {a source path : Nat} (hn : SuspNames a (matSusp source path)) : a = source ∨ a = path := by
  rcases hn with ⟨p, hp, e⟩ | ⟨p, hp, _⟩ | ⟨p, hp, _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  · exact absurd hp List.not_mem_nil
  · exact absurd hp List.not_mem_nil

/-- The three cells `materializeVia` allocates, as cells. -/
theorem matAlloc_get (s : EvalState) (w : Result) (vis : List Nat) (i : Nat) (c : NeedCell)
    (hi : (matAlloc s w vis).needs[i]? = some c) :
    (i < s.needs.size ∧ s.needs[i]? = some c) ∨
      (i = s.needs.size ∧ c = { suspension := .ready (w, Result.valueCount w) }) ∨
      (i = s.needs.size + 1 ∧ c = { suspension := .ready (pathValue vis, 1) }) ∨
      (i = s.needs.size + 2 ∧ c = { suspension := matSusp s.needs.size (s.needs.size + 1) }) := by
  rw [matAlloc_needs] at hi
  simp only [Array.getElem?_push, Array.size_push] at hi
  by_cases h2 : i = s.needs.size + 1 + 1
  · rw [ite_eq_left h2] at hi
    injection hi with hi
    exact Or.inr (Or.inr (Or.inr ⟨by omega, hi.symm⟩))
  · rw [ite_eq_right h2] at hi
    by_cases h1 : i = s.needs.size + 1
    · rw [ite_eq_left h1] at hi
      injection hi with hi
      exact Or.inr (Or.inr (Or.inl ⟨h1, hi.symm⟩))
    · rw [ite_eq_right h1] at hi
      by_cases h0 : i = s.needs.size
      · rw [ite_eq_left h0] at hi
        injection hi with hi
        exact Or.inr (Or.inl ⟨h0, hi.symm⟩)
      · rw [ite_eq_right h0] at hi
        exact Or.inl ⟨HeapKeeps.lt_of_get hi, hi⟩

theorem matAlloc_lexicalActivations (s : EvalState) (w : Result) (vis : List Nat) :
    (matAlloc s w vis).lexicalActivations = s.lexicalActivations := rfl

theorem matAlloc_zeroArgPropertyCache (s : EvalState) (w : Result) (vis : List Nat) :
    (matAlloc s w vis).zeroArgPropertyCache = s.zeroArgPropertyCache := rfl

theorem matAlloc_aliasCells (s : EvalState) (w : Result) (vis : List Nat) :
    (matAlloc s w vis).aliasCells = s.aliasCells := rfl

/-- **THE ALLOCATION KEEPS THE RECORDS HIDDEN AND HIDES ITS OWN.** From a state with E-5's invariant whose records
    lie in its heap and are hidden, over a valid value that names no record: after `materializeVia`'s allocation the
    old records are still hidden (the source names none of them, the path names nothing, the application names its
    two fresh cells), and so is the new one (every older component names only addresses of the old heap). -/
theorem Hidden.allocate {S : List PathCell} {s : EvalState} (h : Hidden S s) (hS : ∀ r ∈ S, r.cell < s.needs.size)
    (hinv : Inv s) (w : Result) (hw : RV s.needs w) (hpriv : ValuePrivate S w) (vis : List Nat) :
    Hidden (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis) := by
  intro r hr
  rcases List.mem_append.1 hr with hold | hnew
  · obtain ⟨hc, hact, hcache, halias⟩ := h r hold
    have hlt := hS r hold
    refine ⟨?_, hact, hcache, halias⟩
    intro i c hi hn
    rcases matAlloc_get s w vis i c hi with ⟨-, hi⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hc i c hi hn
    · rcases hn with hn | hn | hn | hn | hn
      · exact absurd hn (hpriv r hold)
      · exact hn.elim
      · exact hn.elim
      · cases hn
      · cases hn
    · rcases hn with hn | hn | hn | hn | hn
      · exact absurd hn (pathValue_mentions vis r.cell)
      · exact hn.elim
      · exact hn.elim
      · cases hn
      · cases hn
    · rcases hn with hn | hn | hn | hn | hn
      · rcases matSusp_names hn with e | e <;> omega
      · exact hn.elim
      · exact hn.elim
      · cases hn
      · cases hn
  · obtain rfl := List.mem_singleton.1 hnew
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i c hi hn
      rcases matAlloc_get s w vis i c hi with ⟨-, hi⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e, rfl⟩
      · have := cellV_names (hinv.cells i c hi) hn
        dsimp only at this
        omega
      · rcases hn with hn | hn | hn | hn | hn
        · have := hw _ hn
          dsimp only at this
          omega
        · exact hn.elim
        · exact hn.elim
        · cases hn
        · cases hn
      · rcases hn with hn | hn | hn | hn | hn
        · exact absurd hn (pathValue_mentions vis _)
        · exact hn.elim
        · exact hn.elim
        · cases hn
        · cases hn
      · exact e
    · intro i act hi hn
      have := actV_names (hinv.activations i act hi) hn
      dsimp only at this
      omega
    · intro p hp hn
      have := hinv.cache p hp _ hn
      dsimp only at this
      omega
    · intro p hp e
      have := hinv.aliasCells p hp
      dsimp only at e
      omega


/-! ## 3. The run history -/

open KatLang.VerdictProvenance (HeapExt HoldsAt)

/-- An event of a run history, in reverse execution order: an allocation of `materializeVia` (the only birth of a
    record), or a step that extends the heap and keeps the records hidden. -/
inductive RunEvent where
  | allocate (before : EvalState) (value : Result) (visiting : List Nat)
  | step

/-- The run event of a materializer-prefix event: entering an application and reading its path are steps. -/
def runEventOf : PathEvent → RunEvent
  | .allocate before v vis => .allocate before v vis
  | .enterApplication _ => .step
  | .readArgument _ => .step

/-- **THE INSTALLED TRIPLE.** The cells a record's allocation installed still hold, in `s`, the suspensions it gave
    them: a Ready source value before the path cell, the Ready path value, and the internal materializer over both
    after it. -/
def Installed (s : EvalState) (r : PathCell) : Prop :=
  1 ≤ r.cell ∧ (∃ v, HoldsAt s.needs (r.cell - 1) (.ready (v, Result.valueCount v))) ∧
    HoldsAt s.needs r.cell (.ready (pathValue r.visiting, 1)) ∧
    HoldsAt s.needs (r.cell + 1) (matSusp (r.cell - 1) r.cell)

theorem Installed.mono {s t : EvalState} (g : HeapExt s.needs t.needs) {r : PathCell} (h : Installed s r) :
    Installed t r :=
  ⟨h.1, let ⟨v, hv⟩ := h.2.1; ⟨v, HoldsAt.mono g hv⟩, HoldsAt.mono g h.2.2.1, HoldsAt.mono g h.2.2.2⟩

theorem heapExt_matAlloc (s : EvalState) (w : Result) (vis : List Nat) :
    HeapExt s.needs (matAlloc s w vis).needs := by
  rw [matAlloc_needs]
  exact ((VerdictProvenance.HeapExt.push _ _).trans (VerdictProvenance.HeapExt.push _ _)).trans
    (VerdictProvenance.HeapExt.push _ _)

theorem heapExt_writeState (t : EvalState) (a : Nat) (st : NeedState) :
    HeapExt t.needs (HeapInsertionPrivatePathsRun.writeState t a st).needs :=
  VerdictProvenance.HeapExt.modify _ _ _ (fun _ _ => rfl)

/-- The allocation installs its own triple. -/
theorem installed_born (s : EvalState) (w : Result) (vis : List Nat) :
    Installed (matAlloc s w vis) ⟨s.needs.size + 1, vis⟩ := by
  obtain ⟨hsrc, hpath, happ⟩ := matAlloc_cells s w vis
  have e : s.needs.size + 1 - 1 = s.needs.size := Nat.add_sub_cancel ..
  refine ⟨Nat.le_add_left 1 _, ⟨w, ?_⟩, ⟨_, hpath, rfl⟩, ?_⟩
  · show HoldsAt _ (s.needs.size + 1 - 1) _
    rw [e]
    exact ⟨_, hsrc, rfl⟩
  · show HoldsAt _ (s.needs.size + 2) (matSusp (s.needs.size + 1 - 1) (s.needs.size + 1))
    rw [e]
    exact ⟨_, happ, rfl⟩

/-- **THE RUN HISTORY** from `entry`: `HeapInsertionPrivatePaths.PathHistory`'s allocation, with its premises, as the
    only way a record is born; every other event is a STEP whose heap EXTENDS the former one (every cell keeps its
    suspension, `VerdictProvenance.HeapExt`) and keeps the records hidden. Entering an application, reading its path,
    the evaluator's other writes and whole foreign replies are steps. -/
inductive RunHistory (entry : EvalState) : List RunEvent → List PathCell → EvalState → Prop where
  | start : RunHistory entry [] [] entry
  | allocate {events : List RunEvent} {S : List PathCell} {s : EvalState} (past : RunHistory entry events S s)
      (v : Result) (visiting : List Nat) (lazyValue : v.isLazy = true) (inv : Inv s) (valid : RV s.needs v)
      (privateSource : ∀ r ∈ S, ¬ Mentions v r.cell) :
      RunHistory entry (.allocate s v visiting :: events) (S ++ [⟨s.needs.size + 1, visiting⟩])
        (matAlloc s v visiting)
  | step {events : List RunEvent} {S : List PathCell} {s t : EvalState} (past : RunHistory entry events S s)
      (ext : HeapExt s.needs t.needs) (hidden : Hidden S t) : RunHistory entry (.step :: events) S t

/-- What a run history gives at its last state: the records are hidden, each still holds its installed triple, the
    heap extends the entry heap, and every record was born above it. -/
theorem RunHistory.facts {entry : EvalState} {events : List RunEvent} {S : List PathCell} {s : EvalState}
    (h : RunHistory entry events S s) :
    Hidden S s ∧ (∀ r ∈ S, Installed s r) ∧ HeapExt entry.needs s.needs ∧ ∀ r ∈ S, entry.needs.size < r.cell := by
  induction h with
  | start =>
    exact ⟨hidden_nil _, fun _ h => absurd h List.not_mem_nil, VerdictProvenance.HeapExt.refl _,
      fun _ h => absurd h List.not_mem_nil⟩
  | @allocate events S s past v visiting lazyValue inv valid privateSource ih =>
    obtain ⟨hh, hinst, hext, hbound⟩ := ih
    have g := heapExt_matAlloc s v visiting
    refine ⟨hh.allocate (fun r hr => HoldsAt.lt (hinst r hr).2.2.1) inv v valid privateSource visiting, ?_,
      hext.trans g, ?_⟩
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact (hinst r hr).mono g
      · obtain rfl := List.mem_singleton.1 hr
        exact installed_born s v visiting
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact hbound r hr
      · obtain rfl := List.mem_singleton.1 hr
        have := VerdictProvenance.HeapExt.le hext
        dsimp only
        omega
  | step past ext hidden ih =>
    obtain ⟨-, hinst, hext, hbound⟩ := ih
    exact ⟨hidden, fun r hr => (hinst r hr).mono ext, hext.trans ext, hbound⟩

/-- **PRIVATE ALONG A HISTORY.** -/
theorem RunHistory.hidden {entry : EvalState} {events : List RunEvent} {S : List PathCell} {s : EvalState}
    (h : RunHistory entry events S s) : Hidden S s := h.facts.1

/-- **PROVENANCE ALONG A HISTORY**: each record's source, path and application are still in place. -/
theorem RunHistory.installed {entry : EvalState} {events : List RunEvent} {S : List PathCell} {s : EvalState}
    (h : RunHistory entry events S s) : ∀ r ∈ S, Installed s r := h.facts.2.1

/-- Even a later step cannot register a cell of the entry heap. -/
theorem RunHistory.entry_bounds {entry : EvalState} {events : List RunEvent} {S : List PathCell} {s : EvalState}
    (h : RunHistory entry events S s) : entry.needs.size ≤ s.needs.size ∧ ∀ r ∈ S, entry.needs.size < r.cell :=
  ⟨VerdictProvenance.HeapExt.le h.facts.2.2.1, h.facts.2.2.2⟩

/-- **BIRTH**: every record has its own allocation in this history, with `PathHistory.birth`'s premises.
    Its original source value is still installed. -/
theorem RunHistory.birth {entry : EvalState} {events : List RunEvent} {S : List PathCell} {s : EvalState}
    (h : RunHistory entry events S s) {r : PathCell} (member : r ∈ S) :
    ∃ before v, RunEvent.allocate before v r.visiting ∈ events ∧ r.cell = before.needs.size + 1 ∧
      v.isLazy = true ∧ Inv before ∧ RV before.needs v ∧
      HoldsAt s.needs before.needs.size (.ready (v, Result.valueCount v)) := by
  induction h with
  | start => exact absurd member List.not_mem_nil
  | @allocate events S s past v visiting lazyValue inv valid _ ih =>
    rcases List.mem_append.1 member with old | fresh
    · obtain ⟨b, w, event, address, oldLazy, oldInv, oldValid, source⟩ := ih old
      exact ⟨b, w, List.mem_cons_of_mem _ event, address, oldLazy, oldInv, oldValid,
        source.mono (heapExt_matAlloc s v visiting)⟩
    · obtain rfl := List.mem_singleton.1 fresh
      exact ⟨s, v, List.mem_cons_self, rfl, lazyValue, inv, valid, _, (matAlloc_cells s v visiting).1, rfl⟩
  | step _ ext _ ih =>
    obtain ⟨b, w, event, address, oldLazy, oldInv, oldValid, source⟩ := ih member
    exact ⟨b, w, List.mem_cons_of_mem _ event, address, oldLazy, oldInv, oldValid, source.mono ext⟩

/-- **EVERY PATH HISTORY IS A RUN HISTORY**: the materializer prefix's entering and reading are steps (the writes keep
    every suspension and name no record). In particular the records of a path history are hidden. -/
theorem RunHistory.ofPath {entry : EvalState} {events : List PathEvent} {S : List PathCell} {s : EvalState}
    (h : PathHistory entry events S s) : RunHistory entry (events.map runEventOf) S s := by
  induction h with
  | start => exact .start
  | allocate past v visiting lazyValue inv valid privateSource ih =>
    exact ih.allocate v visiting lazyValue inv valid privateSource
  | @enter events S s r past record app ih =>
    exact ih.step (heapExt_writeState s (r.cell + 1) .evaluating)
      (ih.hidden.write _ _ (fun _ _ => stateNames_evaluating _))
  | @read events S s r past record app ih =>
    exact ih.step (heapExt_writeState s r.cell _) (ih.hidden.write _ _ (fun _ _ => stateNames_path _ r.visiting))

/-! ## 4. Replies with an exit domain -/

section Replies

variable {ι : Insertion}

/-- **A REPLY WITH AN EXIT DOMAIN.** `ReplyAt` whose every completed exit, with the records the reply chooses, also
    lies in `X`. -/
def ReplyIn {α β : Type} (X : Domain) (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α)
    (next : α → Domain) (S : List PathCell) (s : EvalState) : Prop :=
  let p := mp.runState (embedPaths ι S s)
  let o := mo.runState s
  (p.1 = .error .fuelExhausted ↔ o.1 = .error .fuelExhausted) ∧
    (o.1 ≠ .error .fuelExhausted →
      ∃ R, Grows s.needs.size S R ∧ s.needs.size ≤ o.2.needs.size ∧ PathsFrame ι R o.2 ∧ X R o.2 ∧
        p = (Except.map f o.1, embedPaths ι R o.2) ∧ ∀ a, o.1 = .ok a → next a R o.2)

theorem ReplyIn.replyAt {α β : Type} {X : Domain} {f : α → β} {mp : EvalM β} {mo : EvalM α} {K : α → Domain}
    {S : List PathCell} {s : EvalState} (h : ReplyIn X ι f mp mo K S s) : ReplyAt ι f mp mo K S s := by
  refine ⟨h.1, fun hn => ?_⟩
  obtain ⟨R, hg, hz, hf, -, eq, hk⟩ := h.2 hn
  exact ⟨R, hg, hz, hf, eq, hk⟩

/-- `ReplyAt` is the reply whose exit domain is everything. -/
theorem replyIn_true_iff {α β : Type} {f : α → β} {mp : EvalM β} {mo : EvalM α} {K : α → Domain}
    {S : List PathCell} {s : EvalState} :
    ReplyIn (fun _ _ => True) ι f mp mo K S s ↔ ReplyAt ι f mp mo K S s := by
  refine ⟨ReplyIn.replyAt, fun h => ⟨h.1, fun hn => ?_⟩⟩
  obtain ⟨R, hg, hz, hf, eq, hk⟩ := h.2 hn
  exact ⟨R, hg, hz, hf, trivial, eq, hk⟩

theorem ReplyIn.weaken {α β : Type} {X X' : Domain} {f : α → β} {mp : EvalM β} {mo : EvalM α}
    {K K' : α → Domain} {S : List PathCell} {s : EvalState} (h : ReplyIn X ι f mp mo K S s)
    (hX : ∀ R t, X R t → X' R t) (hK : ∀ a R t, K a R t → K' a R t) : ReplyIn X' ι f mp mo K' S s := by
  refine ⟨h.1, fun hn => ?_⟩
  obtain ⟨R, hg, hz, hf, hx, eq, hk⟩ := h.2 hn
  exact ⟨R, hg, hz, hf, hX R _ hx, eq, fun a ha => hK a R _ (hk a ha)⟩

/-- A reply over the production bodies is the production calls' reply. -/
theorem replyIn_production {X : Domain} {c c' : EvalCall} {f : c.Ret → c'.Ret} {K : c.Ret → Domain}
    {S : List PathCell} {s : EvalState}
    (h : ReplyIn X ι f (evalStep evalUnbounded c') (evalStep evalUnbounded c) K S s) :
    ReplyIn X ι f (evalUnbounded c') (evalUnbounded c) K S s := by
  obtain ⟨hiff, hrun⟩ := h
  unfold ReplyIn
  rw [production_eq_step_or_entry c, production_eq_step_or_entry c']
  by_cases hc : ((evalStep evalUnbounded c).runState s).1 = .error .fuelExhausted
  · have hcp := hiff.2 hc
    rw [ite_eq_left ((isIncomplete_iff _).2 hc), ite_eq_left ((isIncomplete_iff _).2 hcp)]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  · have hcp : ¬ ((evalStep evalUnbounded c').runState (embedPaths ι S s)).1 = .error .fuelExhausted :=
      fun h => hc (hiff.1 h)
    rw [ite_eq_right (fun h => hc ((isIncomplete_iff _).1 h)),
      ite_eq_right (fun h => hcp ((isIncomplete_iff _).1 h))]
    exact ⟨hiff, hrun⟩

/-- Two computations with the same runs from two entries of one heap size have the same reply. -/
theorem replyIn_congr_runs {α β : Type} {X : Domain} {f : α → β} {mp mp' : EvalM β} {mo mo' : EvalM α}
    {K : α → Domain} {S : List PathCell} {s s' : EvalState} (ho : mo.runState s = mo'.runState s')
    (hp : mp.runState (embedPaths ι S s) = mp'.runState (embedPaths ι S s'))
    (hz : s.needs.size = s'.needs.size) (h : ReplyIn X ι f mp' mo' K S s') : ReplyIn X ι f mp mo K S s := by
  unfold ReplyIn at h ⊢
  rw [ho, hp, hz]
  exact h

theorem replyIn_map {α β γ δ : Type} {X : Domain} {f : α → β} {g : γ → δ} {mp : EvalM β} {mo : EvalM α}
    (kp : β → δ) (ko : α → γ) (eq : ∀ a, kp (f a) = g (ko a)) {K : γ → Domain} {S : List PathCell}
    {s : EvalState} (h : ReplyIn X ι f mp mo (fun a => K (ko a)) S s) :
    ReplyIn X ι g (kp <$> mp) (ko <$> mo) K S s := by
  obtain ⟨hiff, hrun⟩ := h
  unfold ReplyIn
  rw [map_run, map_run]
  rcases ho : mo.runState s with ⟨o, t⟩
  rcases hp : mp.runState (embedPaths ι S s) with ⟨p, u⟩
  rw [ho, hp] at hiff hrun
  simp only at hiff hrun
  by_cases hc : o = .error .fuelExhausted
  · obtain rfl := hiff.2 hc
    subst hc
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  · obtain ⟨R, hg, hz, hf, hx, heq, hk⟩ := hrun hc
    injection heq with e₁ e₂
    subst e₁ e₂
    cases o with
    | error e =>
      exact ⟨HeapInsertionBinderExits.error_fuel_iff e, fun _ => ⟨R, hg, hz, hf, hx, rfl, fun _ => nofun⟩⟩
    | ok a =>
      refine ⟨⟨nofun, nofun⟩, fun _ => ⟨R, hg, hz, hf, hx, ?_, ?_⟩⟩
      · show ((Except.ok (kp (f a)) : Except Error δ), _) = (Except.ok (g (ko a)), _)
        rw [eq]
      · intro b hb
        injection hb with hb
        subst hb
        exact hk a rfl

theorem replyIn_nested {α β : Type} {X : Domain} {f : α → β} {mp : EvalM β} {mo : EvalM α} {K : α → Domain}
    {S : List PathCell} {s : EvalState} (h : ReplyIn X ι f mp mo K S s) :
    ReplyIn X ι f (withNestedMissingOutput mp) (withNestedMissingOutput mo) K S s := by
  obtain ⟨hiff, hrun⟩ := h
  unfold ReplyIn
  rw [FiniteLoop.nested_run, FiniteLoop.nested_run]
  rcases ho : mo.runState s with ⟨o, t⟩
  rcases hp : mp.runState (embedPaths ι S s) with ⟨p, u⟩
  rw [ho, hp] at hiff hrun
  simp only at hiff hrun
  by_cases hinc : o = .error .fuelExhausted
  · obtain rfl := hiff.2 hinc
    subst o
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
  · obtain ⟨R, hg, hz, hf, hx, eq, hk⟩ := hrun hinc
    injection eq with he₁ he₂
    subst p u
    cases o with
    | error e =>
      exact ⟨HeapInsertionBinderExits.error_fuel_iff _, fun _ => ⟨R, hg, hz, hf, hx, rfl, fun _ => nofun⟩⟩
    | ok a => exact ⟨⟨nofun, nofun⟩, fun _ => ⟨R, hg, hz, hf, hx, rfl, hk⟩⟩

/-- **The demand shell's exit, with an exit domain.** As `HeapInsertionPrivatePathsRun.replyAt_finish`; the shell's
    own write (the cell's completion with the outcome) must keep the domain, given what the inner reply's continuation
    says of a successful value (`V`). -/
theorem replyIn_finish (a : Nat) {X : Domain} (V : CountedResult → Domain) {mp mo Ip Io : EvalM CountedResult}
    {K : CountedResult → Domain} {S : List PathCell} {t : EvalState} (ha : a < t.needs.size) (hno : NoRecord S a)
    (hX : ∀ R u (o : Except Error CountedResult), X R u → (∀ out, o = .ok out → V out R u) →
      X R (markCompleted u a o))
    (ho : mo.runState t = finishAt a (Io.runState (markEvaluating t a)))
    (hp : mp.runState (embedPaths ι S t) =
      finishAt (ι.site.addr a) (Ip.runState (embedPaths ι S (markEvaluating t a))))
    (h : ReplyIn X ι (shiftCounted ι.site) Ip Io (fun out R u => V out R u ∧ K out R (markCompleted u a (.ok out))) S
      (markEvaluating t a)) :
    ReplyIn X ι (shiftCounted ι.site) mp mo K S t := by
  obtain ⟨hiff, hrun⟩ := h
  unfold ReplyIn
  rw [ho, hp]
  rcases hIo : Io.runState (markEvaluating t a) with ⟨o, u⟩
  rcases hIp : Ip.runState (embedPaths ι S (markEvaluating t a)) with ⟨op, up⟩
  rw [hIo, hIp] at hiff
  rw [hIo, hIp] at hrun
  simp only at hiff hrun
  unfold finishAt
  by_cases hc : o = .error .fuelExhausted
  · have hcp := hiff.2 hc
    subst hc hcp
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  · have hcp : ¬ op = .error .fuelExhausted := fun h => hc (hiff.1 h)
    obtain ⟨R, hg, hz, hf, hx, heq, hk⟩ := hrun hc
    injection heq with ho' hu'
    subst ho' hu'
    have hsz : (markEvaluating t a).needs.size = t.needs.size := writeState_size t a _
    have hnoR : NoRecord R a := hg.unrecorded (by rw [hsz]; exact ha) hno
    have hbu : ι.base ≤ u.needs.size := hf.1.2.1
    simp only [show o.isIncomplete = false from HeapInsertionBinderExits.isIncomplete_eq_false hc,
      show (Except.map (shiftCounted ι.site) o).isIncomplete = false from
        HeapInsertionBinderExits.isIncomplete_eq_false hcp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun h => absurd h hcp, fun h => absurd h hc⟩,
      fun _ => ⟨R, by rw [← hsz]; exact hg, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [markCompleted_eq, writeState_size]; rw [← hsz]; exact hz
    · rw [markCompleted_eq]; exact pathsFrame_writeState _ hnoR hf
    · exact hX R u o hx (fun out e => (hk out e).1)
    · rw [markCompleted_eq, markCompleted_eq, embedPaths_writeState ι R u a _ hbu hnoR]
      simp only [shiftNeedState, PlanAlgorithmBridge.shiftExcept_eq_map]
    · intro v hv
      subst hv
      exact (hk v rfl).2

end Replies

/-! ## 5. The tracked domain and the materializer's own writes -/

/-- **THE TRACKED DOMAIN.** The records and the state of a run history from `entry` that extends the events
    `prior`. -/
def Tracked (entry : EvalState) (prior : List RunEvent) : Domain :=
  fun S t => ∃ more, RunHistory entry (more ++ prior) S t

theorem tracked_start (entry : EvalState) : Tracked entry [] [] entry := ⟨[], .start⟩

/-- A reply that extends each incoming history keeps the tracked domain. Pass it the full history at its
    actual entry, including events since `prior`. -/
theorem replyIn_extends_history {α β : Type} {entry : EvalState} {prior : List RunEvent} {ι : Insertion}
    {f : α → β} {mp : EvalM β} {mo : EvalM α} {K : α → Domain} {S : List PathCell} {s : EvalState}
    (h : Tracked entry prior S s)
    (reply : ∀ past, RunHistory entry past S s → ReplyIn (Tracked entry past) ι f mp mo K S s) :
    ReplyIn (Tracked entry prior) ι f mp mo K S s := by
  obtain ⟨earlier, incoming⟩ := h
  exact (reply _ incoming).weaken (fun _ _ ⟨later, outgoing⟩ =>
    ⟨later ++ earlier, by simpa only [List.append_assoc] using outgoing⟩) (fun _ _ _ hK => hK)

section TrackedWrites

variable {entry : EvalState} {prior : List RunEvent}

theorem Tracked.hidden {S : List PathCell} {t : EvalState} (h : Tracked entry prior S t) : Hidden S t :=
  let ⟨_, h⟩ := h; h.hidden

theorem Tracked.installed {S : List PathCell} {t : EvalState} (h : Tracked entry prior S t) :
    ∀ r ∈ S, Installed t r :=
  let ⟨_, h⟩ := h; h.installed

/-- A step: the heap extended, the records hidden. -/
theorem Tracked.step {S : List PathCell} {s t : EvalState} (h : Tracked entry prior S s)
    (ext : HeapExt s.needs t.needs) (hid : Hidden S t) : Tracked entry prior S t :=
  let ⟨more, h⟩ := h; ⟨.step :: more, h.step ext hid⟩

/-- A state write whose state names no record. -/
theorem Tracked.write {S : List PathCell} {t : EvalState} (h : Tracked entry prior S t) (a : Nat) (st : NeedState)
    (hst : ∀ r ∈ S, ¬ StateNames r.cell st) :
    Tracked entry prior S (HeapInsertionPrivatePathsRun.writeState t a st) :=
  h.step (heapExt_writeState t a st) (h.hidden.write a st hst)

/-- `materializeVia`'s allocation, over a lazy, valid value that names no record, from a state with E-5's invariant. -/
theorem Tracked.allocate {S : List PathCell} {s : EvalState} (h : Tracked entry prior S s) (w : Result)
    (vis : List Nat) (lazyValue : w.isLazy = true) (inv : Inv s) (valid : RV s.needs w) (priv : ValuePrivate S w) :
    Tracked entry prior (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis) :=
  let ⟨more, h⟩ := h; ⟨.allocate s w vis :: more, h.allocate w vis lazyValue inv valid priv⟩

/-- The completion of a cell with an outcome whose value names no record. -/
theorem tracked_complete {S : List PathCell} {u : EvalState} (a : Nat) (o : Except Error CountedResult)
    (h : Tracked entry prior S u) (hv : ∀ out, o = .ok out → ValuePrivate S out.1) :
    Tracked entry prior S (markCompleted u a o) := by
  refine h.write a (.completed o) (fun r hr hn => ?_)
  cases o with
  | ok out => exact hv out rfl r hr hn
  | error e => exact hn.elim

/-- **THE BORN APPLICATION'S ENTRY AND PATH READ**: its evaluating mark and its path's completion name no record. -/
theorem tracked_afterPath {S : List PathCell} {t : EvalState} (h : Tracked entry prior S t) (n : Nat)
    (vis : List Nat) : Tracked entry prior S (HeapInsertionPrivatePathsRun.afterPath t n vis) :=
  (h.write (n + 2) .evaluating (fun _ _ => stateNames_evaluating _)).write (n + 1) _
    (fun _ _ => stateNames_path _ vis)

/-- **ITS SOURCE READ**: the source's completion with a value that names no record. -/
theorem tracked_afterSource {S : List PathCell} {t : EvalState} {n : Nat} {vis : List Nat}
    (h : Tracked entry prior S (HeapInsertionPrivatePathsRun.afterPath t n vis)) (w : Result)
    (hw : ValuePrivate S w) : Tracked entry prior S (afterSource t n w vis) :=
  h.write n _ (fun r hr hn => hw r hr hn)

end TrackedWrites

/-- A valid value names no cell born at or after the heap it is valid in: in particular not the path cell its own
    allocation records. -/
theorem valuePrivate_born {S : List PathCell} {s : EvalState} {w : Result} (hp : ValuePrivate S w)
    (hv : RV s.needs w) (vis : List Nat) : ValuePrivate (S ++ [⟨s.needs.size + 1, vis⟩]) w := by
  intro r hr m
  rcases List.mem_append.1 hr with hr | hr
  · exact hp r hr m
  · obtain rfl := List.mem_singleton.1 hr
    have := hv _ m
    dsimp only at this
    omega

/-! ### The born application, over any exit domain -/

section Born

/-- `HeapInsertionPrivatePathsRun.application_of_rest` with an exit domain. -/
theorem application_of_restIn (X : Domain) (ι : Insertion) (source : Nat) (r : PathCell) (S : List PathCell)
    (x : EvalState) (K : CountedResult → Domain) (hf : PathsFrame ι S x) (hr : r ∈ S)
    (hrest : ReplyIn X ι (shiftCounted ι.site)
      (restArm evalUnbounded (ι.site.addr source) (r.visiting.map ι.site.addr))
      (restArm evalUnbounded source r.visiting) K S (markCompleted x r.cell (.ok (pathValue r.visiting, 1)))) :
    ReplyIn X ι (shiftCounted ι.site) (evalUnbounded (applicationCall (ι.site.addr source) (ι.site.addr r.cell)))
      (evalUnbounded (applicationCall source r.cell)) K S x := by
  apply replyIn_production
  obtain ⟨-, -, ho, hp⟩ := pathRead_production ι S x r hf.1.2.1 hf.2 hr none EvalCtx.empty []
  change (evalUnbounded (argumentCall (ι.site.addr r.cell))).runState _ = _ at hp
  change (evalUnbounded (argumentCall r.cell)).runState _ = _ at ho
  exact replyIn_congr_runs (arm_run _ _ _ _ _ _ _ ho) (arm_run _ _ _ _ _ _ _ hp)
    (by rw [markCompleted_eq, writeState_size]) (replyIn_nested hrest)

/-- **A BORN APPLICATION ALONG PRODUCTION, with an exit domain** (`HeapInsertionPrivatePathsRun.born_demand_of_rest`):
    the shell's completion of the application must keep `X`, given what the rest's continuation says (`V`) of the
    re-counted value. -/
theorem born_demand_ofIn (X : Domain) (ι : Insertion) (S : List PathCell) (s : EvalState) (w : Result)
    (vis : List Nat) (K V : CountedResult → Domain) (hf : PathsFrame ι S s)
    (hX : ∀ R u (o : Except Error CountedResult), X R u → (∀ out, o = .ok out → V out R u) →
      X R (markCompleted u (s.needs.size + 2) o))
    (hrest : ReplyIn X ι (shiftCounted ι.site)
      (restArm evalUnbounded (ι.site.addr s.needs.size) (vis.map ι.site.addr))
      (restArm evalUnbounded s.needs.size vis)
      (fun out R u => V (reCountValueBoundary out) R u ∧ completeK (s.needs.size + 2) K out R u)
      (S ++ [⟨s.needs.size + 1, vis⟩]) (afterPath (matAlloc s w vis) s.needs.size vis)) :
    ReplyIn X ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (s.needs.size + 2)))
      (EvalRec.demandNeedRecursive evalUnbounded (s.needs.size + 2)) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (matAlloc s w vis) := by
  have hb : ι.base ≤ s.needs.size := hf.1.2.1
  have htsize : (matAlloc s w vis).needs.size = s.needs.size + 3 := matAlloc_size s w vis
  have hbt : ι.base ≤ (matAlloc s w vis).needs.size := by omega
  have hfS : PathsFrame ι (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis) :=
    ⟨frame_matAlloc w vis hf.1, pathCells_matAlloc w vis hf.2⟩
  have hnoApp : NoRecord (S ++ [⟨s.needs.size + 1, vis⟩]) (s.needs.size + 2) :=
    born_noRecord hf.2 vis (by omega) (by omega)
  obtain ⟨-, -, happ⟩ := matAlloc_cells s w vis
  have hmem : (⟨s.needs.size + 1, vis⟩ : PathCell) ∈ S ++ [⟨s.needs.size + 1, vis⟩] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hf1 := pathsFrame_writeState (t := matAlloc s w vis) .evaluating hnoApp hfS
  have happl := application_of_restIn X ι s.needs.size ⟨s.needs.size + 1, vis⟩ _ _
    (fun out R u => V (reCountValueBoundary out) R u ∧ completeK (s.needs.size + 2) K out R u) hf1 hmem hrest
  have hdisp : ReplyIn X ι (shiftCounted ι.site)
      (evalUnbounded (dispatchCall (ι.site.addr s.needs.size) (ι.site.addr (s.needs.size + 1))))
      (evalUnbounded (dispatchCall s.needs.size (s.needs.size + 1)))
      (fun out R u => V (reCountValueBoundary out) R u ∧ completeK (s.needs.size + 2) K out R u)
      (S ++ [⟨s.needs.size + 1, vis⟩]) (markEvaluating (matAlloc s w vis) (s.needs.size + 2)) :=
    replyIn_congr_runs (production_dispatch _ _ _) (production_dispatch _ _ _) rfl happl
  have hI := replyIn_map (f := shiftCounted ι.site) (g := shiftCounted ι.site) reCountValueBoundary
    reCountValueBoundary (fun a => reCount_shift ι.site a)
    (K := fun out R u => V out R u ∧ K out R (markCompleted u (s.needs.size + 2) (.ok out))) (replyIn_nested hdisp)
  apply replyIn_production
  refine replyIn_finish (s.needs.size + 2) V (by omega) hnoApp hX ?_ ?_ hI
  · rw [evalStep_demandNeedRecursive, step_suspended_run _ _ _ _ _ _ happ rfl]
    rfl
  · have hcell : (embedPaths ι (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis)).needs[ι.site.addr (s.needs.size + 2)]? =
        some (embedCell ι (s.needs.size + 2) { suspension := matSusp s.needs.size (s.needs.size + 1) }) := by
      rw [embedPaths_shifted ι _ _ hbt, happ, Option.map_some,
        retargetAt_of_none (recordAt?_none_of_noRecord hnoApp)]
    rw [evalStep_demandNeedRecursive,
      step_suspended_run _ _ _ _ _ _ hcell (by rw [PlanAlgorithmBridge.embedCell_state]; rfl),
      PlanAlgorithmBridge.embedCell_suspension, markEvaluating_eq, markEvaluating_eq,
      embedPaths_writeState ι _ _ _ _ hbt hnoApp]
    rfl

/-- `HeapInsertionPrivatePathsRun.rest_of_tail` with an exit domain. -/
theorem rest_of_tailIn (X : Domain) (ι : Insertion) (S : List PathCell) (s : EvalState) (w : Result)
    (vis : List Nat) (K : CountedResult → Domain) (hf : PathsFrame ι S s) (hnd : ∀ c, w ≠ .deferred c)
    (htail : ReplyIn X ι (shiftCounted ι.site)
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr) (shiftResult ι.site w))
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) vis w) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (afterSource (matAlloc s w vis) s.needs.size w vis)) :
    ReplyIn X ι (shiftCounted ι.site) (restArm evalUnbounded (ι.site.addr s.needs.size) (vis.map ι.site.addr))
      (restArm evalUnbounded s.needs.size vis) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (afterPath (matAlloc s w vis) s.needs.size vis) := by
  have hb : ι.base ≤ s.needs.size := hf.1.2.1
  have htsize : (matAlloc s w vis).needs.size = s.needs.size + 3 := matAlloc_size s w vis
  have hnoSrc : NoRecord (S ++ [⟨s.needs.size + 1, vis⟩]) s.needs.size :=
    born_noRecord hf.2 vis (Nat.le_refl _) (by omega)
  obtain ⟨hsrc, -, -⟩ := matAlloc_cells s w vis
  have hsrc2 : (afterPath (matAlloc s w vis) s.needs.size vis).needs[s.needs.size]? =
      some { suspension := .ready (w, Result.valueCount w) } := by
    unfold afterPath
    rw [markCompleted_eq, writeState_get_ne _ _ (by omega), markEvaluating_eq, writeState_get_ne _ _ (by omega), hsrc]
  have hsz2 : ι.base ≤ (afterPath (matAlloc s w vis) s.needs.size vis).needs.size := by
    unfold afterPath; rw [markCompleted_eq, writeState_size, markEvaluating_eq, writeState_size]; omega
  have hshiftnd : ∀ d, shiftResult ι.site w ≠ .deferred d := by
    intro d h
    cases w with
    | deferred c => exact hnd c rfl
    | _ => simp [shiftResult] at h
  obtain ⟨-, ho⟩ := readyRead_production _ s.needs.size _ (w, Result.valueCount w) hsrc2 rfl rfl hnd
  have hcell : (embedPaths ι (S ++ [⟨s.needs.size + 1, vis⟩])
        (afterPath (matAlloc s w vis) s.needs.size vis)).needs[ι.site.addr s.needs.size]? =
      some (embedCell ι s.needs.size { suspension := .ready (w, Result.valueCount w) }) := by
    rw [embedPaths_shifted ι _ _ hsz2, hsrc2, Option.map_some, retargetAt_of_none (recordAt?_none_of_noRecord hnoSrc)]
  obtain ⟨-, hp⟩ := readyRead_production _ (ι.site.addr s.needs.size) _
    (shiftResult ι.site w, Result.valueCount w) hcell
    (by rw [PlanAlgorithmBridge.embedCell_suspension]; rfl) (by rw [PlanAlgorithmBridge.embedCell_state]; rfl) hshiftnd
  refine replyIn_congr_runs (s' := afterSource (matAlloc s w vis) s.needs.size w vis) ?_ ?_ ?_ htail
  · unfold restArm
    rw [EvalM.bind_runState, map_run, ho]
    rfl
  · unfold restArm
    rw [EvalM.bind_runState, map_run, hp]
    unfold afterSource
    rw [markCompleted_eq, markCompleted_eq, embedPaths_writeState ι _ _ _ _ hsz2 hnoSrc]
    rfl
  · unfold afterSource; rw [markCompleted_eq, writeState_size]

end Born

/-! ### The born application over the tracked domain -/

/-- The continuation the rest of a born application's arm owes over the tracked domain: the materialized value names
    no record, and the caller's obligation holds at the completed application (`completeK`). -/
def completeKT (a : Nat) (K : CountedResult → Domain) : CountedResult → Domain :=
  fun out R u => ValuePrivate R (reCountValueBoundary out).1 ∧ completeK a K out R u

/-- **A BORN APPLICATION KEEPS THE HISTORY.** From a tracked state, over a lazy, valid source value that names no
    record and a state with E-5's invariant: the allocation is tracked with its new record, and so is the entry the
    rest of the arm is handed (the application evaluating, its path read). Then the application's VALUE demand is a
    tracked reply whenever the rest is one from that entry whose value names no record: the demand shell's completion
    of the application keeps the history. -/
theorem born_demand_tracked (entry : EvalState) (prior : List RunEvent) (ι : Insertion) (S : List PathCell)
    (s : EvalState) (w : Result) (vis : List Nat) (K : CountedResult → Domain) (hf : PathsFrame ι S s)
    (htr : Tracked entry prior S s) (hlazy : w.isLazy = true) (hinv : Inv s) (hw : RV s.needs w)
    (hpriv : ValuePrivate S w)
    (hrest : ∀ past, RunHistory entry past (S ++ [⟨s.needs.size + 1, vis⟩])
        (afterPath (matAlloc s w vis) s.needs.size vis) →
      ReplyIn (Tracked entry past) ι (shiftCounted ι.site)
        (restArm evalUnbounded (ι.site.addr s.needs.size) (vis.map ι.site.addr))
        (restArm evalUnbounded s.needs.size vis) (completeKT (s.needs.size + 2) K) (S ++ [⟨s.needs.size + 1, vis⟩])
        (afterPath (matAlloc s w vis) s.needs.size vis)) :
    Tracked entry prior (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis) ∧
      ReplyIn (Tracked entry prior) ι (shiftCounted ι.site)
        (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (s.needs.size + 2)))
        (EvalRec.demandNeedRecursive evalUnbounded (s.needs.size + 2)) K (S ++ [⟨s.needs.size + 1, vis⟩])
        (matAlloc s w vis) := by
  have h0 := htr.allocate w vis hlazy hinv hw hpriv
  exact ⟨h0, born_demand_ofIn _ ι S s w vis K (fun out R _ => ValuePrivate R out.1) hf
    (fun R u o h hv => tracked_complete _ o h hv)
    (replyIn_extends_history (tracked_afterPath h0 _ _) hrest)⟩

/-- **THE SOURCE READ OF A BORN APPLICATION KEEPS THE HISTORY**, for a source that is no bare position: the tail is
    handed a tracked entry. -/
theorem rest_of_tail_tracked (entry : EvalState) (prior : List RunEvent) (ι : Insertion) (S : List PathCell)
    (s : EvalState) (w : Result) (vis : List Nat) (K : CountedResult → Domain) (hf : PathsFrame ι S s)
    (hnd : ∀ c, w ≠ .deferred c) (hw : RV s.needs w) (hpriv : ValuePrivate S w)
    (htr : Tracked entry prior (S ++ [⟨s.needs.size + 1, vis⟩]) (afterPath (matAlloc s w vis) s.needs.size vis))
    (htail : ∀ past, RunHistory entry past (S ++ [⟨s.needs.size + 1, vis⟩])
        (afterSource (matAlloc s w vis) s.needs.size w vis) →
      ReplyIn (Tracked entry past) ι (shiftCounted ι.site)
        (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr) (shiftResult ι.site w))
        (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) vis w) K (S ++ [⟨s.needs.size + 1, vis⟩])
        (afterSource (matAlloc s w vis) s.needs.size w vis)) :
    ReplyIn (Tracked entry prior) ι (shiftCounted ι.site)
      (restArm evalUnbounded (ι.site.addr s.needs.size) (vis.map ι.site.addr))
      (restArm evalUnbounded s.needs.size vis) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (afterPath (matAlloc s w vis) s.needs.size vis) :=
  rest_of_tailIn _ ι S s w vis K hf hnd
    (replyIn_extends_history (tracked_afterSource htr w (valuePrivate_born hpriv hw vis)) htail)

/-! ## 6. The foreign replies' invariant -/

theorem mentions_of_vp {r : Result} {a : Nat} (h : VerdictProvenance.Mentions r a) : Mentions r a := by
  induction h with
  | callRef a => exact .callRef a
  | argView a => exact .argView a
  | seq hx _ ih => exact .seq hx ih
  | list hx _ ih => exact .list hx ih
  | deferred a => exact .deferred a
  | pendingPosition hc => exact .pendingPosition hc
  | pendingVerdict hc => exact .pendingVerdict hc

theorem mentions_to_vp {r : Result} {a : Nat} (h : Mentions r a) : VerdictProvenance.Mentions r a := by
  induction h with
  | callRef a => exact .callRef a
  | argView a => exact .argView a
  | seq hx _ ih => exact .seq hx ih
  | list hx _ ih => exact .list hx ih
  | deferred a => exact .deferred a
  | pendingPosition hc => exact .pendingPosition hc
  | pendingVerdict hc => exact .pendingVerdict hc

/-- E-24 (viii)'s validity of a value is E-5's and more. -/
theorem rv_of_vp {h : Array NeedCell} {r : Result} (v : VerdictProvenance.RV h r) : RV h r :=
  fun a m => v.1 a (mentions_to_vp m)

theorem vev_of_vp {h : Array NeedCell} {env : ValEnv} (v : VerdictProvenance.VEV h env) : VEV h env :=
  fun p hp => rv_of_vp (v p hp)

theorem cellV_of_vp {h : Array NeedCell} {a : Nat} {c : NeedCell} (v : VerdictProvenance.CellV h a c) : CellV h c := by
  obtain ⟨hs, hst, hp, hcal, hrec, -⟩ := v
  refine ⟨?_, ?_, ?_, hcal, hrec⟩
  · cases hc : c.suspension with
    | expression _ _ _ => rw [hc] at hs; exact ⟨hs.1, vev_of_vp hs.2⟩
    | collector _ => rw [hc] at hs; exact hs
    | ready _ => rw [hc] at hs; exact rv_of_vp hs
    | applied _ _ _ _ _ => rw [hc] at hs; exact ⟨hs.1, hs.2.1, vev_of_vp hs.2.2⟩
  · cases hc : c.state with
    | completed o =>
      cases o with
      | ok r => rw [hc] at hst; exact rv_of_vp hst
      | error _ => trivial
    | suspended | evaluating => trivial
  · cases hc : c.plan with
    | prepared o =>
      cases o with
      | ok cells => rw [hc] at hp; exact hp
      | error _ => trivial
    | unprepared | preparing => trivial

/-- **E-24 (viii)'s invariant gives E-5's.** -/
theorem inv_of_vp {s : EvalState} (v : VerdictProvenance.Inv s) : Inv s :=
  ⟨v.collectors, fun a c hc => cellV_of_vp (v.cells a c hc),
    fun i act hi => ⟨(v.activations i act hi).1, vev_of_vp (v.activations i act hi).2⟩,
    fun p hp => rv_of_vp (v.cache p hp), v.aliasCells⟩

section Foreign

variable {ι : Insertion} {entry : EvalState} {prior : List RunEvent}

/-- **WHAT A FOREIGN REPLY MUST KEEP, AND WHAT IS ALREADY KEPT.** A production computation that E-24 (viii)'s pass
    covers (`VerdictProvenance.SoundOver`: from its `Inv` and the call's precondition it ends in its `Inv`, EXTENDING
    the heap, with an address-valid value) is a tracked reply from every tracked state as soon as it adds no record,
    leaves the records hidden and answers a value that names no record. The heap order, the invariant and the
    value's validity at the exit come from the pass; privacy is the residual. -/
theorem replyIn_tracked_of_sound {f : CountedResult → CountedResult} {mp mo : EvalM CountedResult}
    {pre : Array NeedCell → Prop} {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hsound : VerdictProvenance.SoundOver VerdictProvenance.Inv pre mo (fun r h => VerdictProvenance.CRV h r))
    (hinv : VerdictProvenance.Inv s) (hpre : pre s.needs) (htr : Tracked entry prior S s)
    (h : ReplyIn (fun R t => R = S ∧ Hidden R t) ι f mp mo (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s) :
    ReplyIn (Tracked entry prior) ι f mp mo
      (fun v R t => VerdictProvenance.Inv t ∧ RV t.needs v.1 ∧ ValuePrivate R v.1 ∧ K v R t) S s := by
  obtain ⟨hinvT, hext, hpost⟩ := hsound s hinv hpre
  obtain ⟨hiff, hrun⟩ := h
  refine ⟨hiff, fun hn => ?_⟩
  obtain ⟨R, hg, hz, hf, ⟨rfl, hhid⟩, heq, hk⟩ := hrun hn
  exact ⟨R, hg, hz, hf, htr.step hext hhid, heq,
    fun v hv => ⟨hinvT, rv_of_vp (hpost v hv), (hk v hv).1, (hk v hv).2⟩⟩

/-- **`demandReq`'s invariant.** A position's or verdict cell's VALUE demand along production, from a tracked state
    with E-24 (viii)'s invariant, is a tracked reply when it adds no record, keeps the records hidden and answers a
    value that names no record; its continuation then also has the invariant and the value's validity at the exit
    (what `Tracked.allocate` asks to materialize that value). -/
theorem demandReq_tracked (a : Nat) {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hinv : VerdictProvenance.Inv s) (htr : Tracked entry prior S s)
    (h : ReplyIn (fun R t => R = S ∧ Hidden R t) ι (shiftCounted ι.site)
      (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a)) (EvalRec.demandNeedRecursive evalUnbounded a)
      (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s) :
    ReplyIn (Tracked entry prior) ι (shiftCounted ι.site)
      (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a)) (EvalRec.demandNeedRecursive evalUnbounded a)
      (fun v R t => VerdictProvenance.Inv t ∧ RV t.needs v.1 ∧ ValuePrivate R v.1 ∧ K v R t) S s :=
  replyIn_tracked_of_sound (pre := fun _ => True)
    (VerdictProvenance.production_sound_all (.demandNeedRecursive a)) hinv trivial htr h

/-- **`sourceReq`'s invariant**: the same for the source read of a born application whose value is a bare position;
    the pass's precondition is the source cell's liveness. -/
theorem sourceReq_tracked (a : Nat) {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hinv : VerdictProvenance.Inv s) (hlive : a < s.needs.size) (htr : Tracked entry prior S s)
    (h : ReplyIn (fun R t => R = S ∧ Hidden R t) ι (shiftCounted ι.site)
      (evalUnbounded (argumentCall (ι.site.addr a))) (evalUnbounded (argumentCall a))
      (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s) :
    ReplyIn (Tracked entry prior) ι (shiftCounted ι.site)
      (evalUnbounded (argumentCall (ι.site.addr a))) (evalUnbounded (argumentCall a))
      (fun v R t => VerdictProvenance.Inv t ∧ RV t.needs v.1 ∧ ValuePrivate R v.1 ∧ K v R t) S s :=
  replyIn_tracked_of_sound (VerdictProvenance.production_sound_all (argumentCall a)) hinv
    ⟨fun b e => by cases e; exact hlive, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    htr h

end Foreign


/-! ## 7. The bridge from replies in every form -/

section Bridge

open KatLang.PlanAlgorithmBridge KatLang.PlanRouteBridge
open KatLang.HeapInsertionPrivatePathsBridge (InsertedPathsAt HistoryFrom)
open KatLang.MemberStability (parameterAddressIn)

/-- **Replies with an exit domain are the bridge's contract** (`HeapInsertionPrivatePathsBridge.InsertedPathsAt`)
    over their entry domain, with the records' frame AND the exit domain at the exit. -/
theorem insertedPathsAt_of_replyIn {α : Type} {ι : Insertion} {D X : Domain} {ρ : Site → α → α} {mp mo : EvalM α}
    (h : ∀ S s, D S s → ReplyIn X ι (ρ ι.site) mp mo (fun _ _ _ => True) S s) :
    InsertedPathsAt D (fun R t => PathsFrame ι R t ∧ X R t) ι ρ mp mo := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  refine ⟨hiff, fun hn => ?_⟩
  obtain ⟨R, hg, -, hf, hx, eq, -⟩ := hrun hn
  exact ⟨R, hg, ⟨hf, hx⟩, by rw [eq, PlanAlgorithmBridge.shiftExcept_eq_map]⟩

/-- **THE CONDITIONAL BRIDGE FROM REPLIES WITH AN EXIT DOMAIN.**
    `HeapInsertionPrivatePathsRun.algorithm_core_bridge_of_replies` with its receiver read and tail as replies that
    END in `X`, the tail asked only from entries in `X`: the final records lie in `X` too. With `X` the full domain
    this is the former bridge (`algorithm_core_bridge_of_replies'`); with `X := Tracked entry prior` it carries the
    run history through both contracts (`tracked_bridge_private`). -/
theorem algorithm_core_bridge_of_repliesIn (E : EvalState → Prop) (X : Domain) (a : Nat) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyIn X (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue receiver shape.caller shape.values)
      (invocationReceiverValue receiver shape.caller shape.values) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue receiver shape.caller shape.values) v t →
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S t → X S t →
      ReplyIn X (planInsertion x.needs.size a shape.callee shape.caller shape.values
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩)
        (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some shape.args) shape.caller shape.values)
        (algorithmOfValue v (some shape.args) shape.caller shape.values) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      X S ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (finalInsertion x a shape receiver) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x) := by
  obtain ⟨S, hg, ⟨hf, hx⟩, hb⟩ := HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths E
    (fun R t => PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) R t ∧
      X R t)
    (fun _ _ h => h.1.2) a shape receiver fallback x ca hedge hnp ha hshape hroute hnone hinv hE
    (insertedPathsAt_of_replyIn (fun S s h => by obtain ⟨rfl, hs⟩ := h; exact rread s hs))
    kread hentry
    (fun v => insertedPathsAt_of_replyIn (fun S t h => rtail v S t h.1 h.2.1 h.2.2))
    ktail hcomp
  exact ⟨S, hg, hf, hx, hb⟩

/-- `HeapInsertionPrivatePathsRun.algorithm_core_bridge_of_replies` is the full-domain case. -/
theorem algorithm_core_bridge_of_replies' (E : EvalState → Prop) (a : Nat) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyAt (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue receiver shape.caller shape.values)
      (invocationReceiverValue receiver shape.caller shape.values) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue receiver shape.caller shape.values) v t →
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S t →
      ReplyAt (planInsertion x.needs.size a shape.callee shape.caller shape.values
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩)
        (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some shape.args) shape.caller shape.values)
        (algorithmOfValue v (some shape.args) shape.caller shape.values) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (finalInsertion x a shape receiver) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x) := by
  obtain ⟨S, hg, hf, -, hb⟩ := algorithm_core_bridge_of_repliesIn E (fun _ _ => True) a shape receiver fallback x ca
    hedge hnp ha hshape hroute hnone hinv hE (fun s hs => replyIn_true_iff.2 (rread s hs)) kread hentry
    (fun v S t hA hf _ => replyIn_true_iff.2 (rtail v S t hA hf)) ktail hcomp
  exact ⟨S, hg, hf, hb⟩

/-- **THE DOT FORM `target.Algorithm(args)` FROM REPLIES WITH AN EXIT DOMAIN**, when selection chooses the
    intrinsic: `HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_paths` at `G := PathsFrame ι ∧ X`. -/
theorem algorithm_bridge_dot_of_repliesIn (E : EvalState → Prop) (X : Domain) (a : Nat) (target fallback : Expr)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (x x' : EvalState) (alg? : Option Algorithm) (ca : NeedCell)
    (hnp : ∀ p, target ≠ .param p)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember target "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? target ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx target "Algorithm" alg? = .ok (.miss .algorithm))
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyIn X
      (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue target ctx env)
      (invocationReceiverValue target ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue target ctx env))
    (hentry : ∀ v t, After E (invocationReceiverValue target ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue target ctx env) v t →
      PathsFrame (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env .evaluating) S t →
      X S t →
      ReplyIn X (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue target ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes (evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env .evaluating) S
        ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState
          x).2 ∧
      X S ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState
        x).2 ∧
      BridgedPaths (finalInsertion x a (dotShape target fallback args ctx env) target) S
        ((ordinaryCall productionPlanRoute a (dotShape target fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState
          x) := by
  obtain ⟨S, hg, ⟨hf, hx⟩, hb⟩ := HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_paths E
    (fun R t => PathsFrame (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env
      .evaluating) R t ∧ X R t)
    (fun _ _ h => h.1.2) a target fallback args ctx env x x' alg? ca hnp ha hsus hroute hnone hprobe hmiss hinv hE
    (insertedPathsAt_of_replyIn (fun S s h => by obtain ⟨rfl, hs⟩ := h; exact rread s hs))
    kread hentry
    (fun v => insertedPathsAt_of_replyIn (fun S t h => rtail v S t h.1 h.2.1 h.2.2))
    ktail hprod
  exact ⟨S, hg, hf, hx, hb⟩

/-- **THE DOT FORM FROM `ReplyAt` CONTRACTS** (the full domain). -/
theorem algorithm_bridge_dot_of_replies (E : EvalState → Prop) (a : Nat) (target fallback : Expr)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (x x' : EvalState) (alg? : Option Algorithm) (ca : NeedCell)
    (hnp : ∀ p, target ≠ .param p)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember target "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? target ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx target "Algorithm" alg? = .ok (.miss .algorithm))
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyAt
      (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue target ctx env)
      (invocationReceiverValue target ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue target ctx env))
    (hentry : ∀ v t, After E (invocationReceiverValue target ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue target ctx env) v t →
      PathsFrame (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env .evaluating) S t →
      ReplyAt (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue target ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes (evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env .evaluating) S
        ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState
          x).2 ∧
      BridgedPaths (finalInsertion x a (dotShape target fallback args ctx env) target) S
        ((ordinaryCall productionPlanRoute a (dotShape target fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState
          x) := by
  obtain ⟨S, hg, hf, -, hb⟩ := algorithm_bridge_dot_of_repliesIn E (fun _ _ => True) a target fallback args ctx env
    x x' alg? ca hnp ha hsus hroute hnone hprobe hmiss hinv hE (fun s hs => replyIn_true_iff.2 (rread s hs))
    kread hentry (fun v S t hA hf _ => replyIn_true_iff.2 (rtail v S t hA hf)) ktail hprod
  exact ⟨S, hg, hf, hb⟩

/-- **THE GROUPED FORM `(receiver.Algorithm)(args)` FROM REPLIES WITH AN EXIT DOMAIN**:
    `HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_paths` at `G := PathsFrame ι ∧ X`. -/
theorem algorithm_bridge_grouped_of_repliesIn (E : EvalState → Prop) (X : Domain) (a : Nat) (receiver fallback : Expr)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell)
    (hnp : ∀ p, receiver ≠ .param p)
    (hdecided : (withCtx (CtxMsg.call (.dotMember receiver "Algorithm" fallback none))
      (algorithmIntrinsicRoute receiver ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember receiver "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyIn X
      (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue receiver ctx env)
      (invocationReceiverValue receiver ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver ctx env))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue receiver ctx env) v t →
      PathsFrame (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env .evaluating) S
        t → X S t →
      ReplyIn X (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env) s) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env .evaluating) S
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s).2 ∧
      X S ((reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s).2 ∧
      BridgedPaths (finalInsertion x a (groupedShape receiver fallback args ctx env) receiver) S
        ((ordinaryCall productionPlanRoute a (groupedShape receiver fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s) := by
  obtain ⟨S, hg, ⟨hf, hx⟩, hb⟩ := HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_paths E
    (fun R t => PathsFrame (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env
      .evaluating) R t ∧ X R t)
    (fun _ _ h => h.1.2) a receiver fallback args ctx env s x ca hnp hdecided ha hsus hroute hnone hinv hE
    (insertedPathsAt_of_replyIn (fun S s h => by obtain ⟨rfl, hs⟩ := h; exact rread s hs))
    kread hentry
    (fun v => insertedPathsAt_of_replyIn (fun S t h => rtail v S t h.1 h.2.1 h.2.2))
    ktail hprod
  exact ⟨S, hg, hf, hx, hb⟩

/-- **THE GROUPED FORM FROM `ReplyAt` CONTRACTS** (the full domain). -/
theorem algorithm_bridge_grouped_of_replies (E : EvalState → Prop) (a : Nat) (receiver fallback : Expr)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell)
    (hnp : ∀ p, receiver ≠ .param p)
    (hdecided : (withCtx (CtxMsg.call (.dotMember receiver "Algorithm" fallback none))
      (algorithmIntrinsicRoute receiver ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember receiver "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyAt
      (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue receiver ctx env)
      (invocationReceiverValue receiver ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver ctx env))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue receiver ctx env) v t →
      PathsFrame (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env .evaluating) S
        t →
      ReplyAt (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env) s) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env .evaluating) S
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s).2 ∧
      BridgedPaths (finalInsertion x a (groupedShape receiver fallback args ctx env) receiver) S
        ((ordinaryCall productionPlanRoute a (groupedShape receiver fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s) := by
  obtain ⟨S, hg, hf, -, hb⟩ := algorithm_bridge_grouped_of_repliesIn E (fun _ _ => True) a receiver fallback args ctx
    env s x ca hnp hdecided ha hsus hroute hnone hinv hE (fun s hs => replyIn_true_iff.2 (rread s hs)) kread hentry
    (fun v S t hA hf _ => replyIn_true_iff.2 (rtail v S t hA hf)) ktail hprod
  exact ⟨S, hg, hf, hb⟩

/-- **THE PARAMETER-RECEIVER CORE FROM REPLIES WITH AN EXIT DOMAIN**:
    `HeapInsertionPrivatePathsBridge.algorithm_core_bridge_param_paths` at `G := PathsFrame ι ∧ X`. One insertion
    (`paramInsertion`, site `⟨x.needs.size, 1⟩`) serves the read and the tail. -/
theorem algorithm_core_bridge_param_of_repliesIn (E : EvalState → Prop) (X : Domain) (a : Nat)
    (shape : NeedPlan.CallShape) (name : Ident) (fallback : Expr) (x : EvalState) (ca : NeedCell) (b : Nat)
    (hedge : shape.callee = .dotMember (.param name) "Algorithm" fallback none)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name shape.caller = some b) (hq : shape.caller.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyIn X (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
      (shiftResult ⟨x.needs.size, 1⟩) (invocationReceiverValue (.param name) shape.caller shape.values)
      (invocationReceiverValue (.param name) shape.caller shape.values) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) shape.caller shape.values))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) shape.caller shape.values) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue (.param name) shape.caller shape.values) v t →
      PathsFrame (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S t → X S t →
      ReplyIn X (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) (shiftCounted ⟨x.needs.size, 1⟩)
        (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some shape.args) shape.caller shape.values)
        (algorithmOfValue v (some shape.args) shape.caller shape.values) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S
        ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x).2 ∧
      X S ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x) := by
  obtain ⟨S, hg, ⟨hf, hx⟩, hb⟩ := HeapInsertionPrivatePathsBridge.algorithm_core_bridge_param_paths E
    (fun R t => PathsFrame (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) R t ∧ X R t)
    (fun _ _ h => h.1.2) a shape name fallback x ca b hedge ha hshape hroute hnone hbound hq hbk hinv hE
    (insertedPathsAt_of_replyIn (fun S s h => by obtain ⟨rfl, hs⟩ := h; exact rread s hs))
    kread hmemo hentry
    (fun v => insertedPathsAt_of_replyIn (fun S t h => rtail v S t h.1 h.2.1 h.2.2))
    ktail hcomp
  exact ⟨S, hg, hf, hx, hb⟩

/-- **THE PARAMETER-RECEIVER CORE FROM `ReplyAt` CONTRACTS** (the full domain). -/
theorem algorithm_core_bridge_param_of_replies (E : EvalState → Prop) (a : Nat)
    (shape : NeedPlan.CallShape) (name : Ident) (fallback : Expr) (x : EvalState) (ca : NeedCell) (b : Nat)
    (hedge : shape.callee = .dotMember (.param name) "Algorithm" fallback none)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name shape.caller = some b) (hq : shape.caller.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyAt (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
      (shiftResult ⟨x.needs.size, 1⟩) (invocationReceiverValue (.param name) shape.caller shape.values)
      (invocationReceiverValue (.param name) shape.caller shape.values) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) shape.caller shape.values))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) shape.caller shape.values) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue (.param name) shape.caller shape.values) v t →
      PathsFrame (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S t →
      ReplyAt (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) (shiftCounted ⟨x.needs.size, 1⟩)
        (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some shape.args) shape.caller shape.values)
        (algorithmOfValue v (some shape.args) shape.caller shape.values) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S
        ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x) := by
  obtain ⟨S, hg, hf, -, hb⟩ := algorithm_core_bridge_param_of_repliesIn E (fun _ _ => True) a shape name fallback x
    ca b hedge ha hshape hroute hnone hbound hq hbk hinv hE (fun s hs => replyIn_true_iff.2 (rread s hs)) kread hmemo
    hentry (fun v S t hA hf _ => replyIn_true_iff.2 (rtail v S t hA hf)) ktail hcomp
  exact ⟨S, hg, hf, hb⟩

/-- **THE PARAMETER-RECEIVER DOT FORM `r.Algorithm(args)` FROM REPLIES WITH AN EXIT DOMAIN**:
    `HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_param_paths` at `G := PathsFrame ι ∧ X`. -/
theorem algorithm_bridge_dot_param_of_repliesIn (E : EvalState → Prop) (X : Domain) (a : Nat) (name : Ident)
    (fallback : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (x x' : EvalState)
    (alg? : Option Algorithm) (ca : NeedCell) (b : Nat)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? (.param name) ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx (.param name) "Algorithm" alg? = .ok (.miss .algorithm))
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyIn X
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
      (shiftResult ⟨x.needs.size, 1⟩) (invocationReceiverValue (.param name) ctx env)
      (invocationReceiverValue (.param name) ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue (.param name) ctx env) v t →
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S t →
      X S t →
      ReplyIn X (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
        (shiftCounted ⟨x.needs.size, 1⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((reCountValueBoundary <$>
          evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x).2 ∧
      X S ((reCountValueBoundary <$>
        evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x).2 ∧
      BridgedPaths (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((ordinaryCall productionPlanRoute a (dotShape (.param name) fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x) := by
  obtain ⟨S, hg, ⟨hf, hx⟩, hb⟩ := HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_param_paths E
    (fun R t => PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx
      env b) R t ∧ X R t)
    (fun _ _ h => h.1.2) a name fallback args ctx env x x' alg? ca b ha hsus hroute hnone hprobe hmiss hbound hq
    hbk hinv hE
    (insertedPathsAt_of_replyIn (fun S s h => by obtain ⟨rfl, hs⟩ := h; exact rread s hs))
    kread hmemo hentry
    (fun v => insertedPathsAt_of_replyIn (fun S t h => rtail v S t h.1 h.2.1 h.2.2))
    ktail hprod
  exact ⟨S, hg, hf, hx, hb⟩

/-- **THE PARAMETER-RECEIVER DOT FORM FROM `ReplyAt` CONTRACTS** (the full domain). -/
theorem algorithm_bridge_dot_param_of_replies (E : EvalState → Prop) (a : Nat) (name : Ident)
    (fallback : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (x x' : EvalState)
    (alg? : Option Algorithm) (ca : NeedCell) (b : Nat)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? (.param name) ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx (.param name) "Algorithm" alg? = .ok (.miss .algorithm))
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyAt
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
      (shiftResult ⟨x.needs.size, 1⟩) (invocationReceiverValue (.param name) ctx env)
      (invocationReceiverValue (.param name) ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue (.param name) ctx env) v t →
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S t →
      ReplyAt (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
        (shiftCounted ⟨x.needs.size, 1⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((reCountValueBoundary <$>
          evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x).2 ∧
      BridgedPaths (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((ordinaryCall productionPlanRoute a (dotShape (.param name) fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x) := by
  obtain ⟨S, hg, hf, -, hb⟩ := algorithm_bridge_dot_param_of_repliesIn E (fun _ _ => True) a name fallback args ctx
    env x x' alg? ca b ha hsus hroute hnone hprobe hmiss hbound hq hbk hinv hE
    (fun s hs => replyIn_true_iff.2 (rread s hs)) kread hmemo hentry
    (fun v S t hA hf _ => replyIn_true_iff.2 (rtail v S t hA hf)) ktail hprod
  exact ⟨S, hg, hf, hb⟩

/-- **THE PARAMETER-RECEIVER GROUPED FORM `(r.Algorithm)(args)` FROM REPLIES WITH AN EXIT DOMAIN**:
    `HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_param_paths` at `G := PathsFrame ι ∧ X`. -/
theorem algorithm_bridge_grouped_param_of_repliesIn (E : EvalState → Prop) (X : Domain) (a : Nat) (name : Ident)
    (fallback : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell) (b : Nat)
    (hdecided : (withCtx (CtxMsg.call (.dotMember (.param name) "Algorithm" fallback none))
      (algorithmIntrinsicRoute (.param name) ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember (.param name) "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyIn X
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
      (shiftResult ⟨x.needs.size, 1⟩) (invocationReceiverValue (.param name) ctx env)
      (invocationReceiverValue (.param name) ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue (.param name) ctx env) v t →
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S t →
      X S t →
      ReplyIn X (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
        (shiftCounted ⟨x.needs.size, 1⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env) s) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s).2 ∧
      X S ((reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s).2 ∧
      BridgedPaths (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((ordinaryCall productionPlanRoute a (groupedShape (.param name) fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s) := by
  obtain ⟨S, hg, ⟨hf, hx⟩, hb⟩ := HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_param_paths E
    (fun R t => PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx
      env b) R t ∧ X R t)
    (fun _ _ h => h.1.2) a name fallback args ctx env s x ca b hdecided ha hsus hroute hnone hbound hq hbk hinv hE
    (insertedPathsAt_of_replyIn (fun S s h => by obtain ⟨rfl, hs⟩ := h; exact rread s hs))
    kread hmemo hentry
    (fun v => insertedPathsAt_of_replyIn (fun S t h => rtail v S t h.1 h.2.1 h.2.2))
    ktail hprod
  exact ⟨S, hg, hf, hx, hb⟩

/-- **THE PARAMETER-RECEIVER GROUPED FORM FROM `ReplyAt` CONTRACTS** (the full domain). -/
theorem algorithm_bridge_grouped_param_of_replies (E : EvalState → Prop) (a : Nat) (name : Ident)
    (fallback : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell) (b : Nat)
    (hdecided : (withCtx (CtxMsg.call (.dotMember (.param name) "Algorithm" fallback none))
      (algorithmIntrinsicRoute (.param name) ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember (.param name) "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyAt
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
      (shiftResult ⟨x.needs.size, 1⟩) (invocationReceiverValue (.param name) ctx env)
      (invocationReceiverValue (.param name) ctx env) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) ctx env) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue (.param name) ctx env) v t →
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S t →
      ReplyAt (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b)
        (shiftCounted ⟨x.needs.size, 1⟩) (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
        (algorithmOfValue v (some args) ctx env) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env) s) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s).2 ∧
      BridgedPaths (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((ordinaryCall productionPlanRoute a (groupedShape (.param name) fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s) := by
  obtain ⟨S, hg, hf, -, hb⟩ := algorithm_bridge_grouped_param_of_repliesIn E (fun _ _ => True) a name fallback args
    ctx env s x ca b hdecided ha hsus hroute hnone hbound hq hbk hinv hE
    (fun s hs => replyIn_true_iff.2 (rread s hs)) kread hmemo hentry
    (fun v S t hA hf _ => replyIn_true_iff.2 (rtail v S t hA hf)) ktail hprod
  exact ⟨S, hg, hf, hb⟩

/-! ### The tracked domain at the bridge -/

/-- **A PATH HISTORY IS TRACKED**: the bridge's history domain (`HeapInsertionPrivatePathsBridge.HistoryFrom`) lies
    in the tracked domain over the same events. -/
theorem tracked_of_historyFrom {entry : EvalState} {prior : List PathEvent} {S : List PathCell} {t : EvalState}
    (h : HistoryFrom entry prior S t) : Tracked entry (prior.map runEventOf) S t := by
  obtain ⟨-, more, hist⟩ := h
  exact ⟨more.map runEventOf, by simpa only [List.map_append] using RunHistory.ofPath hist⟩

/-- **WHAT THE TRACKED BRIDGE CONCLUDES.** Any written form's conclusion at `X := Tracked entry prior` gives final
    records that grew from none, the plan's outcome shifted, the final states inserted over the records, AND their run
    history: every record born by its own allocation (with `PathHistory.birth`'s premises), still holding its
    installed source, path and application, and hidden (named by its own application only) in the final state. -/
theorem tracked_bridge_private {entry : EvalState} {prior : List RunEvent} {ι : Insertion} {G : Domain}
    {plan prod : Except Error CountedResult × EvalState}
    (bridge : ∃ S, Grows entry.needs.size [] S ∧ G S prod.2 ∧ Tracked entry prior S prod.2 ∧
      BridgedPaths ι S plan prod) :
    ∃ S more, Grows entry.needs.size [] S ∧ plan.1 = shiftExcept (shiftCounted ι.site) prod.1 ∧
      InsertedPaths ι S plan.2 prod.2 ∧ RunHistory entry (more ++ prior) S prod.2 ∧ Hidden S prod.2 ∧
      (∀ r ∈ S, Installed prod.2 r) ∧
      ∀ r ∈ S, ∃ before v, RunEvent.allocate before v r.visiting ∈ more ++ prior ∧
        r.cell = before.needs.size + 1 ∧ v.isLazy = true ∧ Inv before ∧ RV before.needs v ∧
        HoldsAt prod.2.needs before.needs.size (.ready (v, Result.valueCount v)) := by
  obtain ⟨S, hg, -, ⟨more, hist⟩, outcome, inserted⟩ := bridge
  exact ⟨S, more, hg, outcome, inserted, hist, hist.hidden, hist.installed, fun r hr => hist.birth hr⟩

/-- **THE CORE BRIDGE OVER THE TRACKED DOMAIN.** The receiver read from the flight ends tracked from it. The tail
    extends the receiver's history, so the final records have their run history from the flight, are hidden and
    keep their installed triples. The other written forms take the same `X` with `replyIn_extends_history`
    and conclude the same through `tracked_bridge_private`. -/
theorem algorithm_core_bridge_tracked (E : EvalState → Prop) (a : Nat) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyIn (Tracked x [])
      (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue receiver shape.caller shape.values)
      (invocationReceiverValue receiver shape.caller shape.values) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → PlanCallees t)
    (rtail : ∀ v S t past, After E (invocationReceiverValue receiver shape.caller shape.values) v t →
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S t →
      RunHistory x past S t →
      ReplyIn (Tracked x past) (planInsertion x.needs.size a shape.callee shape.caller shape.values
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩)
        (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some shape.args) shape.caller shape.values)
        (algorithmOfValue v (some shape.args) shape.caller shape.values) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values) x) :
    ∃ S more, Grows x.needs.size [] S ∧
      ((ordinaryCall productionPlanRoute a shape .algorithm).runState x).1 =
        shiftExcept (shiftCounted (finalInsertion x a shape receiver).site)
          ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).1 ∧
      InsertedPaths (finalInsertion x a shape receiver) S ((ordinaryCall productionPlanRoute a shape .algorithm).runState x).2
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      RunHistory x more S ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      Hidden S ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      (∀ r ∈ S, Installed ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState
        x).2 r) ∧
      ∀ r ∈ S, ∃ before v, RunEvent.allocate before v r.visiting ∈ more ∧
        r.cell = before.needs.size + 1 ∧ v.isLazy = true ∧ Inv before ∧ RV before.needs v ∧
        HoldsAt ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2.needs
          before.needs.size (.ready (v, Result.valueCount v)) := by
  obtain ⟨S, more, hg, outcome, inserted, hist, hid, inst, birth⟩ := tracked_bridge_private
    (algorithm_core_bridge_of_repliesIn E (Tracked x []) a shape receiver fallback x ca hedge hnp ha hshape hroute
      hnone hinv hE rread kread hentry
      (fun v S t hA hf htr => replyIn_extends_history htr (fun past => rtail v S t past hA hf)) ktail hcomp)
  rw [List.append_nil] at hist birth
  exact ⟨S, more, hg, outcome, inserted, hist, hid, inst, birth⟩

end Bridge

end KatLang.HeapInsertionPrivatePathsReplies
