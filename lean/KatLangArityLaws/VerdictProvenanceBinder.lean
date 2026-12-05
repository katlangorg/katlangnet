import KatLangArityLaws.VerdictProvenanceSpecs

open KatLang KatLang.NeedControl.Allocation KatLang.HeapAddressValidity KatLang.VerdictProvenance

/-!
# The verdict invariant (copy of `AddressInvariantBinder`): the binder and the clause-family dispatcher under `Inv`

The verdict-invariant copy of E-5's binder contracts (`VerdictProvenance`), over the heap order `HeapExt`; nothing
else changed. The account below is E-5's.

The ONE Model-C binder (`NeedBinder.bindOne` / `bindSources` / `bindPatterns`), the clause search
(`chooseBranch`, `selectFamily`) and their production instances (`bindNeedPatterns`,
`selectNeedFamilyBranch`) return a valid callee need environment and keep `Inv` on success,
non-match and every error, for EVERY capability record satisfying `CapsSpec`. Unlike FG-H1's
`CapsSound`, `CapsSpec` asks the VALUE capability for a VALID RESULT (`CRV`): a structural pattern
allocates one Ready cell per opened item of that value, and `Inv` covers Ready payloads.
-/

namespace KatLang.VerdictProvenance

/-! ## Capabilities -/

/-- The binder's capability contract under `Inv`: VALUE returns a valid result, CALLABLE keeps the
    invariant, allocation stores a valid suspension, META returns a valid adapter. -/
structure CapsSpec (caps : NeedCapabilities EvalM) : Prop where
  value : DemandSpec caps.value
  callable : ProjectSpec caps.callable
  -- Lazy collections (issue #204): the list-position read and the whole-value read return valid
  -- results too (a discovered pending list, a materialized value).
  positions : DemandSpec caps.positions
  whole : DemandSpec caps.whole
  allocate : ∀ susp, SoundI (fun h => SuspV h susp) (caps.allocate susp) (fun a h => a < h.size)
  reference : ∀ a, SoundI (fun h => a < h.size) (caps.reference a) (fun r h => r < h.size)

theorem CapsSpec.value_app {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.size) : SoundI P (caps.value a) (fun r h => CRV h r) :=
  hc.value.app hreq
theorem CapsSpec.callable_app {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.size) : SoundI P (caps.callable a) (fun _ _ => True) :=
  hc.callable.app hreq
theorem CapsSpec.positions_app {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.size) : SoundI P (caps.positions a) (fun r h => CRV h r) :=
  hc.positions.app hreq
theorem CapsSpec.whole_app {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.size) : SoundI P (caps.whole a) (fun r h => CRV h r) :=
  hc.whole.app hreq
theorem CapsSpec.structuralRead_app {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {pattern : NeedPattern} {a : Nat} (hreq : ∀ h, P h → a < h.size) :
    SoundI P (NeedBinder.structuralRead caps pattern a) (fun r h => CRV h r) := by
  cases pattern <;> first | exact hc.value.app hreq | exact hc.positions.app hreq
theorem CapsSpec.allocate_app {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {susp : NeedSuspension} (hreq : ∀ h, P h → SuspV h susp) :
    SoundI P (caps.allocate susp) (fun a h => a < h.size) :=
  SoundI.weaken (hc.allocate susp) hreq (fun _ _ g v => SuspV.mono g v) (fun _ _ h => h)
theorem CapsSpec.reference_app {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.size) : SoundI P (caps.reference a) (fun r h => r < h.size) :=
  SoundI.weaken (hc.reference a) hreq (hmono_lt a) (fun _ _ h => h)

attribute [vt_spec] CapsSpec.value_app CapsSpec.callable_app CapsSpec.allocate_app CapsSpec.reference_app
  CapsSpec.positions_app CapsSpec.whole_app CapsSpec.structuralRead_app

theorem OptEnvValid.mono {h h' : Array NeedCell} (g : HeapExt h h') {r : Option NeedEnv}
    (v : OptEnvValid r h) : OptEnvValid r h' := fun env e => ValidNeedEnv.mono g.le (v env e)
theorem OptEnvValid.get_some {h : Array NeedCell} {env : NeedEnv} (v : OptEnvValid (Option.some env) h) :
    ValidNeedEnv h env := v env rfl
theorem OptEnvValid.nothing {h : Array NeedCell} : OptEnvValid Option.none h := fun _ e => by cases e
theorem OptEnvValid.of_valid {h : Array NeedCell} {env : NeedEnv} (v : ValidNeedEnv h env) :
    OptEnvValid (Option.some env) h := fun _ e => by cases e; exact v
attribute [vt_lemmas] OptEnvValid.get_some OptEnvValid.nothing OptEnvValid.of_valid
attribute [vt_fwd] OptEnvValid.get_some

set_option hygiene false in
macro_rules | `(tactic| vt_pmono) => `(tactic| (intro _ _ _ g v; exact OptEnvValid.mono g v))

theorem ValidNeedEnv.singleton {h : Array NeedCell} {name : Ident} {a : Nat} (v : a < h.size) :
    ValidNeedEnv h [(name, a)] := by
  intro p m
  simp only [List.mem_singleton] at m
  subst m; exact v
theorem ValidNeedEnv.nil {h : Array NeedCell} : ValidNeedEnv h [] := fun _ m => by cases m
attribute [vt_lemmas] ValidNeedEnv.singleton ValidNeedEnv.nil

/-! ### NEED-04's binder state (group-aware, ALIAS-UNIFY-1) -/

theorem OptStateValid.mono {h h' : Array NeedCell} (g : HeapExt h h') {r : Option NeedBindState}
    (v : OptStateValid r h) : OptStateValid r h' := fun st e => ValidBindState.mono g.le (v st e)
theorem OptStateValid.get_some {h : Array NeedCell} {st : NeedBindState}
    (v : OptStateValid (Option.some st) h) : ValidBindState h st := v st rfl
theorem OptStateValid.nothing {h : Array NeedCell} : OptStateValid Option.none h := fun _ e => by cases e
theorem OptStateValid.of_valid {h : Array NeedCell} {st : NeedBindState} (v : ValidBindState h st) :
    OptStateValid (Option.some st) h := fun _ e => by cases e; exact v
/-- A head's binding is its state's representatives. -/
theorem OptStateValid.map_bound {h : Array NeedCell} {r : Option NeedBindState} (v : OptStateValid r h) :
    OptEnvValid (r.map NeedBindState.bound) h := by
  intro env he
  cases r with
  | none => cases he
  | some st => cases he; exact (v st rfl).1
attribute [vt_lemmas] OptStateValid.get_some OptStateValid.nothing OptStateValid.of_valid OptStateValid.map_bound
  ValidBindState.empty
attribute [vt_fwd] OptStateValid.get_some

set_option hygiene false in
macro_rules | `(tactic| vt_pmono) => `(tactic| (intro _ _ _ g v; exact OptStateValid.mono g v))

/-- NEED-04's data-anchor check demands only the cells it is given. -/
theorem checkAnchor_spec {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {name : Ident} {anchor : CountedResult} {family : Bool} {cells : List Nat}
    (hreq : ∀ h, P h → ValidAddresses h cells) :
    SoundI P (NeedBinder.checkAnchor caps name anchor family cells) (fun _ _ => True) := by
  induction cells generalizing P with
  | nil => exact SoundI.pure _ (fun _ _ => trivial)
  | cons c rest ih =>
    unfold NeedBinder.checkAnchor
    refine SoundI.bind (hc.whole_app (fun h ph => (hreq h ph) c List.mem_cons_self)) (fun _ _ _ g v => CRV.mono g v) ?_
    intro own
    split
    · exact ih (fun h ph b m => (hreq h ph.1) b (List.mem_cons_of_mem _ m))
    · split
      · exact SoundI.pure _ (fun _ _ => trivial)
      · exact SoundI.throw _

attribute [vt_spec] checkAnchor_spec

/-- One name occurrence (NEED-04, group-aware): the state gains a representative and pending
    obligations from `address` only; the channels touch only `address` and the name's valid
    pending cells. -/
theorem bindName_spec {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {name : Ident} {address : Nat} {repeated : List Ident} {bound : NeedBindState} {family : Bool}
    (hreq : ∀ h, P h → address < h.size ∧ ValidBindState h bound) :
    SoundI P (NeedBinder.bindName caps name address repeated bound family) (fun r h => OptStateValid r h) := by
  have mismatch : ∀ {P' : Array NeedCell → Prop} (e : Error),
      SoundI P' (NeedBinder.repeatedMismatch family e : EvalM (Option NeedBindState))
        (fun r h => OptStateValid r h) := by
    intro P' e
    unfold NeedBinder.repeatedMismatch
    split
    · exact SoundI.pure _ (fun _ _ => OptStateValid.nothing)
    · exact SoundI.throw _
  unfold NeedBinder.bindName
  split
  · dsimp only
    refine SoundI.bind (hc.callable_app (fun h ph => (hreq h ph).1)) (fun _ _ _ _ _ => trivial) ?_
    intro identity?
    cases identity? with
    | some identity =>
      dsimp only
      split
      · exact mismatch _
      · have tail : ∀ agreed : Bool, SoundI (fun h => (P h ∧ True) ∧ True)
            (if agreed = true then pure (some (bound.withCallable name address identity))
              else (pure none : EvalM (Option NeedBindState))) (fun r h => OptStateValid r h) := by
          intro agreed
          split
          · exact SoundI.pure _ (fun h ph st he => by
              cases he; exact (hreq h ph.1.1).2.withCallable name (hreq h ph.1.1).1 identity)
          · exact SoundI.pure _ (fun _ _ => OptStateValid.nothing)
        split
        · exact SoundI.bind (checkAnchor_spec hc (fun h ph a m => by
            simp only [List.mem_singleton] at m; subst m; exact (hreq h ph.1).1)) PMono.true tail
        · exact SoundI.bind (SoundI.pure _ (fun _ _ => trivial)) PMono.true tail
    | none =>
      dsimp only
      refine SoundI.bind (hc.whole_app (fun h ph => (hreq h ph.1).1)) (fun _ _ _ g v => CRV.mono g v) ?_
      intro own
      split
      · split
        · exact SoundI.pure _ (fun h ph st he => by cases he; exact (hreq h ph.1.1).2)
        · exact mismatch _
      · refine SoundI.bind (checkAnchor_spec hc (fun h ph => (hreq h ph.1.1).2.groupOf_pending name))
          PMono.true ?_
        intro agreed
        split
        · exact SoundI.pure _ (fun h ph st he => by
            cases he; exact (hreq h ph.1.1.1).2.withAnchor name (hreq h ph.1.1.1).1 own)
        · exact SoundI.pure _ (fun _ _ => OptStateValid.nothing)
  · exact SoundI.pure _ (fun h ph st he => by cases he; exact (hreq h ph).2.withPlain name (hreq h ph).1)

attribute [vt_spec] bindName_spec

theorem sourceAddress_spec {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {source : NeedSource Nat} (hreq : ∀ h, P h → ValidSource h source) :
    SoundI P (NeedBinder.sourceAddress caps.allocate source) (fun a h => a < h.size) := by
  cases source <;> (unfold NeedBinder.sourceAddress; vt_tac)

attribute [vt_spec] sourceAddress_spec

theorem cardinalityGate_spec {P : Array NeedCell → Prop} {patterns : List NeedPattern} {count : Nat}
    {family : Bool} {accepted : EvalM (Option NeedBindState)}
    (ha : SoundI P accepted (fun r h => OptStateValid r h)) :
    SoundI P (NeedBinder.cardinalityGate patterns count family accepted) (fun r h => OptStateValid r h) := by
  unfold NeedBinder.cardinalityGate
  split
  · split
    · exact SoundI.pure _ (fun _ _ => OptStateValid.nothing)
    · exact SoundI.throw _
  · exact ha

attribute [vt_spec] cardinalityGate_spec

theorem ValidSource.mono {h h' : Array NeedCell} (g : HeapExt h h') {s : NeedSource Nat}
    (v : ValidSource h s) : ValidSource h' s := by
  cases s with
  | cell a => exact Nat.lt_of_lt_of_le v g.le
  | collector sl => exact ValidAddresses.mono g.le v
  | missing => trivial

/-- Every source of a level is valid. -/
def SourcesV (h : Array NeedCell) (sources : List (NeedSource Nat)) : Prop :=
  ∀ source ∈ sources, ValidSource h source

theorem SourcesV.mono {h h' : Array NeedCell} (g : HeapExt h h') {s : List (NeedSource Nat)}
    (v : SourcesV h s) : SourcesV h' s := fun x m => ValidSource.mono g (v x m)
theorem SourcesV.headD {h : Array NeedCell} {s : List (NeedSource Nat)} (v : SourcesV h s) :
    ValidSource h (s.headD .missing) := headD_valid v
theorem SourcesV.tail {h : Array NeedCell} {s : List (NeedSource Nat)} (v : SourcesV h s) :
    SourcesV h s.tail := fun x m => v x (List.mem_of_mem_tail m)
theorem SourcesV.level {h : Array NeedCell} {cells : List Nat} (v : ValidAddresses h cells)
    (patterns : List NeedPattern) : SourcesV h (needLevelSources patterns cells) :=
  needLevelSources_valid v patterns
attribute [vt_lemmas] SourcesV.headD SourcesV.tail SourcesV.level

set_option hygiene false in
macro_rules | `(tactic| vt_hmono) => `(tactic| (intro _ _ g v; vsplit_ands; exact ⟨SourcesV.mono g ‹_›, ValidNeedEnv.mono g.le ‹_›⟩))
set_option hygiene false in
macro_rules | `(tactic| vt_hmono) => `(tactic| (intro _ _ g v; vsplit_ands; exact ⟨SourcesV.mono g ‹_›, ValidBindState.mono g.le ‹_›⟩))
set_option hygiene false in
macro_rules | `(tactic| vmono_atom $g) => `(tactic| exact ValidBindState.mono (HeapExt.le $g) ‹_›)
set_option hygiene false in
macro_rules | `(tactic| vmono_atom $g) => `(tactic| exact SourcesV.mono $g ‹_›)

/-- **The binder.** -/
theorem binder_spec (caps : NeedCapabilities EvalM) (hc : CapsSpec caps) (repeated : List Ident)
    (family : Bool) :
    (∀ pattern address bound, SoundI (fun h => address < h.size ∧ ValidBindState h bound)
        (NeedBinder.bindOne caps pattern address repeated bound family) (fun r h => OptStateValid r h)) ∧
    (∀ patterns sources current,
      SoundI (fun h => SourcesV h sources ∧ ValidBindState h current)
        (NeedBinder.bindSources caps patterns sources repeated current family) (fun r h => OptStateValid r h)) := by
  refine NeedBinder.bindOne.mutual_induct
    (motive_1 := fun pattern address bound =>
      SoundI (fun h => address < h.size ∧ ValidBindState h bound)
        (NeedBinder.bindOne caps pattern address repeated bound family) (fun r h => OptStateValid r h))
    (motive_2 := fun patterns sources current =>
      SoundI (fun h => SourcesV h sources ∧ ValidBindState h current)
        (NeedBinder.bindSources caps patterns sources repeated current family) (fun r h => OptStateValid r h))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro address bound name collecting
    simp only [NeedBinder.bindOne]
    exact bindName_spec hc (fun h ph => ph)
  · intro address bound name
    simp only [NeedBinder.bindOne]
    refine SoundI.bind (SoundI.tryCatch (hc.reference_app (fun h ph => ph.1)) (fun _ => SoundI.throw _))
      (fun _ _ _ g v => Nat.lt_of_lt_of_le v g.le) ?_
    intro adapter
    exact bindName_spec hc (fun h ph => ⟨ph.2, ph.1.2⟩)
  · intro address bound literal
    simp only [NeedBinder.bindOne]
    refine SoundI.bind (hc.value_app (fun h ph => ph.1)) (fun _ _ _ g v => CRV.mono g v) ?_
    intro pair
    exact SoundI.pure _ (fun h ph env he => by
      split at he
      · cases he; exact ph.1.2
      · cases he)
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    vt_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    vt_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    vt_tac
  · intro sources current
    simp only [NeedBinder.bindSources]
    vt_tac
  · intro sources current pattern rest ih1 ih2
    simp only [NeedBinder.bindSources]
    vt_tac

theorem bindSources_spec {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {patterns : List NeedPattern} {sources : List (NeedSource Nat)} {repeated : List Ident}
    {current : NeedBindState} {family : Bool} (hreq : ∀ h, P h → SourcesV h sources ∧ ValidBindState h current) :
    SoundI P (NeedBinder.bindSources caps patterns sources repeated current family)
      (fun r h => OptStateValid r h) :=
  SoundI.weaken ((binder_spec caps hc repeated family).2 patterns sources current) hreq
    (fun _ _ g v => ⟨SourcesV.mono g v.1, ValidBindState.mono g.le v.2⟩) (fun _ _ h => h)

attribute [vt_spec] bindSources_spec

/-- **The pattern-level binder.** From valid supplied cells, a valid callee need environment. -/
theorem bindPatterns_spec {P : Array NeedCell → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {patterns : List NeedPattern} {cells : List Nat} {family : Bool}
    (hreq : ∀ h, P h → ValidAddresses h cells) :
    SoundI P (NeedBinder.bindPatterns caps patterns cells family) (fun r h => OptEnvValid r h) := by
  unfold NeedBinder.bindPatterns NeedBinder.bindLevel
  refine SoundI.bind (cardinalityGate_spec (bindSources_spec hc
      (fun h ph => ⟨SourcesV.level (hreq h ph) patterns, ValidBindState.empty⟩)))
    (fun _ _ _ g v => OptStateValid.mono g v) ?_
  intro r
  exact SoundI.pure _ (fun h ph => OptStateValid.map_bound ph.2)

attribute [vt_spec] bindPatterns_spec

/-- The activation contract of a family dispatch: from the valid bindings of the selected
    clause, under the fixed caller requirement `R`. -/
def ActivateSpec {β : Type} (R : Array NeedCell → Prop) (activate : CondBranch → NeedEnv → EvalM β)
    (Q : β → Array NeedCell → Prop) : Prop :=
  ∀ branch bindings, SoundI (fun h => R h ∧ ValidNeedEnv h bindings) (activate branch bindings) Q

theorem ActivateSpec.app {P R : Array NeedCell → Prop} {β : Type} {activate : CondBranch → NeedEnv → EvalM β}
    {Q : β → Array NeedCell → Prop} (ha : ActivateSpec R activate Q) (hR : HMono R) {branch : CondBranch}
    {bindings : NeedEnv} (hreq : ∀ h, P h → R h ∧ ValidNeedEnv h bindings) :
    SoundI P (activate branch bindings) Q :=
  SoundI.weaken (ha branch bindings) hreq (fun _ _ g v => ⟨hR _ _ g v.1, ValidNeedEnv.mono g.le v.2⟩)
    (fun _ _ h => h)

attribute [vt_spec] ActivateSpec.app

theorem chooseBranch_spec {P R : Array NeedCell → Prop} {β : Type} {caps : NeedCapabilities EvalM}
    (hc : CapsSpec caps) {cells : List Nat} {calleeName : String}
    {activate : CondBranch → NeedEnv → EvalM β} {Q : β → Array NeedCell → Prop}
    (ha : ActivateSpec R activate Q) (hR : HMono R) {branches : List CondBranch}
    (hreq : ∀ h, P h → R h ∧ ValidAddresses h cells) :
    SoundI P (NeedBinder.chooseBranch caps cells calleeName activate branches) Q := by
  induction branches generalizing P with
  | nil => unfold NeedBinder.chooseBranch; vt_tac
  | cons b rest ih =>
    unfold NeedBinder.chooseBranch
    refine SoundI.bind (bindPatterns_spec hc (fun h ph => (hreq h ph).2))
      (fun _ _ _ g v => OptEnvValid.mono g v) ?_
    intro r
    cases r with
    | none => exact ih (fun h ph => hreq h ph.1)
    | some bindings =>
      exact ha.app hR (fun h ph => ⟨(hreq h ph.1).1, ph.2 bindings rfl⟩)

attribute [vt_spec] chooseBranch_spec

theorem selectFamily_spec {P R : Array NeedCell → Prop} {β : Type} {caps : NeedCapabilities EvalM}
    (hc : CapsSpec caps) {callee : Algorithm} {cells : List Nat} {calleeName : String}
    {activate : CondBranch → NeedEnv → EvalM β} {Q : β → Array NeedCell → Prop}
    (ha : ActivateSpec R activate Q) (hR : HMono R)
    (hreq : ∀ h, P h → R h ∧ ValidAddresses h cells) :
    SoundI P (NeedBinder.selectFamily caps callee cells calleeName activate) Q := by
  unfold NeedBinder.selectFamily; vt_tac

/-! ## The production binder -/

/-- The binder channels under `Inv`: VALUE returns a valid result, CALLABLE keeps the invariant. -/
structure ChannelsSpec (channels : NeedChannels) : Prop where
  value : DemandSpec channels.value
  callable : ProjectSpec channels.callable

theorem capabilities_spec {channels : NeedChannels} (hc : ChannelsSpec channels) :
    CapsSpec (NeedChannels.capabilities channels) where
  value := hc.value
  callable := hc.callable
  positions := by
    intro a
    obtain ⟨demand, project⟩ := channels
    have hd : DemandSpec demand := hc.value
    show SoundI (fun h => a < h.size) (do
      let (value, count) <- demand a
      match value with
      | .pendingList candidates =>
          pure (Result.listValue (<- LazyList.positions demand none candidates), count)
      | _ => pure (value, count) : EvalM CountedResult) (fun r h => CRV h r)
    vt_tac
  whole := by
    intro a
    obtain ⟨demand, project⟩ := channels
    have hd : DemandSpec demand := hc.value
    show SoundI (fun h => a < h.size) (do
      let (value, count) <- demand a
      pure (<- materializeVia demand value, count) : EvalM CountedResult) (fun r h => CRV h r)
    vt_tac
  allocate := fun _ => allocate_spec (fun _ h => h)
  reference := fun _ => reference_spec

attribute [vt_lemmas] capabilities_spec

/-- **Production binder** (`bindNeedPatterns`) at any channels satisfying `ChannelsSpec`. -/
theorem bindNeedPatterns_spec {P : Array NeedCell → Prop} {channels : NeedChannels}
    (hc : ChannelsSpec channels) {patterns : List NeedPattern} {cells : List Nat} {family : Bool}
    (hreq : ∀ h, P h → ValidAddresses h cells) :
    SoundI P (bindNeedPatterns channels patterns cells family) (fun r h => OptEnvValid r h) :=
  bindPatterns_spec (capabilities_spec hc) hreq

attribute [vt_spec] bindNeedPatterns_spec

/-- **Production clause-family dispatch** (`selectNeedFamilyBranch` with `needActivateBranch`):
    the activated body's context and values are valid. -/
theorem selectNeedFamilyBranch_spec {P : Array NeedCell → Prop} {channels : NeedChannels}
    (hc : ChannelsSpec channels) {callee : Algorithm} {cells : List Nat} {ctx : EvalCtx} {env : ValEnv}
    {calleeName : String} (hreq : ∀ h, P h → ValidAddresses h cells ∧ ValidCtx h ctx ∧ VEV h env) :
    SoundI P (selectNeedFamilyBranch channels callee cells ctx env calleeName)
      (fun r h => ValidCtx h r.2.1 ∧ VEV h r.2.2) := by
  unfold selectNeedFamilyBranch
  refine selectFamily_spec (R := fun h => ValidCtx h ctx ∧ VEV h env) (capabilities_spec hc) ?_
    (hmono_ctx_env ctx env) (fun h ph => ⟨⟨(hreq h ph).2.1, (hreq h ph).2.2⟩, (hreq h ph).1⟩)
  intro branch bindings
  exact needActivateBranch_spec (fun h ph => ⟨ph.1.1, ph.1.2, ph.2⟩)

attribute [vt_spec] selectNeedFamilyBranch_spec

/-- The two total shells (`NeedChannels.shell`) over contract-satisfying callbacks. -/
theorem shell_spec {ev : Nat → Expr → EvalCtx → ValEnv → EvalM CountedResult} {route : NeedPlan.Route}
    {demand : Nat → EvalM CountedResult} {written : Nat → Expr → EvalCtx → EvalM (Option Algorithm)}
    (hev : ∀ a, EvSpec (ev a)) (hr : RouteSpec route) (hd : DemandSpec demand)
    (hw : ∀ a, WrittenSpec (written a)) : ChannelsSpec (NeedChannels.shell ev route demand written) :=
  ⟨fun a => demandStep_spec (hev a) hr hd, fun a => projStep_spec (projSuspended_spec (hw a))⟩

end KatLang.VerdictProvenance
