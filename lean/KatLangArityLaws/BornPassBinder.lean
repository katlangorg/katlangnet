import KatLangArityLaws.BornPassSpecs

open KatLang KatLang.EvaluatorCore
open KatLang.CallPlan (bind_run map_run get_run pure_run modify_run throw_run lift_run evalAttempt_run)

/-!
# Born-cell pass: the binder and the clause-family dispatcher (ledger E-18.11, E-5)

`AddressInvariantBinder.lean` over the combined triple: the ONE inspecting binder (`NeedBinder.bindPatterns`,
production `bindNeedPatterns`) over EVERY written head and every supply, the clause search and the family
dispatcher, for every capability record satisfying `CapsSpec`. A binding is a need environment: it holds cell
addresses and no scope level, so the binder's answer asks no activation bound; the cells the binder allocates are
collectors and Ready cells, born at their push. The activation of a selected clause (`needActivateBranch`)
records the family's activation and answers the selected body wired under it, bounded by the new count.
-/

namespace KatLang.BornPass

open KatLang.HeapInsertionCellsBorn (Reached Grows GMono BSound bnd Bnd shapeBnd)
open KatLang.HeapInsertionProbeSettles (CellsBorn BornSusp BExpr BExprs BAlg BCtx BScope BChain BProps boundLevel)

macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.AddressInvariant.OptEnvValid.mono (KatLang.BornPass.growsHeap $g) ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.AddressInvariant.OptStateValid.mono (KatLang.BornPass.growsHeap $g) ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.AddressInvariant.SourcesV.mono (KatLang.BornPass.growsHeap $g) ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.HeapAddressValidity.ValidBindState.mono (KatLang.BornPass.growsHeap $g) ‹_›)
macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.AddressInvariant.ValidSource.mono (KatLang.BornPass.growsHeap $g) ‹_›)

/-- The binder's capability contract under `Inv`: VALUE returns a valid result, CALLABLE keeps the
    invariant, allocation stores a valid suspension, META returns a valid adapter. -/
structure CapsSpec (caps : NeedCapabilities EvalM) : Prop where
  value : DemandSpec caps.value
  callable : ProjectSpec caps.callable
  -- Lazy collections (issue #204): the list-position read and the whole-value read return valid
  -- results too (a discovered pending list, a materialized value).
  positions : DemandSpec caps.positions
  whole : DemandSpec caps.whole
  allocate : ∀ susp, CSound (fun h => SuspV h susp) (caps.allocate susp) (fun a h => a < h.needs.size)
  reference : ∀ a, CSound (fun h => a < h.needs.size) (caps.reference a) (fun r h => r < h.needs.size)

theorem CapsSpec.value_app {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) : CSound P (caps.value a) (fun r h => CRV h r) :=
  hc.value.app hreq
theorem CapsSpec.callable_app {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) : CSound P (caps.callable a) (fun r h => Bd h r) :=
  hc.callable.app hreq
theorem CapsSpec.positions_app {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) : CSound P (caps.positions a) (fun r h => CRV h r) :=
  hc.positions.app hreq
theorem CapsSpec.whole_app {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) : CSound P (caps.whole a) (fun r h => CRV h r) :=
  hc.whole.app hreq
theorem CapsSpec.structuralRead_app {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {pattern : NeedPattern} {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) :
    CSound P (NeedBinder.structuralRead caps pattern a) (fun r h => CRV h r) := by
  cases pattern <;> first | exact hc.value.app hreq | exact hc.positions.app hreq
theorem CapsSpec.allocate_app {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {susp : NeedSuspension} (hreq : ∀ h, P h → SuspV h susp) :
    CSound P (caps.allocate susp) (fun a h => a < h.needs.size) :=
  CSound.weaken (hc.allocate susp) hreq (by bp_hmono) (fun _ _ h => h)
theorem CapsSpec.reference_app {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) : CSound P (caps.reference a) (fun r h => r < h.needs.size) :=
  CSound.weaken (hc.reference a) hreq (by bp_hmono) (fun _ _ h => h)

attribute [bp_spec] CapsSpec.value_app CapsSpec.callable_app CapsSpec.allocate_app CapsSpec.reference_app
  CapsSpec.positions_app CapsSpec.whole_app CapsSpec.structuralRead_app

/-- NEED-04's data-anchor check demands only the cells it is given. -/
theorem checkAnchor_spec {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {name : Ident} {anchor : CountedResult} {family : Bool} {cells : List Nat}
    (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (NeedBinder.checkAnchor caps name anchor family cells) (fun _ _ => True) := by
  induction cells generalizing P with
  | nil => exact CSound.pure _ (fun _ _ => trivial)
  | cons c rest ih =>
    unfold NeedBinder.checkAnchor
    refine CSound.bind (hc.whole_app (fun h ph => (hreq h ph) c List.mem_cons_self)) (by bp_pmono) ?_
    intro own
    split
    · exact ih (fun h ph b m => (hreq h ph.1) b (List.mem_cons_of_mem _ m))
    · split
      · exact CSound.pure _ (fun _ _ => trivial)
      · exact CSound.throw _

attribute [bp_spec] checkAnchor_spec

/-- One name occurrence (NEED-04, group-aware): the state gains a representative and pending
    obligations from `address` only; the channels touch only `address` and the name's valid
    pending cells. -/
theorem bindName_spec {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {name : Ident} {address : Nat} {repeated : List Ident} {bound : NeedBindState} {family : Bool}
    (hreq : ∀ h, P h → address < h.needs.size ∧ HeapAddressValidity.ValidBindState h.needs bound) :
    CSound P (NeedBinder.bindName caps name address repeated bound family) (fun r h => HeapAddressValidity.OptStateValid r h.needs) := by
  have mismatch : ∀ {P' : EvalState → Prop} (e : Error),
      CSound P' (NeedBinder.repeatedMismatch family e : EvalM (Option NeedBindState))
        (fun r h => HeapAddressValidity.OptStateValid r h.needs) := by
    intro P' e
    unfold NeedBinder.repeatedMismatch
    split
    · exact CSound.pure _ (fun _ _ => AddressInvariant.OptStateValid.nothing)
    · exact CSound.throw _
  unfold NeedBinder.bindName
  split
  · dsimp only
    refine CSound.bind (CSound.true_post (hc.callable_app (fun h ph => (hreq h ph).1))) PMono.true ?_
    intro identity?
    cases identity? with
    | some identity =>
      dsimp only
      split
      · exact mismatch _
      · have tail : ∀ agreed : Bool, CSound (fun h => (P h ∧ True) ∧ True)
            (if agreed = true then pure (some (bound.withCallable name address identity))
              else (pure none : EvalM (Option NeedBindState))) (fun r h => HeapAddressValidity.OptStateValid r h.needs) := by
          intro agreed
          split
          · exact CSound.pure _ (fun h ph st he => by
              cases he; exact (hreq h ph.1.1).2.withCallable name (hreq h ph.1.1).1 identity)
          · exact CSound.pure _ (fun _ _ => AddressInvariant.OptStateValid.nothing)
        split
        · exact CSound.bind (checkAnchor_spec hc (fun h ph a m => by
            simp only [List.mem_singleton] at m; subst m; exact (hreq h ph.1).1)) PMono.true tail
        · exact CSound.bind (CSound.pure _ (fun _ _ => trivial)) PMono.true tail
    | none =>
      dsimp only
      refine CSound.bind (hc.whole_app (fun h ph => (hreq h ph.1).1)) (by bp_pmono) ?_
      intro own
      split
      · split
        · exact CSound.pure _ (fun h ph st he => by cases he; exact (hreq h ph.1.1).2)
        · exact mismatch _
      · refine CSound.bind (checkAnchor_spec hc (fun h ph => (hreq h ph.1.1).2.groupOf_pending name))
          PMono.true ?_
        intro agreed
        split
        · exact CSound.pure _ (fun h ph st he => by
            cases he; exact (hreq h ph.1.1.1).2.withAnchor name (hreq h ph.1.1.1).1 own)
        · exact CSound.pure _ (fun _ _ => AddressInvariant.OptStateValid.nothing)
  · exact CSound.pure _ (fun h ph st he => by cases he; exact (hreq h ph).2.withPlain name (hreq h ph).1)

attribute [bp_spec] bindName_spec

theorem sourceAddress_spec {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {source : NeedSource Nat} (hreq : ∀ h, P h → HeapAddressValidity.ValidSource h.needs source) :
    CSound P (NeedBinder.sourceAddress caps.allocate source) (fun a h => a < h.needs.size) := by
  cases source <;> (unfold NeedBinder.sourceAddress; bp_tac)

attribute [bp_spec] sourceAddress_spec

theorem cardinalityGate_spec {P : EvalState → Prop} {patterns : List NeedPattern} {count : Nat}
    {family : Bool} {accepted : EvalM (Option NeedBindState)}
    (ha : CSound P accepted (fun r h => HeapAddressValidity.OptStateValid r h.needs)) :
    CSound P (NeedBinder.cardinalityGate patterns count family accepted) (fun r h => HeapAddressValidity.OptStateValid r h.needs) := by
  unfold NeedBinder.cardinalityGate
  split
  · split
    · exact CSound.pure _ (fun _ _ => AddressInvariant.OptStateValid.nothing)
    · exact CSound.throw _
  · exact ha

attribute [bp_spec] cardinalityGate_spec

/-- **The binder.** -/
theorem binder_spec (caps : NeedCapabilities EvalM) (hc : CapsSpec caps) (repeated : List Ident)
    (family : Bool) :
    (∀ pattern address bound, CSound (fun h => address < h.needs.size ∧ HeapAddressValidity.ValidBindState h.needs bound)
        (NeedBinder.bindOne caps pattern address repeated bound family) (fun r h => HeapAddressValidity.OptStateValid r h.needs)) ∧
    (∀ patterns sources current,
      CSound (fun h => AddressInvariant.SourcesV h.needs sources ∧ HeapAddressValidity.ValidBindState h.needs current)
        (NeedBinder.bindSources caps patterns sources repeated current family) (fun r h => HeapAddressValidity.OptStateValid r h.needs)) := by
  refine NeedBinder.bindOne.mutual_induct
    (motive_1 := fun pattern address bound =>
      CSound (fun h => address < h.needs.size ∧ HeapAddressValidity.ValidBindState h.needs bound)
        (NeedBinder.bindOne caps pattern address repeated bound family) (fun r h => HeapAddressValidity.OptStateValid r h.needs))
    (motive_2 := fun patterns sources current =>
      CSound (fun h => AddressInvariant.SourcesV h.needs sources ∧ HeapAddressValidity.ValidBindState h.needs current)
        (NeedBinder.bindSources caps patterns sources repeated current family) (fun r h => HeapAddressValidity.OptStateValid r h.needs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro address bound name collecting
    simp only [NeedBinder.bindOne]
    exact bindName_spec hc (fun h ph => ph)
  · intro address bound name
    simp only [NeedBinder.bindOne]
    refine CSound.bind (CSound.tryCatch (hc.reference_app (fun h ph => ph.1)) (fun _ => CSound.throw _))
      (by bp_pmono) ?_
    intro adapter
    exact bindName_spec hc (fun h ph => ⟨ph.2, ph.1.2⟩)
  · intro address bound literal
    simp only [NeedBinder.bindOne]
    refine CSound.bind (hc.value_app (fun h ph => ph.1)) (by bp_pmono) ?_
    intro pair
    exact CSound.pure _ (fun h ph env he => by
      split at he
      · cases he; exact ph.1.2
      · cases he)
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    bp_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    bp_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    bp_tac
  · intro sources current
    simp only [NeedBinder.bindSources]
    bp_tac
  · intro sources current pattern rest ih1 ih2
    simp only [NeedBinder.bindSources]
    bp_tac

theorem bindSources_spec {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {patterns : List NeedPattern} {sources : List (NeedSource Nat)} {repeated : List Ident}
    {current : NeedBindState} {family : Bool} (hreq : ∀ h, P h → AddressInvariant.SourcesV h.needs sources ∧ HeapAddressValidity.ValidBindState h.needs current) :
    CSound P (NeedBinder.bindSources caps patterns sources repeated current family)
      (fun r h => HeapAddressValidity.OptStateValid r h.needs) :=
  CSound.weaken ((binder_spec caps hc repeated family).2 patterns sources current) hreq
    (by bp_hmono) (fun _ _ h => h)

attribute [bp_spec] bindSources_spec

/-- **The pattern-level binder.** From valid supplied cells, a valid callee need environment. -/
theorem bindPatterns_spec {P : EvalState → Prop} {caps : NeedCapabilities EvalM} (hc : CapsSpec caps)
    {patterns : List NeedPattern} {cells : List Nat} {family : Bool}
    (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (NeedBinder.bindPatterns caps patterns cells family) (fun r h => HeapAddressValidity.OptEnvValid r h.needs) := by
  unfold NeedBinder.bindPatterns NeedBinder.bindLevel
  refine CSound.bind (cardinalityGate_spec (bindSources_spec hc
      (fun h ph => ⟨AddressInvariant.SourcesV.level (hreq h ph) patterns, HeapAddressValidity.ValidBindState.empty⟩)))
    (by bp_pmono) ?_
  intro r
  exact CSound.pure _ (fun h ph => AddressInvariant.OptStateValid.map_bound ph.2)

attribute [bp_spec] bindPatterns_spec

/-- The activation contract of a family dispatch: from the valid bindings of the selected
    clause, under the fixed caller requirement `R`. -/
def ActivateSpec {β : Type} (R : EvalState → Prop) (activate : CondBranch → NeedEnv → EvalM β)
    (Q : β → EvalState → Prop) : Prop :=
  ∀ branch bindings, CSound (fun h => R h ∧ ValidNeedEnv h bindings ∧ Bd h branch) (activate branch bindings) Q

theorem ActivateSpec.app {P R : EvalState → Prop} {β : Type} {activate : CondBranch → NeedEnv → EvalM β}
    {Q : β → EvalState → Prop} (ha : ActivateSpec R activate Q) (hR : GMono R) {branch : CondBranch}
    {bindings : NeedEnv} (hreq : ∀ h, P h → R h ∧ ValidNeedEnv h bindings ∧ Bd h branch) :
    CSound P (activate branch bindings) Q :=
  CSound.weaken (ha branch bindings) hreq
    (fun _ _ g v => ⟨hR _ _ g v.1, HeapAddressValidity.ValidNeedEnv.mono g.1 v.2.1, Bnd.mono g.2 _ v.2.2⟩)
    (fun _ _ h => h)

attribute [bp_spec] ActivateSpec.app

theorem chooseBranch_spec {P R : EvalState → Prop} {β : Type} {caps : NeedCapabilities EvalM}
    (hc : CapsSpec caps) {cells : List Nat} {calleeName : String}
    {activate : CondBranch → NeedEnv → EvalM β} {Q : β → EvalState → Prop}
    (ha : ActivateSpec R activate Q) (hR : GMono R) {branches : List CondBranch}
    (hreq : ∀ h, P h → R h ∧ ValidAddresses h cells ∧ Bd h branches) :
    CSound P (NeedBinder.chooseBranch caps cells calleeName activate branches) Q := by
  induction branches generalizing P with
  | nil => unfold NeedBinder.chooseBranch; bp_tac
  | cons b rest ih =>
    unfold NeedBinder.chooseBranch
    refine CSound.bind (bindPatterns_spec hc (fun h ph => (hreq h ph).2.1)) (by bp_pmono) ?_
    intro r
    cases r with
    | none =>
      exact ih (fun h ph => ⟨(hreq h ph.1).1, (hreq h ph.1).2.1,
        fun x hx => (hreq h ph.1).2.2 x (List.mem_cons_of_mem _ hx)⟩)
    | some bindings =>
      exact ha.app hR (fun h ph => ⟨(hreq h ph.1).1, ph.2 bindings rfl, (hreq h ph.1).2.2 b List.mem_cons_self⟩)

attribute [bp_spec] chooseBranch_spec

theorem selectFamily_spec {P R : EvalState → Prop} {β : Type} {caps : NeedCapabilities EvalM}
    (hc : CapsSpec caps) {callee : Algorithm} {cells : List Nat} {calleeName : String}
    {activate : CondBranch → NeedEnv → EvalM β} {Q : β → EvalState → Prop}
    (ha : ActivateSpec R activate Q) (hR : GMono R)
    (hreq : ∀ h, P h → R h ∧ ValidAddresses h cells ∧ Bd h callee) :
    CSound P (NeedBinder.selectFamily caps callee cells calleeName activate) Q := by
  unfold NeedBinder.selectFamily; bp_tac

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
    show CSound (fun h => a < h.needs.size) (do
      let (value, count) <- demand a
      match value with
      | .pendingList candidates =>
          pure (Result.listValue (<- LazyList.positions demand none candidates), count)
      | _ => pure (value, count) : EvalM CountedResult) (fun r h => CRV h r)
    bp_tac
  whole := by
    intro a
    obtain ⟨demand, project⟩ := channels
    have hd : DemandSpec demand := hc.value
    show CSound (fun h => a < h.needs.size) (do
      let (value, count) <- demand a
      pure (<- materializeVia demand value, count) : EvalM CountedResult) (fun r h => CRV h r)
    bp_tac
  allocate := fun _ => allocate_spec (fun _ h => h)
  reference := fun _ => reference_spec

/-- **Production binder** (`bindNeedPatterns`) at any channels satisfying `ChannelsSpec`. -/
theorem bindNeedPatterns_spec {P : EvalState → Prop} {channels : NeedChannels}
    (hc : ChannelsSpec channels) {patterns : List NeedPattern} {cells : List Nat} {family : Bool}
    (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (bindNeedPatterns channels patterns cells family) (fun r h => HeapAddressValidity.OptEnvValid r h.needs) :=
  bindPatterns_spec (capabilities_spec hc) hreq

attribute [bp_spec] bindNeedPatterns_spec

/-- **Production clause-family dispatch** (`selectNeedFamilyBranch` with `needActivateBranch`):
    the activated body's context and values are valid. -/
theorem selectNeedFamilyBranch_spec {P : EvalState → Prop} {channels : NeedChannels}
    (hc : ChannelsSpec channels) {callee : Algorithm} {cells : List Nat} {ctx : EvalCtx} {env : ValEnv}
    {calleeName : String} (hreq : ∀ h, P h → ValidAddresses h cells ∧ ValidCtx h ctx ∧ VEV h env ∧ Bd h callee) :
    CSound P (selectNeedFamilyBranch channels callee cells ctx env calleeName)
      (fun r h => Bd h r.1 ∧ ValidCtx h r.2.1 ∧ VEV h r.2.2) := by
  unfold selectNeedFamilyBranch
  refine selectFamily_spec (R := fun h => ValidCtx h ctx ∧ VEV h env ∧ Bd h callee) (capabilities_spec hc) ?_
    (by bp_hmono) (fun h ph => ⟨⟨(hreq h ph).2.1, (hreq h ph).2.2.1, (hreq h ph).2.2.2⟩, (hreq h ph).1,
      (hreq h ph).2.2.2⟩)
  intro branch bindings
  exact needActivateBranch_spec (fun h ph => ⟨ph.1.1, ph.1.2.1, ph.2.1, ph.1.2.2, ph.2.2⟩)

attribute [bp_spec] selectNeedFamilyBranch_spec

/-- The two total shells (`NeedChannels.shell`) over contract-satisfying callbacks. -/
theorem shell_spec {ev : Nat → Expr → EvalCtx → ValEnv → EvalM CountedResult} {route : NeedPlan.Route}
    {demand : Nat → EvalM CountedResult} {written : Nat → Expr → EvalCtx → EvalM (Option Algorithm)}
    (hev : ∀ a, EvSpec (ev a)) (hr : RouteSpec route) (hd : DemandSpec demand)
    (hw : ∀ a, WrittenSpec (written a)) : ChannelsSpec (NeedChannels.shell ev route demand written) :=
  ⟨fun a => demandStep_spec (hev a) hr hd, fun a => projStep_spec (projSuspended_spec (hw a))⟩


end KatLang.BornPass
