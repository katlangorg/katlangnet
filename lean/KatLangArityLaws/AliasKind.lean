import KatLangArityLaws.AliasPreparedEntry
import KatLangArityLaws.BornPassProduction
import KatLangArityLaws.MemberStability

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.AdmittedSet
open KatLang.AliasPreparation KatLang.HeapInsertionCellsBorn KatLang.HeapInsertionProbeSettles
open KatLang.MemberStability KatLang.OwnerContextStability KatLang.InnerPropertyLifetime

/-!
# E-20. The kind read by a value view

Use the heap birth proof with the *one* set of written alias declarations of the identified
program throughout a run. Rewiring preserves a declaration and its reference flag. The
restriction applies to suspended computations and returned identities as well as arguments.
No relation between an alias's different scope keys or activation chains is needed for kind.
-/

namespace KatLang.RuntimeAliasLaws

abbrev preparedContract (e : Expr) := @bornContract (domain e)

/-- The production operation keeps the contract even on an error. On noncompletion
    production returns its entry state. No claim concerns intermediate fuel cutoffs. -/
theorem prepared_production (e : Expr) : (preparedContract e).Rec evalUnbounded := by
  intro c s hp
  by_cases hc : ProductionCompletes (evalUnbounded c) s
  · obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
    rw [← hr]
    exact ((preparedContract e).history_entries (@BornPass.bornContract_body (domain e))
      (fun c s _ => ⟨outsideInv, @bornContract_refuses (domain e) c s⟩)
      (fun _ _ h => ⟨h.1, Grows.refl _, fun _ h => by cases h⟩) m c s hp).2 hm
  · rw [production_incomplete_state c s hc]
    exact ⟨hp.1, Grows.refl _, fun _ h => by cases h⟩

/-- Public preparation with the actual root row gate, including refusals. Every nested
    request in the history at any fuel has the same domain as the first request. -/
theorem public_prepared_entries (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    AdmittedReceived program ∧ ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ entry ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        (preparedContract program).Pre entry.call entry.state := by
  by_cases admitted : AdmittedReceived program
  · rcases prepared_entry program rows with ⟨err, he⟩ | ⟨root, k, ⟨hp, hb⟩, _, he⟩
    · exact .inl ⟨err, fun rec => he rec _⟩
    · exact .inr ⟨admitted, root, k, fun rec => he rec _, fun n =>
        @history_reached (domain program) (@BornPass.bornContract_body (domain program)) n root EvalState.empty
          ⟨@reached_empty (domain program), hp _, hb _⟩⟩
  cases h : ValidationFrame.admitReceived program with
  | ok x => cases x; exact absurd ((admitReceived_ok_iff_admitted _).mp h) admitted
  | error v =>
    exact .inl ⟨v.toError, fun rec => by rw [ValidationFrame.runResultWith_split_pure, h]⟩

/-- At the public exit the wrapper keeps the last state, also on an error. -/
theorem public_prepared_exit (e : Expr) (rows : RootRowInputs) :
    @Reached (domain e) ((PublicRunBridge.runResultWith evalUnbounded e rows).runState EvalState.empty).2 := by
  rcases prepared_entry e rows with ⟨_, he⟩ | ⟨root, k, ⟨hp, hb⟩, hk, he⟩
  · rw [he]; exact @reached_empty (domain e)
  · have post := prepared_production e root EvalState.empty
      ⟨@reached_empty (domain e), hp _, hb _⟩
    rw [he, EvalM.bind_runState]
    cases hr : (evalUnbounded root).runState EvalState.empty with
    | mk r t =>
      rw [hr] at post
      cases r with
      | ok x => rw [hk]; exact post.1
      | _ => exact post.1

variable {e : Expr} {id : Option PropertyIdentity} {r : Bool} {s u v t : EvalState}
    {p : Option ScopeCtx} {op : List Expr} {pr : List PropDef} {target : Expr} {ctx : EvalCtx}
    {addr : Nat}

/-- All earlier records, including ones under other owners or binding contexts. In
    particular unrelated declarations may be interleaved in any order. -/
theorem prepared_kind (he : AdmittedReceived e) (hw : Written e id r) (hs : @Reached (domain e) s) :
    KindAgrees (.alias p op pr target id r) s.aliasCells := by
  intro row hm hd
  have other : Written e row.1.declaration (!row.1.carrier) := @Reached.aliases (domain e) s hs row hm
  change row.1.declaration = id at hd
  rw [hd] at other
  change row.1.carrier = !r
  rw [hw.unique other he, Bool.not_not]

/-- Every stored key has an assigned declaration and agrees with *all* its siblings.
    This formulation does not require the queried alias as input. -/
theorem records_agree (he : AdmittedReceived e) (hs : @Reached (domain e) s) :
    ∀ x ∈ s.aliasCells, x.1.declaration ≠ none ∧
      ∀ y ∈ s.aliasCells, y.1.declaration = x.1.declaration → y.1.carrier = x.1.carrier := by
  intro x hx
  have hw : Written e x.1.declaration (!x.1.carrier) := @Reached.aliases (domain e) s hs x hx
  constructor
  · rcases hw.assigned he with ⟨_,_,hd⟩ | ⟨_,hd,_⟩ <;> simp [hd]
  · intro y hy hd
    have hw' : Written e y.1.declaration (!y.1.carrier) := @Reached.aliases (domain e) s hs y hy
    rw [hd] at hw'
    simpa using hw'.unique hw he

/-- Every public exit, including a refused input or a later ordinary error. -/
theorem public_records_agree (program : Expr) (rows : RootRowInputs) :
    let cells := ((runResultM program rows).runState EvalState.empty).2.aliasCells
    ∀ x ∈ cells, x.1.declaration ≠ none ∧
      ∀ y ∈ cells, y.1.declaration = x.1.declaration → y.1.carrier = x.1.carrier := by
  by_cases admitted : AdmittedReceived program
  · rw [PublicRunBridge.runResultM_is_production]
    exact records_agree admitted (public_prepared_exit program rows)
  · obtain ⟨_, refused, _⟩ := public_refused_received program rows EvalState.empty admitted
    rw [refused]
    exact fun _ h => nomatch h

private theorem first_record {bit : Bool} {cells : List (AliasBindingCellKey × Nat)}
    (h : recordedCarrier? id cells = some bit) :
    ∃ (k : AliasBindingCellKey) (a : Nat),
      k.declaration = id ∧ k.carrier = bit ∧ lookupAliasCell k cells = some a := by
  induction cells with
  | nil => cases h
  | cons row rest ih =>
    obtain ⟨k, a⟩ := row
    rw [recordedCarrier?] at h
    split at h
    · exact ⟨k, a, by assumption, Option.some.inj h, by simp [lookupAliasCell]⟩
    · rename_i ne
      obtain ⟨k', a', hd, hb, hl⟩ := ih h
      have diff : k' ≠ k := fun he => ne (he ▸ hd)
      exact ⟨k', a', hd, hb, by simpa [lookupAliasCell, diff] using hl⟩

private theorem row_present {key : AliasBindingCellKey} {cells : List (AliasBindingCellKey × Nat)}
    (h : lookupAliasCell key cells = some addr) : (key, addr) ∈ cells := by
  induction cells with
  | nil => cases h
  | cons row rest ih =>
    obtain ⟨k, a⟩ := row
    rw [lookupAliasCell] at h
    split at h
    · cases h; subst k; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Every production request preserves a successful first match, even on an error.
    Navigation keeps the old full key. A newer first match can have a different
    scope or reader, but both records must agree in the exit table. -/
theorem production_preserves_kind {c : EvalCall} {bit : Bool} (he : AdmittedReceived e)
    (hp : (preparedContract e).Pre c s) (h : recordedCarrier? id s.aliasCells = some bit) :
    recordedCarrier? id ((evalUnbounded c).runState s).2.aliasCells = some bit := by
  obtain ⟨key, addr, hd, hb, hl⟩ := first_record h
  have ht := (prepared_production e c s hp).1
  have hm := row_present ((production_navExt c s).aliasCell hl)
  have agree := (records_agree he ht _ hm).2
  have go : ∀ cells : List (AliasBindingCellKey × Nat), (key, addr) ∈ cells →
      (∀ y ∈ cells, y.1.declaration = key.declaration → y.1.carrier = key.carrier) →
      recordedCarrier? id cells = some bit := by
    intro cells
    induction cells with
    | nil => intro m; cases m
    | cons row rest ih =>
      obtain ⟨k, a⟩ := row
      intro m ha
      rw [recordedCarrier?]
      split
      · rename_i eq
        exact congrArg some ((ha _ List.mem_cons_self (eq.trans hd.symm)).trans hb)
      · rename_i ne
        rcases List.mem_cons.mp m with eq | m
        · cases eq; exact absurd hd ne
        · exact ih m (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact go _ hm agree

/-- E-20 at the binding operation. A prepared alias may have a rewired parent. A
    parameter uses its own cell, so this statement concerns non-parameter rows. -/
theorem prepared_valueView_reads_the_binding_cell (he : AdmittedReceived e) (hw : Written e id r)
    (hs : @Reached (domain e) s) (hnp : ∀ n, target ≠ .param n)
    (hv : OwnerSearchValid p s) (hi : InvocationSearchValid p s)
    (h : (aliasBindingCell (.alias p op pr target id r) target ctx).runState s = (.ok addr, t)) :
    (valueViewCell? (Algorithm.alias p op pr target id r).aliasPropertyView ctx).runState t
      = (.ok (some addr), t) :=
  valueView_reads_the_binding_cell p op pr target id r ctx s t addr hnp hv hi (prepared_kind he hw hs) h

/-- The recorded address survives an intervening navigation extension. The two
    searches are required at the binding use, before any new activation. -/
theorem later_lookup (hnp : ∀ n, target ≠ .param n)
    (hv : OwnerSearchValid p s) (hi : InvocationSearchValid p s)
    (h : (aliasBindingCell (.alias p op pr target id r) target ctx).runState s = (.ok addr, u))
    (ext : NavExt u t) :
    lookupAliasCell (aliasBindingCellKey (.alias p op pr target id r) ctx t) t.aliasCells = some addr := by
  let a := Algorithm.alias p op pr target id r
  have ha := aliasBindingCell_run_extends a target ctx s u addr hnp h
  rw [aliasBindingCellKey_stable a ctx (ha.trans ext.memo.activations) hv hi]
  apply ext.aliasCell
  cases hl : lookupAliasCell (aliasBindingCellKey a ctx s) s.aliasCells with
  | some old =>
    rw [aliasBindingCell_recorded a target ctx s old hnp hl] at h
    cases h
    exact hl
  | none =>
    obtain ⟨_, _, _, _, _, _, hrun⟩ := aliasBindingCell_establishes a target ctx s hnp hl
    rw [hrun] at h
    cases h
    simp [lookupAliasCell]

/-- A later zero-supply read, after any number of intervening production calls.
    Navigation alone keeps a full key's address. Reachability in the same program
    ensures a newer key of this declaration cannot change the first-match bit. -/
theorem prepared_zero_supply (he : AdmittedReceived e) (hw : Written e id r)
    (ht : @Reached (domain e) t) (hnp : ∀ n, target ≠ .param n)
    (hv : OwnerSearchValid p s) (hi : InvocationSearchValid p s)
    (h : (aliasBindingCell (.alias p op pr target id r) target ctx).runState s = (.ok addr, u))
    (ext : NavExt u t) (rec : EvalRec) (env : ValEnv) :
    (EvalBody.evalNeedUserSupplyOutput rec
      (Algorithm.alias p op pr target id r).aliasPropertyView [] ctx env).runState t =
    (rec.demandNeedRecursive addr).runState { t with nextBindingContext := t.nextBindingContext + 1 } :=
  valueView_zero_supply rec p op pr target id r ctx env t addr (prepared_kind he hw ht)
    (later_lookup hnp hv hi h ext)

variable {follow project : Bool} {visited : List AliasChaseKey} {last : Option (Algorithm × PropDef)}

/-- The chase obtains its subject from the original declarations, including on a
    recursive call with a new subject. This covers both flags and both chase modes. -/
theorem chase_written
    (hp : (preparedContract e).Pre
      (.resolveAliasChase follow project (.alias p op pr target id r) ctx visited last) s) :
    Written e id r := hp.2.2.1.2.2.2.2

/-- Even if the chase started at another declaration and followed several static or
    projected identities, an alias returned as a value view has its original kind.
    Any recorded full key for this alias can therefore be read in the exit state. -/
theorem chase_returned_view {start : Algorithm} (he : AdmittedReceived e)
    (hp : (preparedContract e).Pre (.resolveAliasChase follow project start ctx visited last) s)
    (hr : (resolveAliasChase follow project start ctx visited last).runState s =
      (.ok (.valueView (.alias p op pr target id r)), t)) :
    let a := Algorithm.alias p op pr target id r
    Written e id r ∧ KindAgrees a t.aliasCells ∧
      ∀ reader address, lookupAliasCell (aliasBindingCellKey a reader t) t.aliasCells = some address →
        (valueViewCell? a.aliasPropertyView reader).runState t = (.ok (some address), t) := by
  intro a
  have post := prepared_production e _ _ hp
  unfold resolveAliasChase at hr
  rw [hr] at post
  have bound : @BAlg (domain e) t.lexicalActivations.size a := (post.2.2 (.valueView a) rfl).2
  have hw : Written e id r := bound.2.2.2.2
  have hk : KindAgrees a t.aliasCells := prepared_kind he hw post.1
  exact ⟨hw, hk, fun reader address => valueViewCell_reads_only p op pr target id r reader t address hk⟩

/-- At the actual binding lookup after the route decision (which can itself make
    recursive calls), the earlier records agree. The writer preserves the domain
    for *every* outcome, including a refused parameter supply. -/
theorem chase_binding (he : AdmittedReceived e)
    (hp : (preparedContract e).Pre
      (.resolveAliasChase follow project (.alias p op pr target id r) ctx visited last) s) :
    let a := Algorithm.alias p op pr target id r
    let route := aliasStepIsRuntime a target ctx (aliasStructureContext follow (aliasChaseKey a) visited)
    let before := (route.runState s).2
    @Reached (domain e) before ∧ KindAgrees a before.aliasCells ∧
      @Reached (domain e) ((aliasBindingCell a target ctx).runState before).2 := by
  intro a route before
  let c := EvalCall.resolveAliasChase follow project a ctx visited last
  have post := prepared_production e
    (.aliasStepIsRuntime a target ctx (aliasStructureContext follow (aliasChaseKey a) visited)) s
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.1.2.2.2.1, hp.2.2.2.1, fun _ _ => trivial⟩
  have hb : @Reached (domain e) before := post.1
  have hpre := @gmono_pre (domain e) c s before post.2.1 hp.2
  have hw := chase_written hp
  refine ⟨hb, prepared_kind he hw hb, ?_⟩
  have ha := @aliasBindingCell_allowed (domain e) (fun st => st = before) a target ctx
    (by rintro _ rfl; exact ⟨hpre.1, hpre.2.1, hpre.2.1.2.2.2.1, hpre.2.2.1⟩)
    (fun _ _ => by
      change Written e id (!(!r))
      rw [Bool.not_not]
      exact hw)
  exact (ha before hb rfl).1

/-- At every reached projecting chase, if the route selects the binding step,
    its earlier records agree and the view reads the address of a successful
    non-parameter use. The search premises concern the state *after* routing.
    No admission, declaration, table or request invariant is an input. -/
theorem public_chase_lookup (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ entry ∈ (history (fun _ _ => false) n root EvalState.empty).entries,
        ∀ follow p op pr target id r ctx visited last u,
          let a := Algorithm.alias p op pr target id r
          entry.call = .resolveAliasChase follow true a ctx visited last →
          (!follow && !r) = false → visited.contains (aliasChaseKey a) = false →
          (aliasStepIsRuntime a target ctx (aliasStructureContext follow (aliasChaseKey a) visited)).runState
            entry.state = (.ok true, u) →
          KindAgrees a u.aliasCells ∧
            ∀ addr v, (∀ name, target ≠ .param name) → OwnerSearchValid p u → InvocationSearchValid p u →
              (aliasBindingCell a target ctx).runState u = (.ok addr, v) →
              (valueViewCell? a.aliasPropertyView ctx).runState v = (.ok (some addr), v) := by
  rcases public_prepared_entries program rows with h | ⟨he, root, k, run, entries⟩
  · exact .inl h
  refine .inr ⟨root, k, run, ?_⟩
  intro n entry hm follow p op pr target id r ctx visited last u a call _ _ route
  have hp := entries n entry hm
  rw [call] at hp
  have step := chase_binding he hp
  dsimp only at step
  rw [route] at step
  exact ⟨step.2.1, fun _ _ hnp hv hi cell =>
    prepared_valueView_reads_the_binding_cell he (chase_written hp) step.1 hnp hv hi cell⟩

/-- A projecting runtime step that supplied no callable. The real chase returns a
    value view. Its original key is still present after projection, even if projection
    ran nested chases and recorded a different binding of the same declaration.
    Both searches are required at the binding lookup, after the route decision. -/
theorem chase_valueView (he : AdmittedReceived e)
    (hp : (preparedContract e).Pre
      (.resolveAliasChase follow true (.alias p op pr target id r) ctx visited last) s)
    (hfollow : (!follow && !r) = false)
    (hfresh : visited.contains (aliasChaseKey (.alias p op pr target id r)) = false)
    (hrt : (aliasStepIsRuntime (.alias p op pr target id r) target ctx
      (aliasStructureContext follow (aliasChaseKey (.alias p op pr target id r)) visited)).runState s = (.ok true, u))
    (hnp : ∀ n, target ≠ .param n) (hv : OwnerSearchValid p u) (hi : InvocationSearchValid p u)
    (hcell : (aliasBindingCell (.alias p op pr target id r) target ctx).runState u = (.ok addr, v))
    (hnone : (projectNeedCallable addr).runState v = (.ok none, t)) :
    let a := Algorithm.alias p op pr target id r
    (resolveAliasChase follow true a ctx visited last).runState s = (.ok (.valueView a), t) ∧
    (valueViewCell? a.aliasPropertyView ctx).runState t = (.ok (some addr), t) ∧
    ∀ env, (EvalBody.evalNeedUserSupplyOutput evalUnbounded a.aliasPropertyView [] ctx env).runState t =
      (EvalRec.demandNeedRecursive evalUnbounded addr).runState { t with nextBindingContext := t.nextBindingContext + 1 } := by
  intro a
  have hb := chase_binding he hp
  dsimp only at hb
  rw [hrt] at hb
  have hafter : @Reached (domain e) ((aliasBindingCell a target ctx).runState u).2 := hb.2.2
  rw [hcell] at hafter
  have hproj := prepared_production e (.projectNeedCallable addr) v ⟨hafter, trivial, trivial⟩
  have ext := production_navExt (.projectNeedCallable addr) v
  unfold projectNeedCallable at hnone
  rw [hnone] at hproj ext
  have hw := chase_written hp
  refine ⟨?_, valueViewCell_reads_only p op pr target id r ctx t addr (prepared_kind he hw hproj.1)
    (later_lookup hnp hv hi hcell ext), prepared_zero_supply he hw hproj.1 hnp hv hi hcell ext evalUnbounded⟩
  have hr : (EvalRec.aliasStepIsRuntime evalUnbounded a target ctx
      (aliasStructureContext follow (aliasChaseKey a) visited)).runState s = (.ok true, u) := hrt
  have hstep := runtimeAliasStep_absence_is_terminal (EvalRec.projectNeedCallable evalUnbounded) a target ctx
    u v t addr hcell hnone
  let c := EvalCall.resolveAliasChase follow true a ctx visited last
  have hbody : (evalStep evalUnbounded c).runState s = (.ok (.valueView a), t) := by
    change (EvalBody.resolveAliasChase evalUnbounded follow true (.alias p op pr target id r) ctx visited last).runState s = _
    unfold a at hr hstep
    simp only [EvalBody.resolveAliasChase, hfollow, Bool.false_eq_true, ite_false, hfresh, EvalM.bind_runState,
      hr, ite_true, Bool.not_true, hstep]
    rfl
  exact (production_folds c s (by unfold ProductionCompletes; rw [hbody]; simp)).trans hbody

/-- Negative control outside public reachability. A forged carrier shadows the
    reference's declaration while the reference's full key still finds address 1.
    The view follows the wrong bit and reads address 2. -/
theorem forged_conflict (ctx : EvalCtx) :
    let a := Algorithm.alias none [] [] (.num 0) (some (.shared 1)) true
    let b := Algorithm.alias none [] [] (.num 0) (some (.shared 1)) false
    let cells := [(aliasBindingCellKey b ctx EvalState.empty, 2), (aliasBindingCellKey a ctx EvalState.empty, 1)]
    let bad := { EvalState.empty with aliasCells := cells }
    ¬ KindAgrees a cells ∧ lookupAliasCell (aliasBindingCellKey a ctx bad) cells = some 1 ∧
      recordedCarrier? a.declarationId cells = some true ∧
      (valueViewCell? a.aliasPropertyView ctx).runState bad = (.ok (some 2), bad) := by
  intro a b cells bad
  have diff : aliasBindingCellKey a ctx EvalState.empty ≠ aliasBindingCellKey b ctx EvalState.empty :=
    fun h => Bool.noConfusion (show false = true from congrArg AliasBindingCellKey.carrier h)
  have hc : recordedCarrier? a.declarationId cells = some true := by
    rw [show cells = _ :: _ from rfl, recordedCarrier?, ite_eq_left
      (show (aliasBindingCellKey b ctx EvalState.empty).declaration = a.declarationId from rfl)]
    rfl
  refine ⟨fun h => Bool.noConfusion (show true = false from h _ List.mem_cons_self rfl), ?_, hc, ?_⟩
  · rw [aliasBindingCellKey_activations a ctx (s := bad) (t := EvalState.empty) rfl]
    simp [cells, lookupAliasCell, diff]
  · change recordedCarrier? (some (.shared 1)) bad.aliasCells = some true at hc
    simp only [a, Algorithm.aliasPropertyView, valueViewCell?, EvalM.bind_runState, CallPlan.get_run, hc,
      Option.bind_some, Bool.not_true]
    have hl : lookupAliasCell (aliasBindingCellKey b ctx bad) bad.aliasCells = some 2 := by
      rw [aliasBindingCellKey_activations b ctx (s := bad) (t := EvalState.empty) rfl]
      change lookupAliasCell _ cells = _
      simp [cells, lookupAliasCell]
    unfold b at hl
    rw [hl]
    rfl

/-- info: 'KatLang.RuntimeAliasLaws.public_prepared_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_prepared_entries

/-- info: 'KatLang.RuntimeAliasLaws.public_records_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_records_agree

/-- info: 'KatLang.RuntimeAliasLaws.public_chase_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_chase_lookup

/-- info: 'KatLang.RuntimeAliasLaws.production_preserves_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms production_preserves_kind

/-- info: 'KatLang.RuntimeAliasLaws.prepared_valueView_reads_the_binding_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_valueView_reads_the_binding_cell

/-- info: 'KatLang.RuntimeAliasLaws.chase_returned_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chase_returned_view

/-- info: 'KatLang.RuntimeAliasLaws.chase_valueView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chase_valueView

end KatLang.RuntimeAliasLaws
