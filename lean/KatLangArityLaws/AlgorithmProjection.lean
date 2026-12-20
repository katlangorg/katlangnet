import KatLangArityLaws.CallReference

open KatLang KatLang.CallPlan

/-! R7 checkpoint: the recursive evaluator control is the total `EvalBody`/`evalFuel` core, and the
installations this header lists are body equations of it, for every evaluator answer
(`KatLangArityLaws/EvaluatorInstallation.lean` § 2, § 3 and § 6);
`EvaluatorCore.production_unfolds` connects completed production operations to those bodies. This
does not prove reachable link-address validity, completed CALLABLE stability or end-to-end
projection refinement. The local theorems below retain their stated premises.

FG-M1 (2026-10-23): completed CALLABLE stability and recorded-link preservation across intervening
production evaluation are now proved in `EvaluatorMemoLinks.lean` (`production_keeps_memo_links`,
`production_callable_reread`, `production_callee_reread`, `production_receiver_reread`): a
completed CALLABLE outcome, a recorded `callee` and a recorded `receiver` present at an operation's
ENTRY survive every production operation, so the local reread laws below (`calleeCell_recorded`,
`receiverCell_recorded`, `NeedControl.Projection.projected_sticky`) apply after it. That is
entry-state preservation of the stored numbers and outcomes only: it proves neither that a recorded
address is valid (FG-H1), nor any in-flight first-writer law for a record first made inside an
establishing operation's own callback, nor end-to-end projection refinement. -/

/-!
# META-S3-1: the callable projection of a call reference, `R.Algorithm` (October 2026)

`R.Algorithm` denotes the captured invocation's CALLEE as a callable, independently of the
invocation's original argument supply (CR-13..CR-16). The authoritative definitions are in
`lean/KatLang.lean`:

* `NeedPlan.calleeCell` — every plan's ONE canonical callee cell (CR-13), recorded in
  `NeedCell.callee`;
* `NeedLink.receiverCell` — a supplied `X.Algorithm` link's ONE receiver cell (CR-15), recorded in
  `NeedCell.receiver`;
* `NeedPlan.supplyCallee` / `NeedLink.supplyReceiver` — the suppliers of those two cells. Since the
  E-18 receiver-read correction (November 11 2026; META-S3-4 D-3) the callee link of a PLANNED
  `.Algorithm` invocation has role `NeedInvocationRole.link`, and its receiver cell — for a
  non-parameter receiver — is ONE cell of role `NeedInvocationRole.receiver` over the link's own edge
  (since December 2 2026 both cells are born with their role, `allocateNeedAs`; the retired
  allocate-then-mark suppliers are EQUAL to them, `legacySupplyCallee_eq`, `legacySupplyReceiver_eq`),
  whose VALUE is the ordinary invocation receiver read (§ D-3 below; the read itself is
  `PlanRouteBridge.receiver_cell_reads_invocation_receiver`). A supplied link, and every link over a
  parameter receiver, keeps the pre-correction law (`receiverCell_establishes_ordinary`);
* `NeedLink.decodeCallee` / `NeedLink.value` / `NeedLink.callable` — the link's two channels, both
  through the one receiver and the one callee cell;
* `projectParameterWith` — the TYPED parameter projection of L2 (a failure is never absence).

The evaluator core installs them: `linkValue` = `NeedLink.value demandNeedRecursive`,
`linkCallable` = `NeedLink.callable demandNeedRecursive projectNeedCallable`,
`projectParameterCallable` = `projectParameterWith projectNeedCallable` (read by `resolveAlg`'s
`.param` arm, `resolveDotReceiver?`'s and `projectNeedStructuralMember`'s parameter heads), the
`"Algorithm"` arms of `evalDotCallCounted` (`algorithmOfValue`), the link arm of
`evalCallCountedExpr` (`algorithmCalleeOf`), and `evalSuppliedAt` / `projectNeedWrittenAt`, the
address-indexed VALUE and CALLABLE of a supplied cell. Each installation is a THEOREM
(`KatLangArityLaws/EvaluatorInstallation.lean`: `linkValue_installs`, `linkCallable_installs`,
`parameter_projection_installs`, `resolve_parameter`, `dot_receiver_parameter_head`,
`structural_member_parameter_head`, `dot_algorithm_arm`, `algorithm_intrinsic_installs`,
`written_call_installs`, `supplied_link`, `written_projection_of_link`);
`AlgorithmProjectionGuards.lean` runs whole programs through them.

Proved here, over the total definitions:

* L3 / CR-13 — the callee cell is CANONICAL (`calleeCell_canonical`: a second observation returns
  the recorded cell and changes nothing), its establishment AFTER ROUTE ESTABLISHMENT is INERT
  (`calleeCell_inert`: every existing cell keeps its suspension, VALUE state, CALLABLE state and
  plan supply; META-S3-4: establishing the ROUTE itself runs the route classifier, which may demand
  a runtime-projection receiver — `calleeCell_route_first` — and is not claimed inert), and a
  PARAMETER callee is that parameter's own cell, allocating
  nothing (`calleeCell_parameter_transport`, P6);
* CR-15 — the link's receiver cell is canonical and inert likewise (`receiverCell_canonical`,
  `receiverCell_inert`);
* P5 — both channels reach the callee cell through `decodeCallee` (`link_value_is_callee_value`,
  `link_callable_is_callee_callable`), and once the receiver is decoded every later decode — by
  either channel — reads the same callee cell without any receiver computation
  (`decoded_link_reuses_receiver`);
* P7 — the link's CALLABLE depends on VALUE demand ONLY at its receiver cell
  (`callable_value_only_at_receiver`): never at the link's own address, never at the callee cell;
* L2 — the typed parameter projection propagates a projection failure with its error and keeps
  successful absence as absence (`parameter_projection_failure_propagates`,
  `parameter_projection_absence`, `parameter_projection_identity`, `parameter_without_cell`).

That the evaluator's arms call these definitions is the installation above. That an invocation with
arguments is a FRESH ordinary call over the NEW supply (P8) is the intrinsic's body
(`EvaluatorInstallation.algorithm_intrinsic_installs`: `evalResolvedCallCounted` of the captured
callee with exactly the written arguments), which reaches the ordinary dispatch
(`resolved_call_forms_supply`).

NOT claimed here: the outcome of a whole program through these arms (guards); that no result
construction exports CALLABLE (P9: META-S3-1 added no constructor to `Result` — a statement about
the text of a definition, which is no theorem's subject — and guards); C# concurrency, the CALLABLE single flight, asynchronous
resolution, cancellation, run ownership and resource terminality (C#-only, `NeedCell`,
`Evaluator.ResolveAsync`, `CheckCallReferenceOwnership`).
-/

namespace KatLang.AlgorithmProjectionLaws

/-- The fields establishment never touches: everything except the two META-S3-1 memo records. -/
structure CoreKept (c d : NeedCell) : Prop where
  suspension : d.suspension = c.suspension
  state : d.state = c.state
  callable : d.callable = c.callable
  plan : d.plan = c.plan

theorem CoreKept.refl (c : NeedCell) : CoreKept c c := ⟨rfl, rfl, rfl, rfl⟩

theorem CoreKept.trans {c d e : NeedCell} (h1 : CoreKept c d) (h2 : CoreKept d e) : CoreKept c e :=
  ⟨h2.suspension.trans h1.suspension, h2.state.trans h1.state, h2.callable.trans h1.callable,
    h2.plan.trans h1.plan⟩

/-- A heap step that keeps the core of every existing cell: `CoreKept` lifted by the shared
    `CallPlan.HeapKeeps`, whose lemmas the ones below restate for `CoreKept` alone. -/
def HeapCore (h h' : Array NeedCell) : Prop := HeapKeeps CoreKept h h'

theorem HeapCore.refl (h : Array NeedCell) : HeapCore h h := HeapKeeps.refl CoreKept.refl h

theorem HeapCore.trans {h1 h2 h3 : Array NeedCell} (a : HeapCore h1 h2) (b : HeapCore h2 h3) :
    HeapCore h1 h3 := HeapKeeps.trans (R := CoreKept) CoreKept.trans a b

theorem HeapCore.push (h : Array NeedCell) (n : NeedCell) : HeapCore h (h.push n) :=
  HeapKeeps.push CoreKept.refl h n

/-- Recording a callee or receiver memo keeps every cell's core. -/
theorem HeapCore.memo (h : Array NeedCell) (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ c, CoreKept c (f c)) : HeapCore h (h.modify a f) :=
  HeapKeeps.modify CoreKept.refl h a f (fun c _ => hf c)

/-! ## Reading a parameter's activation and supplying a cell -/

/-- `capturedParameterActivation?` reads the state and writes nothing: the `unknownName` refusal of an
    UNAVAILABLE parameter (captured reads are lexical-only) in the state the lookup started from, or the
    activation the operation uses, in that state. -/
theorem activation_read (name : Ident) (ctx : EvalCtx) (s : EvalState) :
    (capturedParameterActivation? name ctx).runState s = (.error (Error.unknownName name), s) ∨
      ∃ activation t, (capturedParameterActivation? name ctx).runState s = (.ok activation, t) ∧
        t = s := by
  rcases KatLang.NeedControl.Allocation.captured_outcome name ctx s with h | ⟨activation, t, h, ht, _⟩
  · exact .inl h
  · exact .inr ⟨activation, t, h, ht⟩

/-- ONE supply: an unavailable parameter is REFUSED in the state the supply started from; a
    transported parameter changes no state; every other source pushes one cell. -/
theorem supply_shape (source : Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (∃ e, (supplyNeed source ctx env).runState s = (.error e, s)) ∨
    ∃ r t, (supplyNeed source ctx env).runState s = (.ok r, t) ∧
      ((t.needs = s.needs ∧ t = s)
       ∨ (t.needs = s.needs.push { suspension := .expression source ctx env } ∧ r = s.needs.size)) := by
  cases source with
  | param name =>
    rcases activation_read name ctx s with hrefused | ⟨activation, t, hc, ht⟩
    · exact .inl ⟨_, KatLang.NeedControl.Allocation.supply_param_refused name ctx env s _ hrefused⟩
    have hn : t.needs = s.needs := by rw [ht]
    cases hl : lookupAssoc name (activation.map ParameterActivation.needs |>.getD ctx.needEnv) with
    | some a =>
      exact .inr ⟨a, t, KatLang.NeedControl.Allocation.supply_param_transports name ctx env s t activation a hc hl,
        .inl ⟨hn, ht⟩⟩
    | none =>
      refine .inr ⟨t.needs.size, _,
        KatLang.NeedControl.Allocation.supply_unbound_param name ctx env s t activation hc hl, .inr ⟨?_, ?_⟩⟩
      · show t.needs.push _ = s.needs.push _
        rw [hn]
      · rw [hn]
  | _ =>
    exact .inr ⟨s.needs.size, _,
      KatLang.NeedControl.Allocation.supply_nonparameter _ ctx env s (by intro n h; cases h), .inr ⟨rfl, rfl⟩⟩

/-- A supply keeps the core of every existing cell, and every existing address. -/
theorem supply_heap_core (source : Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (r : Nat) (t : EvalState) (h : (supplyNeed source ctx env).runState s = (.ok r, t)) :
    HeapCore s.needs t.needs ∧ (∀ (b : Nat) (c : NeedCell), s.needs[b]? = some c → t.needs[b]? = some c) := by
  rcases supply_shape source ctx env s with ⟨e, he⟩ | ⟨r', t', hr, ht⟩
  · rw [he] at h; cases h
  rw [hr] at h
  cases h
  rcases ht with ⟨hn, _⟩ | ⟨hn, _⟩
  · rw [hn]
    exact ⟨HeapCore.refl _, fun _ _ hc => hc⟩
  · rw [hn]
    refine ⟨HeapCore.push _ _, ?_⟩
    intro b c hc
    have hlt : b < s.needs.size := by
      rcases Nat.lt_or_ge b s.needs.size with hl | hl
      · exact hl
      · rw [Array.getElem?_eq_none hl] at hc; cases hc
    show (s.needs.push _)[b]? = some c
    rw [Array.getElem?_push]
    simp [Nat.ne_of_lt hlt, hc]

/-! ## D-3 — the invocation roles of a planned `.Algorithm` invocation's callee read

The two suppliers of the E-18 receiver-read correction (November 11 2026): `NeedPlan.supplyCallee`
gives the `.Algorithm` route's link edge ONE fresh link cell, `NeedLink.supplyReceiver` gives that
link ONE receiver cell that keeps the invocation receiver evaluator. Since December 2 2026 both cells
are BORN with their role (`allocateNeedAs`): each supplier is the ONE supply or ONE such allocation,
and nothing writes a cell's role afterwards. They fail only as that supply's refusal of an
UNAVAILABLE parameter (a parameter callee or receiver whose lexical owner has no usable activation),
in the state they started from; otherwise they keep the core of every existing cell, and leave every
existing cell where it is. The retired forms — the ONE supply, then a role write on the cell it had
just allocated — are frozen at the end of this section and proved EQUAL to the current suppliers
(`legacySupplyCallee_eq`, `legacySupplyReceiver_eq`). -/

/-- The callee link cell a planned `.Algorithm` invocation allocates (D-3) for its route's link edge
    `edge` in the captured context `caller` / `values`: born `NeedInvocationRole.link`, suspended,
    unprojected and without records. -/
def invocationLinkCell (edge : Expr) (caller : EvalCtx) (values : ValEnv) : NeedCell :=
  { suspension := .expression edge caller values, invocation := .link }

/-- **D-3, the invocation link cell.** On the `.Algorithm` route a callee that is a link edge — a dot
    edge, never a parameter — is ONE fresh cell at the heap's end: the edge in the captured caller
    context, born `NeedInvocationRole.link` (`invocationLinkCell`). Nothing is evaluated. -/
theorem supplyCallee_link (eff : NeedPlan.CallShape) (r : PlanRoute) (s : EvalState)
    (h : (r == .algorithm && (linkEdge? eff.callee).isSome) = true) :
    (NeedPlan.supplyCallee eff r).runState s =
      (.ok s.needs.size,
        { s with needs := s.needs.push (invocationLinkCell eff.callee eff.caller eff.values) }) := by
  simp only [NeedPlan.supplyCallee, h, ↓reduceIte]
  rfl

/-- Every other callee is the ONE supply: a parameter callee is that parameter's existing cell
    (NEED-01), any other callee ONE fresh cell of the default role `supplied`. -/
theorem supplyCallee_ordinary (eff : NeedPlan.CallShape) (r : PlanRoute)
    (h : (r == .algorithm && (linkEdge? eff.callee).isSome) = false) :
    NeedPlan.supplyCallee eff r = supplyNeed eff.callee eff.caller eff.values := by
  simp only [NeedPlan.supplyCallee, h, Bool.false_eq_true, ↓reduceIte]

/-- Off the `.Algorithm` route every callee is the ONE supply. -/
theorem supplyCallee_other (eff : NeedPlan.CallShape) (r : PlanRoute) (hr : r ≠ .algorithm) :
    NeedPlan.supplyCallee eff r = supplyNeed eff.callee eff.caller eff.values := by
  have hb : (r == PlanRoute.algorithm) = false := by cases r <;> first | rfl | exact absurd rfl hr
  exact supplyCallee_ordinary eff r (by simp [hb])

/-- A callee that is no link edge — a name, a parameter, a member path not spelled `Algorithm` —
    is the ONE supply, whatever the route. -/
theorem supplyCallee_not_link (eff : NeedPlan.CallShape) (r : PlanRoute)
    (hl : linkEdge? eff.callee = none) :
    NeedPlan.supplyCallee eff r = supplyNeed eff.callee eff.caller eff.values :=
  supplyCallee_ordinary eff r (by simp [hl])

/-- The callee supplier fails only as the supply's refusal, in the state it started from; a
    successful one keeps the core of every existing cell. -/
theorem supplyCallee_heap_core (eff : NeedPlan.CallShape) (r : PlanRoute) (s : EvalState) :
    (∃ e, (NeedPlan.supplyCallee eff r).runState s = (.error e, s)) ∨
    ∃ c t, (NeedPlan.supplyCallee eff r).runState s = (.ok c, t) ∧ HeapCore s.needs t.needs := by
  cases hb : (r == .algorithm && (linkEdge? eff.callee).isSome) with
  | true => exact .inr ⟨_, _, supplyCallee_link eff r s hb, HeapCore.push _ _⟩
  | false =>
    rw [supplyCallee_ordinary eff r hb]
    rcases supply_shape eff.callee eff.caller eff.values s with ⟨e, he⟩ | ⟨c, t, hc, _⟩
    · exact .inl ⟨e, he⟩
    · exact .inr ⟨c, t, hc, (supply_heap_core eff.callee eff.caller eff.values s c t hc).1⟩

/-- A SUPPLIED link, and every link over a PARAMETER receiver, supplies its receiver through the
    ONE supplier — exactly the pre-correction law. -/
theorem supplyReceiver_ordinary (role : NeedInvocationRole) (source receiver : Expr) (caller : EvalCtx)
    (values : ValEnv) (h : NeedLink.keepsInvocationReceiver role receiver = false) :
    NeedLink.supplyReceiver role source receiver caller values = supplyNeed receiver caller values := by
  simp [NeedLink.supplyReceiver, h]

theorem keepsInvocationReceiver_supplied (receiver : Expr) :
    NeedLink.keepsInvocationReceiver .supplied receiver = false := by
  cases receiver <;> rfl

theorem keepsInvocationReceiver_param (role : NeedInvocationRole) (name : Ident) :
    NeedLink.keepsInvocationReceiver role (.param name) = false := rfl

/-- The retained receiver cell of a planned `.Algorithm` invocation (D-3) as its link — written
    `source` in the context `caller` / `values` — allocates it: the link's own edge, born
    `NeedInvocationRole.receiver`, suspended, unprojected and without records. -/
def invocationReceiverCell (source : Expr) (caller : EvalCtx) (values : ValEnv) : NeedCell :=
  { suspension := .expression source caller values, invocation := .receiver }

/-- **D-3, the retained invocation receiver cell.** The callee link of a planned `.Algorithm`
    invocation allocates exactly ONE cell for a non-parameter receiver: the link's own written edge
    in its caller context, born `NeedInvocationRole.receiver`, suspended and unprojected
    (`invocationReceiverCell`). Nothing is evaluated. -/
theorem supplyReceiver_invocation (role : NeedInvocationRole) (source receiver : Expr) (caller : EvalCtx)
    (values : ValEnv) (s : EvalState) (h : NeedLink.keepsInvocationReceiver role receiver = true) :
    (NeedLink.supplyReceiver role source receiver caller values).runState s =
      (.ok s.needs.size,
        { s with needs := s.needs.push (invocationReceiverCell source caller values) }) := by
  simp only [NeedLink.supplyReceiver, h, ↓reduceIte]
  rfl

/-- The receiver supplier fails only as the supply's refusal, in the state it started from; a
    successful one keeps the core of every existing cell, and leaves every existing cell at its
    address. -/
theorem supplyReceiver_heap_core (role : NeedInvocationRole) (source receiver : Expr) (caller : EvalCtx)
    (values : ValEnv) (s : EvalState) :
    (∃ e, (NeedLink.supplyReceiver role source receiver caller values).runState s = (.error e, s)) ∨
    ∃ r t, (NeedLink.supplyReceiver role source receiver caller values).runState s = (.ok r, t) ∧
      HeapCore s.needs t.needs ∧
      (∀ (b : Nat) (c : NeedCell), s.needs[b]? = some c → t.needs[b]? = some c) := by
  cases hk : NeedLink.keepsInvocationReceiver role receiver with
  | false =>
    rw [supplyReceiver_ordinary role source receiver caller values hk]
    rcases supply_shape receiver caller values s with ⟨e, he⟩ | ⟨r, t, hr, _⟩
    · exact .inl ⟨e, he⟩
    · exact .inr ⟨_, _, hr, (supply_heap_core receiver caller values s _ _ hr).1,
        (supply_heap_core receiver caller values s _ _ hr).2⟩
  | true =>
    rw [supplyReceiver_invocation role source receiver caller values s hk]
    refine .inr ⟨_, _, rfl, HeapCore.push _ _, ?_⟩
    intro b c hc
    have hlt : b < s.needs.size := by
      rcases Nat.lt_or_ge b s.needs.size with hl | hl
      · exact hl
      · rw [Array.getElem?_eq_none hl] at hc; cases hc
    show (s.needs.push _)[b]? = some c
    rw [Array.getElem?_push]
    simp [Nat.ne_of_lt hlt, hc]

/-! ### A transported parameter is never retagged

A role is written only into the cell its supplier allocates. A PARAMETER callee — on every route,
the `.Algorithm` route included, since a parameter is no link edge — and a PARAMETER receiver — under
a link of every role — are the ONE supply: the parameter's EXISTING cell (NEED-01), returned
unchanged. No cell is allocated or replaced and no role is written; the activation read writes
nothing. -/

/-- The activation read of a parameter writes no heap cell. -/
theorem activation_read_needs (name : Ident) (ctx : EvalCtx) (s t : EvalState)
    (activation : Option ParameterActivation)
    (hc : (capturedParameterActivation? name ctx).runState s = (.ok activation, t)) :
    t.needs = s.needs := by
  rcases activation_read name ctx s with h | ⟨activation', t', h', ht⟩
  · rw [h] at hc; cases hc
  · rw [h'] at hc
    cases hc
    exact congrArg EvalState.needs ht

/-- **D-3, a transported parameter callee.** A parameter callee bound to the supplied cell `p` IS
    `p`, on every route: no cell is allocated, no role written, and the heap is unchanged. -/
theorem supplyCallee_param_transports (eff : NeedPlan.CallShape) (r : PlanRoute) (name : Ident)
    (s t : EvalState) (activation : Option ParameterActivation) (p : Nat)
    (hcallee : eff.callee = .param name)
    (hc : (capturedParameterActivation? name eff.caller).runState s = (.ok activation, t))
    (hp : lookupAssoc name (activation.map ParameterActivation.needs |>.getD eff.caller.needEnv) = some p) :
    (NeedPlan.supplyCallee eff r).runState s = (.ok p, t) ∧ t.needs = s.needs := by
  refine ⟨?_, activation_read_needs name eff.caller s t activation hc⟩
  rw [supplyCallee_not_link eff r (by rw [hcallee]; rfl), hcallee]
  exact KatLang.NeedControl.Allocation.supply_param_transports name eff.caller eff.values s t activation p hc hp

/-- **D-3, a transported parameter receiver.** A parameter receiver bound to the supplied cell `p`
    IS `p`, under a link of every role: no receiver cell is allocated, no role written, and the
    heap is unchanged. -/
theorem supplyReceiver_param_transports (role : NeedInvocationRole) (source : Expr) (name : Ident)
    (caller : EvalCtx) (values : ValEnv) (s t : EvalState) (activation : Option ParameterActivation)
    (p : Nat)
    (hc : (capturedParameterActivation? name caller).runState s = (.ok activation, t))
    (hp : lookupAssoc name (activation.map ParameterActivation.needs |>.getD caller.needEnv) = some p) :
    (NeedLink.supplyReceiver role source (.param name) caller values).runState s = (.ok p, t) ∧
      t.needs = s.needs := by
  refine ⟨?_, activation_read_needs name caller s t activation hc⟩
  rw [supplyReceiver_ordinary role source (.param name) caller values
    (keepsInvocationReceiver_param role name)]
  exact KatLang.NeedControl.Allocation.supply_param_transports name caller values s t activation p hc hp

/-! ### The retired allocate-then-mark suppliers, and their equality with the born-role ones

Until December 2 2026 each supplier allocated its cell through `allocateNeed` — role `supplied` —
and then wrote the role into the cell it had just allocated (`NeedPlan.setInvocation`, for the
callee through `NeedPlan.markCalleeLink`). The four definitions below are those retired
definitions, FROZEN verbatim but for the `legacy` names and the namespace qualification (the
precedent of `legacyAlgorithmIdentity`, `HostScopeIdentity.lean`). Each current supplier is EQUAL to
its retired form as an `EvalM` computation, so for EVERY entry state both have the same outcome —
the same address, or the same failure — and the same final state, and every caller observes
exactly what it observed before: the same allocation count and addresses, every other field of the
cell, the roles. Neither form makes a recursive evaluator request, so between the allocation and the
role write nothing could observe the cell, and no fuel or request order is involved. A transported
parameter is never written by either form: a parameter callee or receiver is the ONE supply, which
returns the parameter's existing cell unchanged (`supplyCallee_param_transports`,
`supplyReceiver_param_transports`). -/

/-- FROZEN: the retired role write `NeedPlan.setInvocation`. -/
def legacySetInvocation (c : Nat) (role : NeedInvocationRole) : EvalM Unit :=
  modify fun s => { s with needs := s.needs.modify c (fun cell => { cell with invocation := role }) }

/-- FROZEN: the retired link mark `NeedPlan.markCalleeLink`. -/
def legacyMarkCalleeLink (eff : NeedPlan.CallShape) (r : PlanRoute) (c : Nat) : EvalM Unit :=
  if r == .algorithm && (linkEdge? eff.callee).isSome then legacySetInvocation c .link else pure ()

/-- FROZEN: the retired `NeedPlan.supplyCallee`. -/
def legacySupplyCallee (eff : NeedPlan.CallShape) (r : PlanRoute) : EvalM Nat := do
  let c ← supplyNeed eff.callee eff.caller eff.values
  legacyMarkCalleeLink eff r c
  pure c

/-- FROZEN: the retired `NeedLink.supplyReceiver`. -/
def legacySupplyReceiver (role : NeedInvocationRole) (source receiver : Expr) (caller : EvalCtx)
    (values : ValEnv) : EvalM Nat :=
  if NeedLink.keepsInvocationReceiver role receiver then do
    let r ← allocateNeed (.expression source caller values)
    legacySetInvocation r .receiver
    pure r
  else supplyNeed receiver caller values

theorem legacySetInvocation_run (c : Nat) (role : NeedInvocationRole) (s : EvalState) :
    (legacySetInvocation c role).runState s =
      (.ok (), { s with needs := s.needs.modify c (fun cell => { cell with invocation := role }) }) := rfl

/-- **Allocating, then writing the role of the cell just allocated, IS allocating that cell born with
    the role**: the same address, the same final state, from every entry state. -/
theorem allocate_then_role (role : NeedInvocationRole) (suspension : NeedSuspension) :
    (do let c ← allocateNeed suspension; legacySetInvocation c role; pure c : EvalM Nat) =
      allocateNeedAs role suspension := by
  apply EvalM.ext; intro s
  rw [bind_run, KatLang.NeedControl.Allocation.allocate_run]
  dsimp only
  rw [bind_run, legacySetInvocation_run]
  dsimp only
  rw [KatLang.NeedControl.Allocation.push_modify_last]
  rfl

/-- A link edge is a dot edge, never a parameter, so the ONE supply allocates it fresh. -/
theorem supply_link_edge (eff : NeedPlan.CallShape) (h : (linkEdge? eff.callee).isSome) :
    supplyNeed eff.callee eff.caller eff.values =
      allocateNeed (.expression eff.callee eff.caller eff.values) := by
  apply EvalM.ext; intro s
  rw [KatLang.NeedControl.Allocation.supply_nonparameter _ _ _ s
    (fun n hn => by rw [hn] at h; simp [linkEdge?] at h)]
  rfl

/-- The retired callee supplier on the `.Algorithm` route over a link edge: the same equation as
    `supplyCallee_link` — ONE fresh cell, the link born `NeedInvocationRole.link`. -/
theorem legacySupplyCallee_link (eff : NeedPlan.CallShape) (r : PlanRoute) (s : EvalState)
    (h : (r == .algorithm && (linkEdge? eff.callee).isSome) = true) :
    (legacySupplyCallee eff r).runState s =
      (.ok s.needs.size,
        { s with needs := s.needs.push (invocationLinkCell eff.callee eff.caller eff.values) }) := by
  have hl : (linkEdge? eff.callee).isSome := by simp_all
  have hc : legacySupplyCallee eff r =
      (do let c ← allocateNeed (.expression eff.callee eff.caller eff.values)
          legacySetInvocation c .link
          pure c : EvalM Nat) := by
    unfold legacySupplyCallee legacyMarkCalleeLink
    simp only [h, ↓reduceIte, supply_link_edge eff hl]
  rw [hc, allocate_then_role]
  rfl

/-- **The callee supplier, old and new** (D-3): equal as computations. On the `.Algorithm` route a
    link-edge callee is the same fresh link cell in both (`supplyCallee_link`,
    `legacySupplyCallee_link`); every other callee is the ONE supply in both, and the retired mark
    wrote nothing for it. -/
theorem legacySupplyCallee_eq (eff : NeedPlan.CallShape) (r : PlanRoute) :
    legacySupplyCallee eff r = NeedPlan.supplyCallee eff r := by
  apply EvalM.ext; intro s
  cases hb : (r == .algorithm && (linkEdge? eff.callee).isSome) with
  | true => rw [legacySupplyCallee_link eff r s hb, supplyCallee_link eff r s hb]
  | false =>
    rw [supplyCallee_ordinary eff r hb]
    simp only [legacySupplyCallee, legacyMarkCalleeLink, hb, Bool.false_eq_true, ↓reduceIte, bind_run]
    rcases (supplyNeed eff.callee eff.caller eff.values).runState s with ⟨_ | c, t⟩ <;> rfl

/-- The retired receiver supplier for a retained receiver cell: the receiver equation
    `supplyReceiver_invocation` itself — ONE fresh cell, the link's edge born
    `NeedInvocationRole.receiver`. -/
theorem legacySupplyReceiver_invocation (role : NeedInvocationRole) (source receiver : Expr)
    (caller : EvalCtx) (values : ValEnv) (s : EvalState)
    (h : NeedLink.keepsInvocationReceiver role receiver = true) :
    (legacySupplyReceiver role source receiver caller values).runState s =
      (.ok s.needs.size,
        { s with needs := s.needs.push (invocationReceiverCell source caller values) }) := by
  simp only [legacySupplyReceiver, h, ↓reduceIte]
  rw [allocate_then_role]
  rfl

/-- **The receiver supplier, old and new** (D-3): equal as computations. A retained receiver cell
    satisfies the one receiver equation in both forms (`supplyReceiver_invocation`,
    `legacySupplyReceiver_invocation`); every other receiver — a supplied link's, a parameter's —
    is the ONE supply in both. -/
theorem legacySupplyReceiver_eq (role : NeedInvocationRole) (source receiver : Expr)
    (caller : EvalCtx) (values : ValEnv) :
    legacySupplyReceiver role source receiver caller values =
      NeedLink.supplyReceiver role source receiver caller values := by
  apply EvalM.ext; intro s
  cases hk : NeedLink.keepsInvocationReceiver role receiver with
  | true =>
    rw [legacySupplyReceiver_invocation role source receiver caller values s hk,
      supplyReceiver_invocation role source receiver caller values s hk]
  | false =>
    rw [supplyReceiver_ordinary role source receiver caller values hk]
    simp only [legacySupplyReceiver, hk, Bool.false_eq_true, ↓reduceIte]

/-! ## L3 / CR-13 — the canonical callee cell -/

theorem setCallee_run (a c : Nat) (s : EvalState) :
    (NeedPlan.setCallee a c).runState s =
      (.ok (), { s with needs := s.needs.modify a (fun cell => { cell with callee := some c }) }) := rfl

/-- A recorded callee cell is read: nothing is classified, supplied, allocated or written. -/
theorem calleeCell_recorded (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a c : Nat) (s : EvalState) (cell : NeedCell)
    (hc : s.needs[a]? = some cell) (h : cell.callee = some c) :
    (NeedPlan.calleeCell classify a).runState s = (.ok c, s) := by
  simp only [NeedPlan.calleeCell, bind_run, get_run, hc, h]
  rfl

/-- The first observation of an unrecorded callee (META-S3-4): the plan's route (recorded, or
    classified now — `NeedPlan.routeOf`), then — on a callable route — the route's callee
    (`NeedPlan.effective`) supplied in the captured caller context (`NeedPlan.supplyCallee`: the ONE
    supply, or on the `.Algorithm` route the link cell born with its D-3 role, `supplyCallee_link`) and
    recorded; an intrinsic route is the refusal. -/
theorem calleeCell_unrecorded (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (s : EvalState) (cell : NeedCell) (shape : NeedPlan.CallShape)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) :
    (NeedPlan.calleeCell classify a).runState s =
      (match (NeedPlan.routeOf classify a shape).runState s with
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)
       | (.ok r, t) =>
         if r = .intrinsic then (.error NeedPlan.invocationRefusal, t) else
         match (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState t with
         | (.ok c, u) => (.ok c, { u with needs := u.needs.modify a (fun cell => { cell with callee := some c }) })
         | (.error e, u) => (.error e, u)
         | (.incomplete, u) => (.incomplete, u)) := by
  simp only [NeedPlan.calleeCell, bind_run, get_run, hc, h, hshape]
  rcases (NeedPlan.routeOf classify a shape).runState s with ⟨_ | r, t⟩
  · rfl
  · by_cases hi : r = .intrinsic
    · subst hi; rfl
    · have hb : (r == PlanRoute.intrinsic) = false := by
        cases r <;> first | rfl | exact absurd rfl hi
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ite_eq_right hi, bind_run]
      rcases (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState t with ⟨_ | c, u⟩ <;> rfl
  · rfl

/-- The inert half of the first observation (META-S3-4): with the plan's route `r` recorded and
    callable, the first observation supplies the route's callee in the captured caller context and
    records the cell. -/
theorem calleeCell_establishes (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (s : EvalState) (cell : NeedCell) (shape : NeedPlan.CallShape) (r : PlanRoute)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) (hr : cell.route = some r)
    (hi : r ≠ .intrinsic) :
    (NeedPlan.calleeCell classify a).runState s =
      (match (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState s with
       | (.ok c, t) => (.ok c, { t with needs := t.needs.modify a (fun cell => { cell with callee := some c }) })
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  rw [calleeCell_unrecorded classify a s cell shape hc h hshape,
    routeOf_recorded classify a shape s cell r hc hr]
  exact ite_eq_right hi

/-- D-1A: an intrinsic route has no callee cell — the refusal, with no effect. -/
theorem calleeCell_intrinsic (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (s : EvalState) (cell : NeedCell) (shape : NeedPlan.CallShape)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) (hr : cell.route = some .intrinsic) :
    (NeedPlan.calleeCell classify a).runState s = (.error NeedPlan.invocationRefusal, s) := by
  rw [calleeCell_unrecorded classify a s cell shape hc h hshape,
    routeOf_recorded classify a shape s cell .intrinsic hc hr]
  rfl

/-- **Route first (META-S3-4, D-4).** With neither the callee nor the route recorded, the first
    observation runs the route classifier FIRST — the only part that may evaluate (a
    runtime-projection receiver's demand) — and then exactly the inert establishment from the state
    where the route is recorded. -/
theorem calleeCell_route_first (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (s : EvalState) (cell : NeedCell) (shape : NeedPlan.CallShape)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) (hr : cell.route = none) :
    (NeedPlan.calleeCell classify a).runState s =
      (match (classify shape).runState s with
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)
       | (.ok r, t) =>
         let (r, t) := recordRoute a r t
         if r = .intrinsic then (.error NeedPlan.invocationRefusal, t) else
         match (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState t with
         | (.ok c, u) => (.ok c, { u with needs := u.needs.modify a (fun cell => { cell with callee := some c }) })
         | (.error e, u) => (.error e, u)
         | (.incomplete, u) => (.incomplete, u)) := by
  rw [calleeCell_unrecorded classify a s cell shape hc h hshape,
    routeOf_fresh classify a shape s cell hc hr]
  rcases (classify shape).runState s with ⟨_ | r, t⟩ <;> rfl

/-- **CR-13, canonical identity (L3).** Whatever cell the first successful observation of plan `a`'s
    callee returns, observing it again from the resulting state returns the SAME cell and changes
    nothing: one canonical callee cell per plan, reused by CALLABLE projection, bare VALUE and fresh
    invocation alike. (META-S3-4: the route classifier runs at most at the first observation; it is
    assumed disciplined — it keeps every existing cell — as `ProductionDiscipline` proves for the
    production classifier.) -/
theorem calleeCell_canonical (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disciplined (classify shape))
    (a c : Nat) (s t : EvalState)
    (h : (NeedPlan.calleeCell classify a).runState s = (.ok c, t)) :
    (NeedPlan.calleeCell classify a).runState t = (.ok c, t) := by
  have hd := disciplined_calleeCell classify hclassify a s
  rw [h] at hd
  cases hc : s.needs[a]? with
  | none =>
    simp only [NeedPlan.calleeCell, bind_run, get_run, hc] at h
    cases h
  | some cell =>
    cases hcal : cell.callee with
    | some c0 =>
      rw [calleeCell_recorded classify a c0 s cell hc hcal] at h
      cases h
      exact calleeCell_recorded classify a _ s cell hc hcal
    | none =>
      -- Every successful first observation ends with the callee record of `a`.
      have hrec : ∃ d, t.needs[a]? = some d ∧ d.callee = some c := by
        cases hshape : NeedPlan.ofSuspension? cell.suspension with
        | none =>
          simp only [NeedPlan.calleeCell, bind_run, get_run, hc, hcal, hshape] at h
          cases h
        | some shape =>
          rw [calleeCell_unrecorded classify a s cell shape hc hcal hshape] at h
          have k1 := disciplined_routeOf classify hclassify a shape s
          generalize hro : (NeedPlan.routeOf classify a shape).runState s = ro at h k1
          rcases ro with ⟨_ | r, t1⟩
          · cases h
          · obtain ⟨c1, hc1, _⟩ := k1 a cell hc
            dsimp only at h
            by_cases hi : r = .intrinsic
            · rw [ite_eq_left hi] at h; cases h
            · rw [ite_eq_right hi] at h
              have k2 := disciplined_supplyCallee (NeedPlan.effective shape r) r t1
              generalize hsu : (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState t1 = su at h k2
              rcases su with ⟨_ | c2, t2⟩
              · cases h
              · obtain ⟨c3, hc3, _⟩ := k2 a c1 hc1
                cases h
                exact ⟨{ c3 with callee := some c }, by simp [Array.getElem?_modify, hc3], rfl⟩
              · cases h
          · cases h
      obtain ⟨d, hd', hdc⟩ := hrec
      exact calleeCell_recorded classify a c t d hd' hdc

/-- **CR-13, inert establishment after route establishment.** With the plan's route recorded,
    establishing (or reading) the callee cell evaluates, prepares, projects and demands nothing:
    every existing cell keeps its suspension, VALUE state, CALLABLE state and plan supply, whatever
    the outcome. (Establishing the route itself is `calleeCell_route_first`.) -/
theorem calleeCell_inert (classify : NeedPlan.CallShape → EvalM PlanRoute) (a : Nat) (s : EvalState)
    (hroute : ∀ cell, s.needs[a]? = some cell → cell.callee = none → ∃ r, cell.route = some r) :
    HeapCore s.needs ((NeedPlan.calleeCell classify a).runState s).2.needs := by
  cases hc : s.needs[a]? with
  | none =>
    simp only [NeedPlan.calleeCell, bind_run, get_run, hc]
    exact HeapCore.refl _
  | some cell =>
    cases hcal : cell.callee with
    | some c0 =>
      rw [calleeCell_recorded classify a c0 s cell hc hcal]
      exact HeapCore.refl _
    | none =>
      cases hshape : NeedPlan.ofSuspension? cell.suspension with
      | none =>
        simp only [NeedPlan.calleeCell, bind_run, get_run, hc, hcal, hshape]
        exact HeapCore.refl _
      | some shape =>
        obtain ⟨r, hr⟩ := hroute cell hc hcal
        by_cases hi : r = .intrinsic
        · subst hi
          rw [calleeCell_intrinsic classify a s cell shape hc hcal hshape hr]
          exact HeapCore.refl _
        · rw [calleeCell_establishes classify a s cell shape r hc hcal hshape hr hi]
          rcases supplyCallee_heap_core (NeedPlan.effective shape r) r s with ⟨e, he⟩ | ⟨c1, u, hsup, hcore⟩
          · rw [he]
            exact HeapCore.refl _
          rw [hsup]
          show HeapCore s.needs (u.needs.modify a _)
          exact hcore.trans (HeapCore.memo _ a _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))

/-! ### The callee cell a loop setup establishes without recording a route

Owner decision C2-1 (2026-12-10): a loop setup establishes its step's callee cell along a route it does
not record (`NeedPlan.deferredCalleeCell a r`): the `.Algorithm` route's callee for a step whose supply
does not depend on its selection (`NeedPlan.loopDefersRoute`), the callee of both routes such an edge
can take, and the selected route's callee for a dotted step whose selection the setup decides
(`NeedPlan.loopSelectsRoute`). -/

/-- A recorded callee cell is read: nothing is supplied, allocated or written. -/
theorem deferredCalleeCell_recorded (a c : Nat) (r : PlanRoute) (s : EvalState) (cell : NeedCell)
    (hc : s.needs[a]? = some cell) (h : cell.callee = some c) :
    (NeedPlan.deferredCalleeCell a r).runState s = (.ok c, s) := by
  simp only [NeedPlan.deferredCalleeCell, bind_run, get_run, hc, h]
  rfl

/-- An invalid plan address is the ordinary refusal, with no effect. -/
theorem deferredCalleeCell_invalid (a : Nat) (r : PlanRoute) (s : EvalState) (hc : s.needs[a]? = none) :
    (NeedPlan.deferredCalleeCell a r).runState s = (.error (.illegalInEval "invalid need address"), s) := by
  simp only [NeedPlan.deferredCalleeCell, bind_run, get_run, hc]
  rfl

/-- A cell that is no written invocation is the META refusal, with no effect. -/
theorem deferredCalleeCell_unshaped (a : Nat) (r : PlanRoute) (s : EvalState) (cell : NeedCell)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = none) :
    (NeedPlan.deferredCalleeCell a r).runState s = (.error NeedPlan.metaRefusal, s) := by
  simp only [NeedPlan.deferredCalleeCell, bind_run, get_run, hc, h, hshape]
  rfl

/-- The first observation of an unrecorded callee WITHOUT a recorded route: route `r`'s callee supplied
    in the captured caller context (`NeedPlan.supplyCallee`; on the `.Algorithm` route's link edge the link
    cell born with its D-3 role, `supplyCallee_link`) and recorded. No route is classified or recorded. -/
theorem deferredCalleeCell_unrecorded (a : Nat) (r : PlanRoute) (s : EvalState) (cell : NeedCell) (shape : NeedPlan.CallShape)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) :
    (NeedPlan.deferredCalleeCell a r).runState s =
      (match (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState s with
       | (.ok c, t) => (.ok c, { t with needs := t.needs.modify a (fun cell => { cell with callee := some c }) })
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  simp only [NeedPlan.deferredCalleeCell, bind_run, get_run, hc, h, hshape]
  rcases (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState s with ⟨_ | c, t⟩ <;> rfl

/-- **CR-13 without a route, inert.** Establishing (or reading) the callee cell a loop setup establishes
    without recording a route evaluates, prepares, projects and demands nothing: every
    existing cell keeps its suspension, VALUE state, CALLABLE state and plan supply, whatever the
    outcome — with no route premise, unlike `calleeCell_inert`, since no route is read. -/
theorem deferredCalleeCell_inert (a : Nat) (r : PlanRoute) (s : EvalState) :
    HeapCore s.needs ((NeedPlan.deferredCalleeCell a r).runState s).2.needs := by
  cases hc : s.needs[a]? with
  | none =>
    rw [deferredCalleeCell_invalid a r s hc]
    exact HeapCore.refl _
  | some cell =>
    cases hcal : cell.callee with
    | some c0 =>
      rw [deferredCalleeCell_recorded a c0 r s cell hc hcal]
      exact HeapCore.refl _
    | none =>
      cases hshape : NeedPlan.ofSuspension? cell.suspension with
      | none =>
        rw [deferredCalleeCell_unshaped a r s cell hc hcal hshape]
        exact HeapCore.refl _
      | some shape =>
        rw [deferredCalleeCell_unrecorded a r s cell shape hc hcal hshape]
        rcases supplyCallee_heap_core (NeedPlan.effective shape r) r s with
          ⟨e, he⟩ | ⟨c1, u, hsup, hcore⟩
        · rw [he]
          exact HeapCore.refl _
        rw [hsup]
        show HeapCore s.needs (u.needs.modify a _)
        exact hcore.trans (HeapCore.memo _ a _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))

/-- **P6, parameter callee transport.** A plan whose route's callee is a PARAMETER bound to a
    supplied cell `p` has `p` itself as its callee cell — the parameter's existing cell (NEED-01),
    never a replacement: no cell is allocated, and only the memo of `a` is written. -/
theorem calleeCell_parameter_transport (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a p : Nat) (name : Ident) (s : EvalState) (cell : NeedCell)
    (shape : NeedPlan.CallShape) (r : PlanRoute) (activation : Option ParameterActivation)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) (hr : cell.route = some r)
    (hi : r ≠ .intrinsic)
    (hcallee : (NeedPlan.effective shape r).callee = .param name)
    (hact : (capturedParameterActivation? name shape.caller).runState s = (.ok activation, s))
    (hfind : lookupAssoc name (activation.map ParameterActivation.needs |>.getD shape.caller.needEnv) = some p) :
    (NeedPlan.calleeCell classify a).runState s =
      (.ok p, { s with needs := s.needs.modify a (fun cell => { cell with callee := some p }) }) := by
  rw [calleeCell_establishes classify a s cell shape r hc h hshape hr hi,
    supplyCallee_not_link (NeedPlan.effective shape r) r (by rw [hcallee]; rfl),
    effective_caller, effective_values, hcallee,
    KatLang.NeedControl.Allocation.supply_param_transports name shape.caller shape.values s s activation p hact hfind]
    <;> rfl

/-! ## CR-15 — the link's canonical receiver cell -/

theorem receiverCell_recorded (a r : Nat) (s : EvalState) (cell : NeedCell)
    (hc : s.needs[a]? = some cell) (h : cell.receiver = some r) :
    (NeedLink.receiverCell a).runState s = (.ok r, s) := by
  simp only [NeedLink.receiverCell, bind_run, get_run, hc, h]
  rfl

theorem receiverCell_establishes (a : Nat) (s : EvalState) (cell : NeedCell)
    (source receiver fallback : Expr) (caller : EvalCtx) (values : ValEnv)
    (hc : s.needs[a]? = some cell) (h : cell.receiver = none)
    (hsusp : cell.suspension = .expression source caller values)
    (hlink : linkEdge? source = some (receiver, fallback)) :
    (NeedLink.receiverCell a).runState s =
      (match (NeedLink.supplyReceiver cell.invocation source receiver caller values).runState s with
       | (.ok r, t) => (.ok r, { t with needs := t.needs.modify a (fun cell => { cell with receiver := some r }) })
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  simp only [NeedLink.receiverCell, bind_run, get_run, hc, h, hsusp, hlink]
  rcases (NeedLink.supplyReceiver cell.invocation source receiver caller values).runState s with ⟨o, t⟩
  cases o <;> rfl

/-- A SUPPLIED link's first receiver observation is the pre-correction law: the receiver supplied
    through the ONE supplier and recorded (`supplyReceiver_ordinary`). The same holds for every
    link over a PARAMETER receiver. -/
theorem receiverCell_establishes_ordinary (a : Nat) (s : EvalState) (cell : NeedCell)
    (source receiver fallback : Expr) (caller : EvalCtx) (values : ValEnv)
    (hc : s.needs[a]? = some cell) (h : cell.receiver = none)
    (hsusp : cell.suspension = .expression source caller values)
    (hlink : linkEdge? source = some (receiver, fallback))
    (hk : NeedLink.keepsInvocationReceiver cell.invocation receiver = false) :
    (NeedLink.receiverCell a).runState s =
      (match (supplyNeed receiver caller values).runState s with
       | (.ok r, t) => (.ok r, { t with needs := t.needs.modify a (fun cell => { cell with receiver := some r }) })
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  rw [receiverCell_establishes a s cell source receiver fallback caller values hc h hsusp hlink,
    supplyReceiver_ordinary _ source receiver caller values hk]

/-- **D-3, the planned `.Algorithm` invocation's receiver cell.** The first receiver observation
    of an invocation link over a non-parameter receiver allocates ONE cell — the link's own edge,
    born `NeedInvocationRole.receiver` — records it, and evaluates nothing. -/
theorem receiverCell_establishes_invocation (a : Nat) (s : EvalState) (cell : NeedCell)
    (source receiver fallback : Expr) (caller : EvalCtx) (values : ValEnv)
    (hc : s.needs[a]? = some cell) (h : cell.receiver = none)
    (hsusp : cell.suspension = .expression source caller values)
    (hlink : linkEdge? source = some (receiver, fallback))
    (hk : NeedLink.keepsInvocationReceiver cell.invocation receiver = true) :
    (NeedLink.receiverCell a).runState s =
      (.ok s.needs.size,
        { s with needs := (s.needs.push (invocationReceiverCell source caller values)).modify a
                            (fun cell => { cell with receiver := some s.needs.size }) }) := by
  rw [receiverCell_establishes a s cell source receiver fallback caller values hc h hsusp hlink,
    supplyReceiver_invocation _ source receiver caller values s hk]

/-- **CR-15, one receiver per link.** The link's receiver cell, once established, is the cell every
    later channel reads, and reading it changes nothing. -/
theorem receiverCell_canonical (a r : Nat) (s t : EvalState)
    (h : (NeedLink.receiverCell a).runState s = (.ok r, t)) :
    (NeedLink.receiverCell a).runState t = (.ok r, t) := by
  cases hc : s.needs[a]? with
  | none =>
    simp only [NeedLink.receiverCell, bind_run, get_run, hc] at h
    cases h
  | some cell =>
    cases hrec : cell.receiver with
    | some r0 =>
      rw [receiverCell_recorded a r0 s cell hc hrec] at h
      cases h
      exact receiverCell_recorded a _ s cell hc hrec
    | none =>
      cases hsusp : cell.suspension with
      | expression source caller values =>
        cases hlink : linkEdge? source with
        | none =>
          simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp, hlink] at h
          cases h
        | some pair =>
          obtain ⟨receiver, fallback⟩ := pair
          rw [receiverCell_establishes a s cell source receiver fallback caller values hc hrec hsusp hlink] at h
          rcases supplyReceiver_heap_core cell.invocation source receiver caller values s with
            ⟨e, he⟩ | ⟨r1, u, hsup, _, hkeepAll⟩
          · rw [he] at h
            cases h
          rw [hsup] at h
          cases h
          have hkeep := hkeepAll a cell hc
          apply receiverCell_recorded a r _ { cell with receiver := some r }
          · simp [Array.getElem?_modify, hkeep]
          · rfl
      | ready _ | viewTarget _ =>
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp] at h
        cases h
      | collector slice =>
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp] at h
        cases h
      | applied _ _ _ _ _ =>
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp] at h
        cases h

/-- **CR-15, inert establishment.** Establishing the receiver cell evaluates nothing: every
    existing cell keeps its suspension, VALUE state, CALLABLE state and plan supply. -/
theorem receiverCell_inert (a : Nat) (s : EvalState) :
    HeapCore s.needs ((NeedLink.receiverCell a).runState s).2.needs := by
  cases hc : s.needs[a]? with
  | none =>
    simp only [NeedLink.receiverCell, bind_run, get_run, hc]
    exact HeapCore.refl _
  | some cell =>
    cases hrec : cell.receiver with
    | some r0 =>
      rw [receiverCell_recorded a r0 s cell hc hrec]
      exact HeapCore.refl _
    | none =>
      cases hsusp : cell.suspension with
      | expression source caller values =>
        cases hlink : linkEdge? source with
        | none =>
          simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp, hlink]
          exact HeapCore.refl _
        | some pair =>
          obtain ⟨receiver, fallback⟩ := pair
          rw [receiverCell_establishes a s cell source receiver fallback caller values hc hrec hsusp hlink]
          rcases supplyReceiver_heap_core cell.invocation source receiver caller values s with
            ⟨e, he⟩ | ⟨r1, u, hsup, hcore, _⟩
          · rw [he]
            exact HeapCore.refl _
          rw [hsup]
          show HeapCore s.needs (u.needs.modify a _)
          exact hcore.trans (HeapCore.memo _ a _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))
      | ready _ | viewTarget _ =>
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp]
        exact HeapCore.refl _
      | collector slice =>
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp]
        exact HeapCore.refl _
      | applied _ _ _ _ _ =>
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp]
        exact HeapCore.refl _

/-! ## P5 / P7 — the link's two channels share one receiver and one callee cell -/

/-- The link's VALUE is the decoded callee cell's VALUE (CR-14 b). -/
theorem link_value_is_callee_value (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (demand : Nat → EvalM CountedResult) (a : Nat) :
    NeedLink.value classify demand a = (do demand (← NeedLink.decodeCallee classify demand a)) := rfl

/-- The link's CALLABLE is the decoded callee cell's CALLABLE (CR-14 a). -/
theorem link_callable_is_callee_callable (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (demand : Nat → EvalM CountedResult)
    (project : Nat → EvalM (Option Algorithm)) (a : Nat) :
    NeedLink.callable classify demand project a = (do project (← NeedLink.decodeCallee classify demand a)) := rfl

/-- **P5, receiver sharing.** Once link `a`'s receiver cell `r` is recorded and its VALUE has
    completed with call reference `p`, whose callee cell `c` is recorded, decoding the link — by its
    VALUE or by its CALLABLE — reads `r`'s completed outcome and `c` and changes nothing: no
    receiver computation repeats, and both channels reach the SAME callee cell. -/
theorem decoded_link_reuses_receiver (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult)
    (route : NeedPlan.Route) (recur : Nat → EvalM CountedResult)
    (a r p c n : Nat) (s : EvalState) (link receiverCell planCell : NeedCell)
    (hl : s.needs[a]? = some link) (hrec : link.receiver = some r)
    (hr : s.needs[r]? = some receiverCell)
    (hdone : receiverCell.state = .completed (.ok (.callRef p, n)))
    (hp : s.needs[p]? = some planCell) (hcal : planCell.callee = some c) :
    (NeedLink.decodeCallee route.classify (NeedDemand.step ev route recur) a).runState s = (.ok c, s) := by
  simp only [NeedLink.decodeCallee, bind_run, receiverCell_recorded a r s link hl hrec,
    KatLang.NeedControl.Memo.completed_sticky ev route recur r s receiverCell _ hr hdone]
  simp only [EvalOutcome.ofExcept_ok, decodeCallRef, pure_run]
  rw [calleeCell_recorded route.classify p c s planCell hp hcal]

/-- **P7, CALLABLE channel independence.** Once the receiver cell `r` is recorded, the link's
    CALLABLE depends on VALUE demand ONLY at `r`: any two demand functions that agree there give the
    same projection run — so the projection never demands the link's own VALUE nor the callee
    cell's VALUE (unless one of them IS the receiver cell). -/
theorem callable_value_only_at_receiver (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (d1 d2 : Nat → EvalM CountedResult)
    (project : Nat → EvalM (Option Algorithm)) (a r : Nat) (s : EvalState) (link : NeedCell)
    (hl : s.needs[a]? = some link) (hrec : link.receiver = some r)
    (hagree : ∀ t, (d1 r).runState t = (d2 r).runState t) :
    (NeedLink.callable classify d1 project a).runState s = (NeedLink.callable classify d2 project a).runState s := by
  simp only [NeedLink.callable, NeedLink.decodeCallee, bind_run, receiverCell_recorded a r s link hl hrec,
    hagree s]

/-! ## L2 — the typed parameter projection -/

/-- A parameter whose supplied cell's projection FAILS fails with that error and state, whatever its
    kind (`notAnAlgorithm` and `illegalInEval` included): a runtime failure is never absence. -/
theorem parameter_projection_failure_propagates (project : Nat → EvalM (Option Algorithm))
    (x : Ident) (ctx : EvalCtx) (s t : EvalState) (activation : Option ParameterActivation)
    (address : Nat) (e : Error)
    (hact : (capturedParameterActivation? x ctx).runState s = (.ok activation, s))
    (hfind : lookupAssoc x (activation.map ParameterActivation.needs |>.getD ctx.needEnv) = some address)
    (hfail : (project address).runState s = (.error e, t)) :
    (projectParameterWith project x ctx).runState s = (.error e, t) := by
  simp only [projectParameterWith, bind_run, hact, hfind, hfail]

/-- Successful ABSENCE of identity stays absence. -/
theorem parameter_projection_absence (project : Nat → EvalM (Option Algorithm))
    (x : Ident) (ctx : EvalCtx) (s t : EvalState) (activation : Option ParameterActivation)
    (address : Nat)
    (hact : (capturedParameterActivation? x ctx).runState s = (.ok activation, s))
    (hfind : lookupAssoc x (activation.map ParameterActivation.needs |>.getD ctx.needEnv) = some address)
    (hnone : (project address).runState s = (.ok none, t)) :
    (projectParameterWith project x ctx).runState s = (.ok none, t) := by
  simp only [projectParameterWith, bind_run, hact, hfind, hnone]

/-- An identity is passed through unchanged. -/
theorem parameter_projection_identity (project : Nat → EvalM (Option Algorithm))
    (x : Ident) (ctx : EvalCtx) (s t : EvalState) (activation : Option ParameterActivation)
    (address : Nat) (algorithm : Algorithm)
    (hact : (capturedParameterActivation? x ctx).runState s = (.ok activation, s))
    (hfind : lookupAssoc x (activation.map ParameterActivation.needs |>.getD ctx.needEnv) = some address)
    (hsome : (project address).runState s = (.ok (some algorithm), t)) :
    (projectParameterWith project x ctx).runState s = (.ok (some algorithm), t) := by
  simp only [projectParameterWith, bind_run, hact, hfind, hsome]

/-- A parameter with no supplied cell has no identity, and nothing is projected. -/
theorem parameter_without_cell (project : Nat → EvalM (Option Algorithm))
    (x : Ident) (ctx : EvalCtx) (s : EvalState) (activation : Option ParameterActivation)
    (hact : (capturedParameterActivation? x ctx).runState s = (.ok activation, s))
    (hfind : lookupAssoc x (activation.map ParameterActivation.needs |>.getD ctx.needEnv) = none) :
    (projectParameterWith project x ctx).runState s = (.ok none, s) := by
  simp only [projectParameterWith, bind_run, hact, hfind]
  rfl

end KatLang.AlgorithmProjectionLaws
