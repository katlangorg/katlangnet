import KatLangArityLaws.HeapInsertionProbeSettles

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
open KatLang.HeapInsertionProbeSettles (OkPost okPost_pure okPost_error okPost_throw okPost_bind okPost_bind_any
  okPost_withCtx okPost_mapM okPost_forIn deepProps_mem deepExprs_mem Inert inert_cellInputsStep
  inert_noteMemberAccess inert_lookupLexicalPropertyNoted inert_stateFree okPost_attempt)

/-!
# Activation chains: the body dialogues of the alias chase (ledger E-37, December 2026)

`ActivationChainMinting` reduces the public chase association to `DialogueBodyMinted`, a local
obligation for each evaluator body. This module discharges the calls in `dischargedCall` and
identifies the separate endpoint and intermediate-request obligations for the other bodies.

* § 1 gives laws for the combinators `EvaluatorDialogue` builds its witnesses from. Its tactics walk
  an actual witness: `dm_norm` exposes the combinator at the head, `dm_cases` splits the
  discriminant a stuck match waits on (sparse case splits included), and `dm_rec` removes a
  transport along a discriminant equation.
* § 2 states the read-only lookup and navigation contracts once, for every level condition that
  holds at unactivated levels (`LevelNone`). The bound of `HeapInsertionProbeSettles` and the
  minted level of a world are instances. The bound instance of the site-scope contract supplies
  navigation's recorded-chain premise for parameter reads in a minted context.
* § 3 uses `HeapInsertionProbeSettles.Inert` for operations that preserve both the
  activations and need cells, including retained-cell admission and access notes.
* § 4 proves static member navigation (`aliasStepNavigateWith`) for every structure oracle whose
  dialogue satisfies its contract.
* § 5 proves `resolveAliasChase` in every mode and the route probe `aliasStepIsRuntime`.
* § 6 proves both lexical lookups, the counted and prepared body readers, cell projection,
  the intrinsic route and planned-callee normalization. It also proves the bare alias read
  (`aliasValue`) and the publication origin of an alias (`aliasOriginBinding?`), including the
  decoded callee of a `.Algorithm` link.
* § 7 reduces the public chase association and repeat decision to `DialogueBodyMintedRest`.
  The public endpoint follows from the weaker `BodyMintedRest`. Both obligations remain open.
  `family_dispatch_requests` names the family-dispatch request behind a bare alias read.
* § 8 checks ordinary entry, property reads and family dispatch against the actual installers.
  After branch selection the counted reader receives the wired body and context in the world
  extended over the family's parent chain. Concrete controls pin the caller of a parameter row
  and the clause activation, which minting alone does not detect.
-/

namespace KatLang.ActivationChainDialogues

/-! ## 1. Dialogue laws -/

section Laws
variable {α β : Type}


theorem DialogueMinted.lift {Q : MintWorld → α → Prop} {w v : MintWorld} (h : w.Le v) :
    ∀ {d : Dialogue α}, DialogueMinted Q v d → DialogueMinted Q w d
  | .done (_, _), ⟨v', hle, hv, hq⟩ => ⟨v', h.trans hle, hv, hq⟩
  | .ask _ _ _, ⟨v', hle, hv, hc, hk⟩ => ⟨v', h.trans hle, hv, hc, hk⟩

theorem DialogueMinted.conseq {R Q : MintWorld → α → Prop} :
    ∀ {w : MintWorld} {d : Dialogue α}, DialogueMinted R w d →
      (∀ v x, w.Le v → R v x → Q v x) → DialogueMinted Q w d
  | _, .done (_, _), ⟨v, hle, hv, hq⟩, hRQ => ⟨v, hle, hv, fun x hx => hRQ v x hle (hq x hx)⟩
  | _, .ask _ _ _, ⟨v, hle, hv, hc, hk⟩, hRQ => ⟨v, hle, hv, hc, fun u r hvu hu hi hp =>
      DialogueMinted.conseq (hk u r hvu hu hi hp) (fun v' x hle' => hRQ v' x (hle.trans (hvu.trans hle')))⟩

theorem dm_after {R : MintWorld → α → Prop} {Q : MintWorld → β → Prop} :
    ∀ {w : MintWorld} {p : Dialogue α} {d : Answer α → Dialogue β},
    DialogueMinted R w p →
    (∀ v (r : Answer α), w.Le v → MInv v r.2 → (∀ x, r.1 = .ok x → R v x) → DialogueMinted Q v (d r)) →
    DialogueMinted Q w (p.after d)
  | _, .done (out, t), _, ⟨v, hle, hv, hq⟩, hd => DialogueMinted.lift hle (hd v (out, t) hle hv hq)
  | _, .ask _ _ _, _, ⟨v, hle, hv, hc, hk⟩, hd => ⟨v, hle, hv, hc, fun u r hvu hu hi hp =>
      dm_after (hk u r hvu hu hi hp) (fun v' r' hle' => hd v' r' (hle.trans (hvu.trans hle')))⟩

theorem dm_const {m : EvalM α} {Q : MintWorld → α → Prop} {w : MintWorld} {s : EvalState}
    (hs : MInv w s) (h : MSound w m Q) : DialogueMinted Q w ((seq_const m) s).1 := by
  obtain ⟨v, hle, hv, hq⟩ := h s hs
  show DialogueMinted Q w (.done (m.runState s))
  revert hv hq
  cases m.runState s with
  | mk out t => exact fun hv hq => ⟨v, hle, hv, hq⟩

theorem dm_ask {c : EvalCall} {Q : MintWorld → c.Ret → Prop} {w : MintWorld} {s : EvalState}
    (hs : MInv w s) (hc : CallPreM w c) (hq : ∀ u x, w.Le u → CallPostM u c x → Q u x) :
    DialogueMinted Q w ((seq_ask c) s).1 := by
  show DialogueMinted Q w (.ask c s Dialogue.done)
  refine ⟨w, .refl _, hs, hc, fun u r hwu hu _ hp => ?_⟩
  obtain ⟨out, t⟩ := r
  exact ⟨u, .refl _, hu, fun x hx => hq u x hwu (hp x hx)⟩

theorem dm_bind {m : EvalRec → EvalM α} {k : EvalRec → α → EvalM β} {hm : Sequential m}
    {hk : ∀ v, Sequential (fun rec => k rec v)} {R : MintWorld → α → Prop} {Q : MintWorld → β → Prop}
    {w : MintWorld} {s : EvalState}
    (h1 : DialogueMinted R w (hm s).1)
    (h2 : ∀ v x t, w.Le v → MInv v t → R v x → DialogueMinted Q v (hk x t).1) :
    DialogueMinted Q w ((seq_bind m k hm hk) s).1 := by
  unfold seq_bind seq_after
  refine dm_after h1 (fun v r hle hv hq => ?_)
  obtain ⟨out, t⟩ := r
  cases out with
  | error e => exact ⟨v, .refl _, hv, fun _ h => nomatch h⟩
  | ok x => exact h2 v x t hle hv (hq x rfl)

theorem mpr_val {f g : EvalRec → EvalM α} (e : Sequential f = Sequential g) (b : Sequential g) (s : EvalState)
    (hfg : f = g) : ((e.mpr b) s).1 = (b s).1 := by
  subst hfg; rfl

theorem dm_ite {p : Prop} [Decidable p] {x y : EvalRec → EvalM α} {hx : p → Sequential x}
    {hy : ¬ p → Sequential y} {Q : MintWorld → α → Prop} {w : MintWorld} {s : EvalState}
    (h1 : ∀ h : p, DialogueMinted Q w ((hx h) s).1) (h2 : ∀ h : ¬ p, DialogueMinted Q w ((hy h) s).1) :
    DialogueMinted Q w ((seq_ite p x y hx hy) s).1 := by
  unfold seq_ite
  by_cases h : p
  · rw [dite_eq_left_of_eq_true (eq_true h), mpr_val]
    · exact h1 h
    · funext r; exact ite_eq_left_of_eq_true _ _ (eq_true h)
  · rw [dite_eq_right_of_eq_false (eq_false h), mpr_val]
    · exact h2 h
    · funext r; exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem dm_dite {p : Prop} [Decidable p] {x : p → EvalRec → EvalM α} {y : ¬ p → EvalRec → EvalM α}
    {hx : ∀ h, Sequential (x h)} {hy : ∀ h, Sequential (y h)} {Q : MintWorld → α → Prop} {w : MintWorld}
    {s : EvalState}
    (h1 : ∀ h : p, DialogueMinted Q w ((hx h) s).1) (h2 : ∀ h : ¬ p, DialogueMinted Q w ((hy h) s).1) :
    DialogueMinted Q w ((seq_dite p x y hx hy) s).1 := by
  unfold seq_dite
  by_cases h : p
  · rw [dite_eq_left_of_eq_true (eq_true h), mpr_val]
    · exact h1 h
    · funext r; exact dite_eq_left_of_eq_true (eq_true h)
  · rw [dite_eq_right_of_eq_false (eq_false h), mpr_val]
    · exact h2 h
    · funext r; exact dite_eq_right_of_eq_false (eq_false h)

theorem dm_atState {m : EvalRec → EvalM α} {h : Sequential m} {t : EvalState} {Q : MintWorld → α → Prop}
    {w : MintWorld} {s : EvalState} (h1 : DialogueMinted Q w (h t).1) :
    DialogueMinted Q w ((seq_atState m h t) s).1 := h1

theorem dm_attempt {m : EvalRec → EvalM α} {hm : Sequential m} {R : MintWorld → α → Prop}
    {Q : MintWorld → Except Error α → Prop} {w : MintWorld} {s : EvalState}
    (h1 : DialogueMinted R w (hm s).1)
    (hq : ∀ v (o : Except Error α), w.Le v → (∀ x, o = .ok x → R v x) → Q v o) :
    DialogueMinted Q w ((seq_attempt m hm) s).1 := by
  unfold seq_attempt seq_after
  refine dm_after h1 (fun v r hle hv hr => ?_)
  obtain ⟨out, t⟩ := r
  show DialogueMinted Q v (.done (if out.isIncomplete then (.error .fuelExhausted, t) else (.ok out, t)))
  split
  · exact ⟨v, .refl _, hv, fun _ h => nomatch h⟩
  · exact ⟨v, .refl _, hv, fun o ho => by cases ho; exact hq v out hle hr⟩

theorem dm_catch {m : EvalRec → EvalM α} {hdl : EvalRec → Error → EvalM α} {hm : Sequential m}
    {hh : ∀ e, Sequential (fun rec => hdl rec e)} {Q : MintWorld → α → Prop} {w : MintWorld} {s : EvalState}
    (h1 : DialogueMinted Q w (hm s).1)
    (h2 : ∀ v e t, w.Le v → MInv v t → DialogueMinted Q v ((hh e) t).1) :
    DialogueMinted Q w ((seq_catch m hdl hm hh) s).1 := by
  unfold seq_catch seq_after
  refine dm_after h1 (fun v r hle hv hr => ?_)
  obtain ⟨out, t⟩ := r
  cases out with
  | ok x => exact ⟨v, .refl _, hv, fun y hy => by cases hy; exact hr x rfl⟩
  | error e =>
    dsimp only
    split
    · rename_i hi
      simp only [id]
      rw [mpr_val]
      · exact ⟨v, .refl _, hv, fun _ h => nomatch h⟩
      · funext r; simp only [hi, ite_true]
    · rename_i hi
      simp only [id]
      rw [mpr_val]
      · exact h2 v e t hle hv
      · funext r; simp only [hi, ite_false, Bool.false_eq_true]

theorem dm_map {f : α → β} {m : EvalRec → EvalM α} {hm : Sequential m} {R : MintWorld → α → Prop}
    {Q : MintWorld → β → Prop} {w : MintWorld} {s : EvalState}
    (h1 : DialogueMinted R w (hm s).1) (hq : ∀ v x, w.Le v → R v x → Q v (f x)) :
    DialogueMinted Q w ((seq_map f m hm) s).1 :=
  dm_bind h1 (fun v x _ hle hv hr => dm_const hv (MSound.pure _ (hq v x hle hr)))


open Lean Meta Elab Tactic in
/-- Heads at which witness normalization stops. -/
def dmStop (n : Name) : Bool :=
  n == ``seq_const || n == ``seq_ask || n == ``seq_bind || n == ``seq_after || n == ``seq_atState ||
  n == ``seq_attempt || n == ``seq_catch || n == ``seq_map || n == ``seq_ite || n == ``seq_dite ||
  (`KatLang.EvaluatorDialogue.Proofs).isPrefixOf n

open Lean Meta Elab Tactic in
/-- A transport along a discriminant equation applied to its equation and the state, the shape
    `rec_val` reads: not a stuck discriminant, so the alternative it sits in stays open. -/
def dmTransport (e : Lean.Expr) : MetaM Bool := do
  unless e.isAppOf ``Eq.rec && 8 ≤ e.getAppNumArgs && e.getAppNumArgs ≤ 10 do return false
  let args := e.getAppArgs
  unless (← whnf (← inferType args.back!)).isConstOf ``EvalState do return false
  (args.extract 6 (args.size - 1)).allM fun h => do isProp (← inferType h)

/-- The auxiliary case split the match compiler emits for a sparse pattern set. -/
def dmSparse (n : Lean.Name) : Bool :=
  match n with
  | Lean.Name.str _ s => s.startsWith "_sparseCasesOn"
  | _ => false

open Lean Meta Elab Tactic in
partial def dmNormCore (e : Lean.Expr) : MetaM (Lean.Expr × Bool) := do
  let e ← whnfCore e
  let some n := e.getAppFn.constName? | return (e, false)
  if dmStop n then return (e, false)
  if let some (.recInfo _) := (← getEnv).find? n then return (e, !(← dmTransport e))
  let some e' ← unfoldDefinition? e | return (e, false)
  let (r, stuck) ← dmNormCore e'
  -- A matcher, splitter or cast whose discriminant is stuck stays folded.
  let fold := (← getMatcherInfo? n).isSome || n.componentsRev.head? == some `splitter || dmSparse n ||
    n == ``Eq.ndrec || n == ``Eq.mpr || n == ``Eq.mp || n == ``cast
  if stuck && fold then return (e, true)
  return (r, stuck)

open Lean Meta Elab Tactic in
def dmNormWitness (e : Lean.Expr) : MetaM Lean.Expr := return (← dmNormCore e).1

open Lean Meta Elab Tactic in
/-- Expose the combinator at the head of the witness of a `DialogueMinted` goal. -/
elab "dm_norm" : tactic => liftMetaTactic fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr DialogueMinted α Q w d := ty | throwError "expected DialogueMinted"
  let d ← if d.isAppOfArity ``body 2 then (do
      let some d' ← unfoldDefinition? d | throwError "body"
      pure d') else pure d
  let struct? : Option Lean.Expr :=
    if d.isAppOfArity ``Subtype.val 3 then some d.appArg!
    else match d with
      | .proj _ 0 x => some x
      | _ => none
  let some st := struct? | throwError "expected a witness projection, got {d}"
  let st' ← dmNormWitness st
  let d' ← mkAppM ``Subtype.val #[st']
  return [← g.replaceTargetDefEq (mkApp4 (mkConst ``DialogueMinted) α Q w d')]

open Lean Meta Elab Tactic in
/-- Open one helper witness at the head, then normalize. -/
elab "dm_open" : tactic => liftMetaTactic fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr DialogueMinted α Q w d := ty | throwError "expected DialogueMinted"
  let some st := (if d.isAppOfArity ``Subtype.val 3 then some d.appArg! else none) | throwError "expected val"
  let some st1 ← unfoldDefinition? st | throwError "cannot unfold {st.getAppFn}"
  let st' ← dmNormWitness st1
  let d' ← mkAppM ``Subtype.val #[st']
  return [← g.replaceTargetDefEq (mkApp4 (mkConst ``DialogueMinted) α Q w d')]

/-- A transport along a discriminant equation inside a split alternative, read through its
    dialogue: the alternative at the transported premise (the discriminant equation of a selected
    pattern, or the no-match fact of a catch-all). -/
theorem rec_val {X : Type} {a b : X} {P : X → Prop} {f : X → EvalRec → EvalM α}
    (W : P a → Sequential (f a)) (e : a = b) (h : P b) (t : EvalState) :
    ((@Eq.rec X a (fun x _ => P x → Sequential (f x)) W b e) h t).1 = (W (Eq.mpr (congrArg P e) h) t).1 := by
  subst e; rfl

/-- The same with two premises. -/
theorem rec_val2 {X : Type} {a b : X} {P Q : X → Prop} {f : X → EvalRec → EvalM α}
    (W : P a → Q a → Sequential (f a)) (e : a = b) (h : P b) (k : Q b) (t : EvalState) :
    ((@Eq.rec X a (fun x _ => P x → Q x → Sequential (f x)) W b e) h k t).1 =
      (W (Eq.mpr (congrArg P e) h) (Eq.mpr (congrArg Q e) k) t).1 := by
  subst e; rfl

/-- The same with three premises. -/
theorem rec_val3 {X : Type} {a b : X} {P Q R : X → Prop} {f : X → EvalRec → EvalM α}
    (W : P a → Q a → R a → Sequential (f a)) (e : a = b) (h : P b) (k : Q b) (l : R b) (t : EvalState) :
    ((@Eq.rec X a (fun x _ => P x → Q x → R x → Sequential (f x)) W b e) h k l t).1 =
      (W (Eq.mpr (congrArg P e) h) (Eq.mpr (congrArg Q e) k) (Eq.mpr (congrArg R e) l) t).1 := by
  subst e; rfl

open Lean Meta Elab Tactic in
/-- Replace a transport at the head of the witness by its alternative (`rec_val`). -/
elab "dm_rec" : tactic => liftMetaTactic fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr DialogueMinted α Q w d := ty | throwError "expected DialogueMinted"
  let some st := (if d.isAppOfArity ``Subtype.val 3 then some d.appArg! else none) | throwError "expected val"
  let st ← whnfCore st
  unless ← dmTransport st do throwError "no transport at the head"
  let args := st.getAppArgs
  let n := args.size - 7
  let X := args[0]!
  let a := args[1]!
  let motive := args[2]!
  let b := args[4]!
  -- the motive `fun x _ => P₁ x → … → Pₙ x → Sequential (f x)`
  let (f, ps) ← withLocalDeclD `x X fun x => do
    withLocalDeclD `hx (← mkEq a x) fun hx => do
      let mut body ← whnfCore (mkApp2 motive x hx)
      let mut ps : Array Lean.Expr := #[]
      for _ in [0:n] do
        let .forallE _ dom cod _ := body | throwError "unexpected motive {body}"
        if cod.hasLooseBVars then throwError "dependent premise in {body}"
        ps := ps.push (← mkLambdaFVars #[x] dom)
        body ← whnfCore cod
      let cod := body.headBeta
      unless cod.isAppOf ``Sequential do throwError "unexpected codomain {cod}"
      return (← mkLambdaFVars #[x] cod.appArg!, ps)
  let lemma ← match n with
    | 1 => pure ``rec_val
    | 2 => pure ``rec_val2
    | 3 => pure ``rec_val3
    | _ => throwError "transport with {n} premises"
  let eqn ← mkAppOptM lemma (#[none, some X, some a, some b] ++ ps.map some ++
    #[some f, some args[3]!, some args[5]!] ++ (args.extract 6 (6 + n)).map some ++ #[some args[6 + n]!])
  let some (_, _, rhs) := (← inferType eqn).eq? | throwError "bad equation"
  let rhs' ← mkAppM ``Subtype.val #[← dmNormWitness rhs.appArg!]
  let target' := mkApp4 (mkConst ``DialogueMinted) α Q w rhs'
  let g' ← g.replaceTargetEq target' (← mkCongrArg (mkApp3 (mkConst ``DialogueMinted) α Q w) eqn)
  return [g']

open Lean Meta Elab Tactic in
/-- Case on the discriminant a stuck matcher in the witness waits on. Only the matcher's own
    discriminant and equation positions are abstracted, so the case goal is type-correct. -/
def dmCasesCore (hName : Name) : TacticM Unit := do
  let g ← getMainGoal
  let gs ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let_expr DialogueMinted α Q w d := ty | throwError "expected DialogueMinted"
    let st := if d.isAppOfArity ``Subtype.val 3 then d.appArg! else d
    let st ← whnfCore st
    let fn := st.getAppFn
    let args := st.getAppArgs
    let some n := fn.constName? | throwError "no head"
    -- a sparse case split: its major, its `else` alternative, and the equation after its own arguments
    let sparse? : Option (Nat × Nat × Nat × Nat) ← if dmSparse n then (do
        let info ← getConstInfo n
        forallTelescopeReducing info.type fun xs body => do
          let some mi := xs.findIdx? (· == body.getAppFn) | throwError "sparse motive"
          let some ji := xs.findIdx? (· == body.appArg!) | throwError "sparse major"
          pure (some (mi, ji, xs.size - 1, xs.size))) else pure none
    let (j, k) ← if let some (_, ji, _, ki) := sparse? then pure (ji, ki) else do
      let info? ← do
        if let some i ← getMatcherInfo? n then pure (some i)
        else if !n.isAnonymous && n.componentsRev.head? == some `splitter then
          getMatcherInfo? ((privateToUserName? n.getPrefix).getD n.getPrefix)
        else pure none
      if let some info := info? then
        let mut j? : Option Nat := none
        for i in [info.getFirstDiscrPos : info.getFirstDiscrPos + info.numDiscrs] do
          if j?.isNone then
            if !(← isConstructorApp (← whnf args[i]!)) then j? := some i
        let some j := j? | throwError "no stuck discriminant"
        pure (j, info.getFirstAltPos + info.numAlts)
      else if let some (.recInfo r) := (← getEnv).find? n then
        pure (r.getMajorIdx, r.getMajorIdx + 1)
      else throwError "head {n} is no matcher or recursor"
    let D := args[j]!
    let X ← inferType D
    let hasEq ← if k < args.size then isDefEq (← inferType args[k]!) (← mkEq D D) else pure false
    let gTy ← withLocalDeclD `dm_x X fun x => do
      withLocalDeclD hName (← mkEq D x) fun hx => do
        let args' := args.set! j x
        let mut args' := if hasEq then args'.set! k hx else args'
        if let some (mi, _, ei, _) := sparse? then
          -- the `else` alternative at the abstracted major: its premise read back at `D`, its answer
          -- transported along the equation
          let motiveArg := args[mi]!
          let elseTy ← whnf (← inferType args[ei]!)
          let .forallE nb hnbTyD _ _ := elseTy | throwError "sparse else {elseTy}"
          let hnbTy := (← kabstract hnbTyD D).instantiate1 x
          let else' ← withLocalDeclD nb hnbTy fun hnb => do
            let pLam ← withLocalDeclD `y X fun y => do
              mkLambdaFVars #[y] ((← kabstract hnbTyD D).instantiate1 y)
            let pD ← mkAppM ``Eq.mpr #[← mkCongrArg pLam hx, hnb]
            let recMotive ← withLocalDeclD `y X fun y => do
              withLocalDeclD `hy (← mkEq D y) fun hy => mkLambdaFVars #[y, hy] (mkApp motiveArg y)
            mkLambdaFVars #[hnb] (← mkEqRec recMotive (mkApp args[ei]! pD) hx)
          args' := args'.set! ei else'
        let d' ← mkAppM ``Subtype.val #[mkAppN fn args']
        mkForallFVars #[x, hx] (mkApp4 (mkConst ``DialogueMinted) α Q w d')
    let g' ← mkFreshExprSyntheticOpaqueMVar gTy (← g.getTag)
    g.assign (mkApp2 g' D (← mkEqRefl D))
    let (xs, g'') ← g'.mvarId!.introN 2 [`dm_x, hName]
    let subs ← g''.cases xs[0]!
    let mut res : List MVarId := []
    for sg in subs do
      let mut cur := sg.mvarId
      if D.isFVar then
        -- the equation is the last hypothesis; substitute the variable discriminant away
        let h ← cur.withContext do
          let lctx ← getLCtx
          pure (lctx.lastDecl.map (·.fvarId))
        if let some h := h then
          try cur := (← substCore cur h (symm := false) (tryToSkip := true)).2 catch _ => pure ()
      res := res ++ [cur]
    pure res
  let mut out : List MVarId := []
  for g in gs do
    setGoals [g]
    try evalTactic (← `(tactic| dm_norm)) catch _ => pure ()
    try evalTactic (← `(tactic| repeat dm_rec)) catch _ => pure ()
    out := out ++ (← getGoals)
  setGoals out

open Lean Meta Elab Tactic in
elab "dm_cases" h:(ident)? : tactic => dmCasesCore (h.map (·.getId) |>.getD `dm_h)


end Laws

/-! ## 2. Leaf contracts at every level condition that unactivated levels satisfy -/

/-- A level condition every unactivated level satisfies. -/
class LevelNone (c : LevelCond) : Prop where
  none : ∀ parent, c parent none

instance (w : MintWorld) : LevelNone (mintedLevel w) := ⟨mintedLevel_none w⟩
instance (top : Nat) : LevelNone (HeapInsertionProbeSettles.boundLevel top) :=
  ⟨HeapInsertionProbeSettles.boundLevel_none top⟩

/-- A context whose call stack and head scope satisfy the condition at every depth. -/
def DCtx (c : LevelCond) (ctx : EvalCtx) : Prop :=
  (∀ a ∈ ctx.callStack, deepAlg c a) ∧ deepOptScope c ctx.headScope

/-- A selected binding: its owner, its declaration and its wired algorithm. -/
def DRes (c : LevelCond) (r : ResolvedProperty) : Prop :=
  deepAlg c r.owner ∧ deepProp c r.binding ∧ deepAlg c r.alg

section Levels

variable {c : LevelCond}

theorem DAlg.parent {a : Algorithm} (h : deepAlg c a) : deepOptScope c a.parent := by
  cases a <;> first | exact trivial | exact h.1
theorem DAlg.opens {a : Algorithm} (h : deepAlg c a) : deepExprs c a.opens := by
  cases a <;> first | exact trivial | exact h.2.1
theorem DAlg.props {a : Algorithm} (h : deepAlg c a) : deepProps c a.props := by
  cases a with
  | mk => exact h.2.2.1
  | builtin => exact trivial
  | conditional => exact trivial
  | alias => exact h.2.2.1
theorem DAlg.output {a : Algorithm} (h : deepAlg c a) : deepExprs c a.output := by
  cases a with
  | mk => exact h.2.2.2
  | builtin => exact trivial
  | conditional => exact trivial
  | alias => exact ⟨h.2.2.2, trivial⟩
theorem DAlg.branches {a : Algorithm} (h : deepAlg c a) : deepBranches c a.branches := by
  cases a with
  | conditional => exact h.2.2
  | _ => exact trivial

theorem asScopeCtx_deep [LevelNone c] {a : Algorithm} (h : deepAlg c a) : deepScope c a.asScopeCtx :=
  ⟨(DAlg.parent h), (DAlg.opens h), (DAlg.props h), (DAlg.output h), (DAlg.branches h), LevelNone.none _⟩

theorem childOf_deep [LevelNone c] {a child : Algorithm} (ha : deepAlg c a) (hc : deepAlg c child) : deepAlg c (a.childOf child) :=
  withParent_deep (asScopeCtx_deep ha) hc

theorem activeDeclaration?_deep (required : ScopeCtx) :
    ∀ {level : Option ScopeCtx}, deepOptScope c level → ∀ x, activeDeclaration? required level = some x →
      deepScope c x
  | none, _, _, hx => by simp [activeDeclaration?] at hx
  | some (.mk parent ps op props out branches activation id), h, x, hx => by
      simp only [activeDeclaration?] at hx
      split at hx
      · cases hx; exact h
      · exact activeDeclaration?_deep required h.1 x hx

theorem activatedDeclaration?_deep (required : ScopeCtx) :
    ∀ {level : Option ScopeCtx}, deepOptScope c level → ∀ x, activatedDeclaration? required level = some x →
      deepScope c x
  | none, _, _, hx => by simp [activatedDeclaration?] at hx
  | some (.mk parent ps op props out branches activation id), h, x, hx => by
      simp only [activatedDeclaration?] at hx
      split at hx
      · cases hx; exact h
      · exact activatedDeclaration?_deep required h.1 x hx

theorem anchorChain_deep [LevelNone c] {site : Option ScopeCtx} (hsite : deepOptScope c site) :
    ∀ {chain : Option ScopeCtx}, deepOptScope c chain → deepOptScope c (anchorChain site chain)
  | none, _ => by rw [anchorChain]; exact trivial
  | some (.mk parent ps op props out branches activation id), h => by
      unfold anchorChain
      split
      · exact h
      · rename_i hkeep
        split
        · rename_i active hact
          exact activatedDeclaration?_deep _ hsite active hact
        · have hnone : activation = none := by
            cases activation with
            | none => rfl
            | some _ => simp at hkeep
          subst hnone
          exact ⟨anchorChain_deep hsite h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, LevelNone.none _⟩

theorem siteScope?_deep [LevelNone c] {ctx : EvalCtx} (hc : DCtx c ctx) : deepOptScope c (siteScope? ctx) := by
  unfold siteScope?
  cases hh : ctx.headScope with
  | some s => have := hc.2; rw [hh] at this; exact this
  | none =>
    simp only [Option.orElse]
    cases hs : ctx.callStack with
    | nil => simp only [EvalCtx.head?, hs, List.head?_nil, Option.map_none]; exact trivial
    | cons a rest =>
      simp only [EvalCtx.head?, hs, List.head?_cons, Option.map_some]
      exact asScopeCtx_deep (hc.1 a (by rw [hs]; exact List.mem_cons_self))

theorem scopeInContext_deep [LevelNone c] {a : Algorithm} {ctx : EvalCtx} (ha : deepAlg c a) (hc : DCtx c ctx) :
    deepScope c (scopeInContext a ctx) := by
  unfold scopeInContext
  simp only
  split
  · exact asScopeCtx_deep ha
  · split
    · rename_i active hact
      exact activeDeclaration?_deep _ (siteScope?_deep hc) active hact
    · exact ⟨anchorChain_deep (siteScope?_deep hc) (DAlg.parent ha), (DAlg.opens ha), (DAlg.props ha), (DAlg.output ha), (DAlg.branches ha),
        LevelNone.none _⟩

theorem childOfInContext_deep [LevelNone c] {parent child : Algorithm} {ctx : EvalCtx} (hp : deepAlg c parent)
    (hch : deepAlg c child) (hc : DCtx c ctx) : deepAlg c (childOfInContext parent child ctx) :=
  withParent_deep (scopeInContext_deep hp hc) hch

theorem wireToCaller_deep [LevelNone c] {ctx : EvalCtx} {a : Algorithm} (hc : DCtx c ctx) (ha : deepAlg c a) :
    deepAlg c (wireToCaller ctx a) := by
  unfold wireToCaller
  split
  · rename_i caller hcaller
    have hmem : caller ∈ ctx.callStack := by
      cases hs : ctx.callStack with
      | nil => rw [hs] at hcaller; simp at hcaller
      | cons x rest => rw [hs] at hcaller; simp at hcaller; subst hcaller; exact List.mem_cons_self
    exact childOfInContext_deep (hc.1 caller hmem) ha hc
  · exact ha


theorem push_deep {a : Algorithm} {ctx : EvalCtx} (ha : deepAlg c a) (hc : DCtx c ctx) : DCtx c (ctx.push a) := by
  refine ⟨fun x hx => ?_, trivial⟩
  simp only [EvalCtx.push, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ha
  · exact hc.1 x hx

theorem openContext_deep [LevelNone c] {a : Algorithm} {ctx : EvalCtx} (ha : deepAlg c a) (hc : DCtx c ctx) :
    DCtx c { ctx.push a with headScope := some (scopeInContext a ctx) } :=
  ⟨(push_deep ha hc).1, scopeInContext_deep ha hc⟩

end Levels

/-! ### Static selection keeps the level condition -/

section Static

variable {c : LevelCond}

/-- A member a property list declares satisfies the condition with the list. -/
theorem deep_find {ps : List PropDef} {p : PropDef} {q : PropDef → Bool} (hps : deepProps c ps)
    (h : ps.find? q = some p) : deepAlg c p.alg :=
  deepProps_mem hps (List.mem_of_find?_eq_some h)

theorem deep_lookupPropDefAny {a : Algorithm} {k : Ident} {p : PropDef} (ha : deepAlg c a)
    (h : a.lookupPropDefAny? k = some p) : deepAlg c p.alg :=
  deep_find (DAlg.props ha) h

theorem deep_lookupPropDefPublic {a : Algorithm} {k : Ident} {p : PropDef} (ha : deepAlg c a)
    (h : a.lookupPropDefPublic? k = some p) : deepAlg c p.alg :=
  deep_find (DAlg.props ha) h

theorem deep_lookupPublicProp {a : Algorithm} {k : Ident} {r : Algorithm} (ha : deepAlg c a)
    (h : a.lookupPublicProp k = some r) : deepAlg c r := by
  unfold Algorithm.lookupPublicProp lookupPropPublic at h
  cases hp : KatLang.lookupPropDefPublic? a.props k with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    cases h
    exact deep_find (DAlg.props ha) hp

theorem deep_lookupProp {a : Algorithm} {k : Ident} {r : Algorithm} (ha : deepAlg c a)
    (h : a.lookupProp k = some r) : deepAlg c r := by
  unfold Algorithm.lookupProp lookupPropAny at h
  cases hp : KatLang.lookupPropDefAny? a.props k with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    cases h
    exact deep_find (DAlg.props ha) hp

/-- The level the structural parent walk returns is a level of the chain, so it satisfies the condition with it, and
    so does the member it declares. -/
theorem deep_parentProperty {name : Ident} :
    ∀ {sc : ScopeCtx} {level : ScopeCtx} {prop : PropDef}, deepScope c sc →
      parentProperty? sc name = some (level, prop) →
      deepScope c level ∧ deepAlg c prop.alg
  | .mk parent ps op props out br act id, level, prop, h, hp => by
    unfold parentProperty? at hp
    cases hf : KatLang.lookupPropDefAny? (ScopeCtx.props (.mk parent ps op props out br act id)) name with
    | some p =>
      rw [hf] at hp
      cases hp
      exact ⟨h, deep_find h.2.2.1 hf⟩
    | none =>
      rw [hf] at hp
      cases parent with
      | none => cases hp
      | some sc' => exact deep_parentProperty h.1 hp

theorem deep_lookupInParentsDirect {sc : ScopeCtx} {name : Ident} {r : Algorithm} (h : deepScope c sc)
    (hr : lookupInParentsDirect sc name = some r) : deepAlg c r := by
  unfold lookupInParentsDirect at hr
  cases hp : parentProperty? sc name with
  | none => rw [hp] at hr; cases hr
  | some lp =>
    obtain ⟨level, prop⟩ := lp
    rw [hp] at hr
    cases hr
    obtain ⟨hl, hprop⟩ := deep_parentProperty h hp
    exact withParent_deep hl hprop

theorem deep_lookupLexicalDirect [LevelNone c] {a : Algorithm} {name : Ident} {r : Algorithm} (ha : deepAlg c a)
    (hr : lookupLexicalDirect a name = some r) : deepAlg c r := by
  unfold lookupLexicalDirect at hr
  cases hp : a.lookupProp name with
  | some child =>
    rw [hp] at hr
    cases hr
    exact childOf_deep ha (deep_lookupProp ha hp)
  | none =>
    rw [hp] at hr
    cases hpa : Algorithm.parent a with
    | none => rw [hpa] at hr; cases hr
    | some sc =>
      rw [hpa] at hr
      have hsc : deepScope c sc := by have := (DAlg.parent ha); rw [hpa] at this; exact this
      exact deep_lookupInParentsDirect hsc hr


theorem deep_forOpens {sc : ScopeCtx} (h : deepScope c sc) : deepAlg c (Algorithm.forOpens sc) := by
  obtain ⟨parent, ps, op, props, out, br, act, id⟩ := sc
  exact ⟨h, h.2.1, trivial, trivial⟩

/-- The head of a static path is a part of the path. -/

theorem deep_staticAliasPath_head : ∀ {e head : Expr} {steps : List Ident}, deepExpr c e →
    Expr.staticAliasPath? e = some (head, steps) → deepExpr c head
  | .resolve n, head, steps, _, h => by
    rw [Expr.staticAliasPath?.eq_1] at h
    cases h
    trivial
  | .dotMember receiver m fb none, head, steps, he, h => by
    by_cases hb : ∃ block, receiver = .algorithmExpr block
    · obtain ⟨block, rfl⟩ := hb
      rw [Expr.staticAliasPath?.eq_2] at h
      cases h
      exact he.1
    · rw [Expr.staticAliasPath?.eq_3 _ _ _ (fun block hr => hb ⟨block, hr⟩)] at h
      cases hr : Expr.staticAliasPath? receiver with
      | none => rw [hr] at h; cases h
      | some p =>
        obtain ⟨head', steps'⟩ := p
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact deep_staticAliasPath_head he.1 hr
  | .param _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .num _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .stringLiteral _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .boolLiteral _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .unary _ _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .binary _ _ _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .comparison _ _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .index _ _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .sequenceConstruct _ _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .emptySequence _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .sequenceSpread _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .listLiteral _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .algorithmExpr _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .capture _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .call _ _, _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h
  | .dotMember _ _ _ (some _), _, _, _, h => by rw [Expr.staticAliasPath?.eq_def] at h; cases h

theorem deep_wireOpenBlockToGlobalScope [LevelNone c] {ctx : EvalCtx} {a : Algorithm} (hc : DCtx c ctx) (ha : deepAlg c a) :
    deepAlg c (wireOpenBlockToGlobalScope ctx a) := by
  unfold wireOpenBlockToGlobalScope
  split
  · rename_i g _ hg
    have hmem : g ∈ ctx.callStack := List.mem_reverse.mp (List.mem_of_mem_head? hg)
    exact childOf_deep (hc.1 g hmem) ha
  · exact ha

/-! ### The `open` walk -/

theorem gPost_openNavigateWith [LevelNone c] (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission)) {ctx : EvalCtx}
    (hc : DCtx c ctx) (hs : ∀ v, deepAlg c v → OkPost (structureOf v) (fun r => deepAlg c r.1))
    (notStatic : Error) :
    ∀ (steps : List Ident) (value : Algorithm) (rn : String), deepAlg c value →
      OkPost (openNavigateWith structureOf ctx notStatic value rn steps) (fun r => ∀ v, r.1 = some v → deepAlg c v)
  | [], value, rn, hv => by
    unfold openNavigateWith
    exact okPost_pure (fun v h => by cases h; exact hv)
  | member :: rest, value, rn, hv => by
    unfold openNavigateWith
    refine okPost_bind (hs value hv) (fun r hr => ?_)
    obtain ⟨receiver, walked⟩ := r
    dsimp only at hr ⊢
    cases hp : Algorithm.lookupPropDefAny? receiver member with
    | some prop =>
      dsimp only
      -- A member the receiver declares twice is refused (`memberDuplicate?`).
      cases memberDuplicate? receiver member with
      | some duplicate => exact okPost_error _
      | none =>
      dsimp only
      cases admitMember? ctx receiver prop with
      | none => exact okPost_error _
      | some reads =>
        dsimp only
        refine okPost_bind (gPost_openNavigateWith structureOf hc hs notStatic rest _ _
          (childOfInContext_deep hr (deep_lookupPropDefAny hr hp) hc)) (fun r hr' => ?_)
        obtain ⟨endpoint, later⟩ := r
        exact okPost_pure hr'
    | none =>
      dsimp only
      split
      · exact okPost_pure (fun v h => by cases h)
      · split
        · exact okPost_error _
        · exact okPost_error _

theorem gPost_error_bind {α β : Type} {f : α → EvalM β} {P : β → Prop} (e : Error) :
    OkPost (EvalM.error e >>= f) P :=
  okPost_bind (Q := fun _ => False) (okPost_error e) (fun _ h => h.elim)

theorem gPost_openStructure [LevelNone c] {ctx : EvalCtx} (hc : DCtx c ctx) :
    ∀ (fuel : Nat) (a : Algorithm), deepAlg c a → OkPost (openStructure fuel ctx a) (fun r => deepAlg c r.1)
  | 0, a, ha => by
    simp only [openStructure]
    split
    · exact okPost_error _
    · exact okPost_pure ha
  | Nat.succ fuel, a, ha => by
    simp only [openStructure]
    split
    · rename_i target id
      cases hp : Expr.staticAliasPath? target with
      | none => exact okPost_pure ha
      | some p =>
        obtain ⟨head, steps⟩ := p
        have hhead : deepExpr c head := deep_staticAliasPath_head ha.2.2.2 hp
        dsimp only
        have tail : ∀ start, deepAlg c start →
            OkPost (openNavigateWith (fun value => openStructure fuel ctx value) ctx
              (Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName target))) start (openExprName head)
              steps) (fun r => ∀ v, r.1 = some v → deepAlg c v) :=
          fun start hstart => gPost_openNavigateWith _ hc (fun v hv => gPost_openStructure hc fuel v hv) _ steps
            start _ hstart
        split
        · rename_i name
          split
          · rename_i found hfound
            split
            · exact gPost_error_bind _
            · refine okPost_bind (okPost_pure (deep_lookupLexicalDirect ha hfound)) (fun start hstart => ?_)
              refine okPost_bind (tail start hstart) (fun r hr => ?_)
              obtain ⟨endpoint, walked⟩ := r
              cases endpoint with
              | none => exact okPost_pure ha
              | some value =>
                exact okPost_bind (gPost_openStructure hc fuel value (hr value rfl)) (fun r' hr' => okPost_pure hr')
          · exact gPost_error_bind _
        · rename_i block
          refine okPost_bind (okPost_pure (childOfInContext_deep ha hhead hc)) (fun start hstart => ?_)
          refine okPost_bind (tail start hstart) (fun r hr => ?_)
          obtain ⟨endpoint, walked⟩ := r
          cases endpoint with
          | none => exact okPost_pure ha
          | some value =>
            exact okPost_bind (gPost_openStructure hc fuel value (hr value rfl)) (fun r' hr' => okPost_pure hr')
        · exact gPost_error_bind _
    · exact okPost_pure ha

theorem gPost_resolveAlgForOpen [LevelNone c] {ctx : EvalCtx} (hc : DCtx c ctx) :
    ∀ (e : Expr), deepExpr c e → OkPost (resolveAlgForOpen e ctx) (fun r => deepAlg c r.1)
  | .algorithmExpr a, he => by
    unfold resolveAlgForOpen
    exact okPost_pure (deep_wireOpenBlockToGlobalScope hc he)
  | .capture _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .resolve n, _ => by
    unfold resolveAlgForOpen
    split
    · rename_i a rest hs
      have ha : deepAlg c a := hc.1 a (by rw [hs]; exact List.mem_cons_self)
      cases hl : lookupInParentsDirect (scopeInContext a ctx) n with
      | some r =>
        dsimp only
        split
        · exact okPost_error _
        · exact okPost_pure (deep_lookupInParentsDirect (scopeInContext_deep ha hc) hl)
      | none => exact okPost_error _
    · exact okPost_error _
  | .dotMember o n fb none, he => by
    unfold resolveAlgForOpen
    refine okPost_bind (gPost_resolveAlgForOpen hc o he.1) (fun r hr => ?_)
    obtain ⟨receiver, path⟩ := r
    dsimp only at hr ⊢
    refine okPost_bind (gPost_openStructure hc _ receiver hr) (fun r' hr' => ?_)
    obtain ⟨a, crossed⟩ := r'
    dsimp only at hr' ⊢
    cases hp : Algorithm.lookupPropDefAny? a n with
    | some p =>
      dsimp only
      -- A member the receiver declares twice is refused (`memberDuplicate?`).
      cases memberDuplicate? a n with
      | some duplicate => exact okPost_error _
      | none =>
      dsimp only
      split
      · exact okPost_error _
      · split
        · exact okPost_error _
        · cases admitMember? ctx a p with
          | none => exact okPost_error _
          | some reads =>
            dsimp only
            cases hpub : Algorithm.lookupPublicProp a n with
            | some publicAlg =>
              exact okPost_pure (childOfInContext_deep hr' (deep_lookupPublicProp hr' hpub) hc)
            | none => exact okPost_error _
    | none =>
      dsimp only
      split
      · exact okPost_error _
      · exact okPost_error _
  | .param _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .num _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .stringLiteral _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .boolLiteral _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .unary _ _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .binary _ _ _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .comparison _ _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .index _ _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .sequenceConstruct _ _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .emptySequence _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .sequenceSpread _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .listLiteral _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .call _ _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .dotMember _ _ _ (some _), _ => by unfold resolveAlgForOpen; exact okPost_throw _

theorem gPost_resolveOpen [LevelNone c] {ctx : EvalCtx} (hc : DCtx c ctx) (e : Expr) (he : deepExpr c e) :
    OkPost (resolveOpen e ctx) (fun r => deepAlg c r.1) := by
  unfold resolveOpen
  split
  · exact okPost_error _
  · refine okPost_bind (gPost_resolveAlgForOpen hc e he) (fun r hr => ?_)
    obtain ⟨target, path⟩ := r
    dsimp only at hr ⊢
    refine okPost_bind (gPost_openStructure hc _ target hr) (fun r' hr' => ?_)
    obtain ⟨provider, crossed⟩ := r'
    dsimp only at hr' ⊢
    split
    · exact okPost_error _
    · split
      · exact okPost_error _
      · exact okPost_pure hr'

/-- The providers of a level's opens: each one a resolved target. -/
theorem gPost_resolveAllOpens [LevelNone c] {a : Algorithm} {ctx : EvalCtx} (ha : deepAlg c a) (hc : DCtx c ctx) :
    OkPost (resolveAllOpens a ctx) (fun r => ∀ p ∈ r.1, deepAlg c p.lib) := by
  unfold resolveAllOpens
  have htag : ∀ x ∈ List.mapIdx (fun idx e =>
      ((match e.openTargetHead with
        | Expr.algorithmExpr _ => toString "(inline#" ++ toString idx ++ toString ")"
        | Expr.capture _ => toString "(inline#" ++ toString idx ++ toString ")"
        | _ => openExprName e), e)) a.opens, deepExpr c x.2 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    exact deepExprs_mem (DAlg.opens ha) (List.getElem_mem hi)
  refine okPost_bind (Q := fun st : List String × List (String × Expr) => ∀ x ∈ st.2, deepExpr c x.2)
    (okPost_forIn _ _ _ (fun st : List String × List (String × Expr) => ∀ x ∈ st.2, deepExpr c x.2)
      (fun _ h => nomatch h) ?_) (fun st hst => ?_)
  · intro x hx st hst
    obtain ⟨k, e⟩ := x
    dsimp only
    split
    · refine okPost_pure (fun y hy => ?_)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact htag _ hx
      · exact hst y hy
    · exact okPost_pure hst
  · dsimp only
    have hacc : ∀ x ∈ st.2.reverse, deepExpr c x.2 := fun x hx => hst x (List.mem_reverse.mp hx)
    refine okPost_bind_any (fun _ => ?_)
    refine okPost_bind (okPost_mapM (Q := fun x : String × Expr => deepExpr c x.2)
      (P := fun y : ResolvedOpen × List OpenAdmission => deepAlg c y.1.lib) hacc (fun x hx => ?_))
      (fun resolved hres => ?_)
    · obtain ⟨key, e⟩ := x
      refine okPost_bind (okPost_withCtx _ (gPost_resolveOpen hc e hx)) (fun r hr => ?_)
      obtain ⟨lib, admissions⟩ := r
      exact okPost_pure (P := fun y : ResolvedOpen × List OpenAdmission => deepAlg c y.1.lib) hr
    · refine okPost_pure (fun p hp => ?_)
      dsimp only at hp
      have hfold : ∀ (xs acc : List ResolvedOpen), (∀ q ∈ acc, deepAlg c q.lib) →
          (∀ q ∈ xs, deepAlg c q.lib) →
          ∀ q ∈ xs.foldl (fun providers r =>
            if (r.lib.declarationId.isSome && providers.any fun p => sameRepeatedCallableIdentity p.lib r.lib) = true
            then providers else providers ++ [r]) acc, deepAlg c q.lib := by
        intro xs
        induction xs with
        | nil => intro acc hacc _ q hq; exact hacc q hq
        | cons x xs ih =>
          intro acc hacc hxs q hq
          rw [List.foldl_cons] at hq
          refine ih _ ?_ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) q hq
          split
          · exact hacc
          · intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hacc q hq
            · rw [List.mem_singleton] at hq
              subst hq
              exact hxs _ List.mem_cons_self
      refine hfold _ [] (fun _ h => nomatch h) (fun q hq => ?_) p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact hres y hy

end Static

/-! ### Selected bindings: owner, declaration and wired algorithm -/

section Resolved

variable {c : LevelCond}


theorem deepProp_of_alg {p : PropDef} (h : deepAlg c p.alg) : deepProp c p := by
  obtain ⟨_, a, _, _, _, _⟩ := p
  exact h


theorem dres_lookupInParentsStructuralProperty {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : deepScope c sc) (hr : lookupInParentsStructuralProperty sc name = some r) : DRes c r := by
  unfold lookupInParentsStructuralProperty at hr
  cases hp : parentProperty? sc name with
  | none => rw [hp] at hr; cases hr
  | some lp =>
    obtain ⟨level, prop⟩ := lp
    rw [hp] at hr
    cases hr
    obtain ⟨hl, hprop⟩ := deep_parentProperty h hp
    refine ⟨?_, deepProp_of_alg hprop, withParent_deep hl hprop⟩
    obtain ⟨parent, params, opens, props, output, br, act, id⟩ := level
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩

theorem dPost_lookupOpenProperties [LevelNone c] {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : deepAlg c a)
    (hc : DCtx c ctx) :
    OkPost (lookupOpenProperties a name ctx) (fun r => ∀ p, r.1 = some p → DRes c p) := by
  unfold lookupOpenProperties
  refine okPost_bind (gPost_resolveAllOpens ha (openContext_deep ha hc)) (fun r hr => ?_)
  obtain ⟨resolvedOpens, admissions⟩ := r
  refine okPost_bind (Q := fun hits : List OpenPropertyHit => ∀ h ∈ hits, DRes c h.property)
    (okPost_forIn _ _ _ _ (fun _ h => nomatch h) ?_) (fun hits hh => ?_)
  · intro ri hri hits hhits
    dsimp only
    split
    · rename_i prop hprop
      refine okPost_pure (fun h hh => ?_)
      rcases List.mem_cons.mp hh with rfl | hh
      · have hp := deep_lookupPropDefPublic (hr ri hri) hprop
        exact ⟨hr ri hri, deepProp_of_alg hp, childOfInContext_deep (hr ri hri) hp hc⟩
      · exact hhits h hh
    · exact okPost_pure hhits
  · dsimp only
    split
    · refine okPost_pure ?_
      intro p hp
      cases hp
    · rename_i h heq
      have hmem : h ∈ hits := List.mem_reverse.mp (by rw [heq]; exact List.mem_cons_self)
      split
      · refine okPost_pure ?_
        intro p hp
        cases hp
        exact hh h hmem
      · exact okPost_error _
    · exact okPost_error _

theorem dPost_lookupOpenPropertiesInParentChain [LevelNone c] {name : Ident} {ctx : EvalCtx} (hc : DCtx c ctx) :
    ∀ (sc : ScopeCtx), deepScope c sc →
      OkPost (lookupOpenPropertiesInParentChain sc name ctx) (fun r => ∀ p, r.1 = some p → DRes c p)
  | .mk parent ps op props out br act id, h => by
    unfold lookupOpenPropertiesInParentChain
    refine okPost_bind (dPost_lookupOpenProperties (deep_forOpens h) hc) (fun r hr => ?_)
    obtain ⟨found, level⟩ := r
    cases found with
    | some r' => exact okPost_pure hr
    | none =>
      dsimp only
      cases parent with
      | none => exact okPost_pure (fun p hp => by cases hp)
      | some sc' =>
        dsimp only
        refine okPost_bind (dPost_lookupOpenPropertiesInParentChain hc sc' h.1) (fun r' hr' => ?_)
        obtain ⟨found', later⟩ := r'
        exact okPost_pure hr'

theorem dPost_lookupOpenPropertiesInChain [LevelNone c] {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : deepAlg c a)
    (hc : DCtx c ctx) :
    OkPost (lookupOpenPropertiesInChain a name ctx) (fun r => ∀ p, r = some p → DRes c p) := by
  unfold lookupOpenPropertiesInChain
  refine okPost_bind (dPost_lookupOpenProperties ha hc) (fun r hr => ?_)
  obtain ⟨found, level⟩ := r
  cases found with
  | some r' => exact okPost_pure (fun p hp => by cases hp; exact hr r' rfl)
  | none =>
    dsimp only
    cases hpa : Algorithm.parent a with
    | none => exact okPost_pure (fun p hp => by cases hp)
    | some sc =>
      dsimp only
      have hsc : deepScope c sc := by have := DAlg.parent ha; rw [hpa] at this; exact this
      refine okPost_bind (dPost_lookupOpenPropertiesInParentChain hc sc hsc) (fun r' hr' => ?_)
      obtain ⟨found', later⟩ := r'
      cases found' with
      | some r'' => exact okPost_pure (fun p hp => by cases hp; exact hr' r'' rfl)
      | none => exact okPost_pure (fun p hp => by cases hp)

/-- **THE LEXICAL SELECTION** wires its owner, declaration and algorithm within the condition of the
    head and the context: a local member, an enclosing level's member, a member an `open` provides. -/
theorem dPost_lookupLexicalPropertyRaw [LevelNone c] {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : deepAlg c a)
    (hc : DCtx c ctx) : OkPost (lookupLexicalPropertyRaw a name ctx) (DRes c) := by
  unfold lookupLexicalPropertyRaw
  cases hp : Algorithm.lookupPropDefAny? a name with
  | some prop =>
    have hprop := deep_lookupPropDefAny ha hp
    exact okPost_pure ⟨ha, deepProp_of_alg hprop, childOfInContext_deep ha hprop hc⟩
  | none =>
    dsimp only
    cases hpa : Algorithm.parent a with
    | some sc =>
      dsimp only
      have hsc : deepScope c sc := by have := DAlg.parent ha; rw [hpa] at this; exact this
      cases hl : lookupInParentsStructuralProperty sc name with
      | some r =>
        dsimp only
        split
        · exact okPost_error _
        · exact okPost_pure (dres_lookupInParentsStructuralProperty hsc hl)
      | none =>
        dsimp only
        refine okPost_bind (dPost_lookupOpenPropertiesInChain ha hc) (fun r hr => ?_)
        cases r with
        | some r' => exact okPost_pure (hr r' rfl)
        | none => exact okPost_error _
    | none =>
      dsimp only
      refine okPost_bind (dPost_lookupOpenPropertiesInChain ha hc) (fun r hr => ?_)
      cases r with
      | some r' => exact okPost_pure (hr r' rfl)
      | none => exact okPost_error _

theorem dPost_lookupLexicalPropertyNoted [LevelNone c] {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : deepAlg c a)
    (hc : DCtx c ctx) : OkPost (lookupLexicalPropertyNoted a name ctx) (DRes c) := by
  unfold lookupLexicalPropertyNoted
  refine okPost_bind (dPost_lookupLexicalPropertyRaw ha hc) (fun r hr => ?_)
  exact okPost_bind_any (fun _ => okPost_pure hr)

theorem gPost_aliasStepNavigate [LevelNone c] (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm)) {stepCtx : EvalCtx}
    (hc : DCtx c stepCtx)
    (hs : ∀ v, deepAlg c v → OkPost (structureOf v stepCtx) (fun r => ∀ x, r = some x → deepAlg c x))
    (notStatic : Error) :
    ∀ (steps : List Ident) (value : Algorithm) (last : Option ResolvedProperty) (rn : String), deepAlg c value →
      (∀ r, last = some r → deepAlg c r.alg) →
      OkPost (aliasStepNavigateWith structureOf stepCtx notStatic value last rn steps)
        (fun r => ∀ x, r = some x → deepAlg c x.alg)
  | [], value, last, rn, _, hl => by
    rw [aliasStepNavigateWith]
    exact okPost_pure hl
  | member :: rest, value, last, rn, hv, _ => by
    rw [aliasStepNavigateWith]
    refine okPost_bind (hs value hv) (fun r hr => ?_)
    cases r with
    | none => exact okPost_error _
    | some receiver =>
      have hrec : deepAlg c receiver := hr receiver rfl
      dsimp only
      cases hp : Algorithm.lookupPropDefAny? receiver member with
      | some p =>
        dsimp only
        -- A member the receiver declares twice is refused (`memberDuplicate?`).
        cases memberDuplicate? receiver member with
        | some duplicate => exact okPost_error _
        | none =>
        dsimp only
        cases admitMember? stepCtx receiver p with
        | none => exact okPost_error _
        | some reads =>
          dsimp only
          refine okPost_bind_any (fun _ => ?_)
          have hw := childOfInContext_deep hrec (deep_lookupPropDefAny hrec hp) hc
          exact gPost_aliasStepNavigate structureOf hc hs notStatic rest _ _ _ hw (fun r h => by cases h; exact hw)
      | none =>
        dsimp only
        split
        · exact okPost_error _
        · exact okPost_error _

/-- **THE BINDING A STATIC PATH SELECTS** keeps the condition the owner, the path and the context satisfy, given
    receivers' structures that keep it. -/
theorem gPost_staticPathSelect [LevelNone c] (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm)) {owner : Algorithm}
    {target : Expr} {stepCtx : EvalCtx} (ho : deepAlg c owner) (ht : deepExpr c target) (hc : DCtx c stepCtx)
    (hs : ∀ v, deepAlg c v → OkPost (structureOf v stepCtx) (fun r => ∀ x, r = some x → deepAlg c x)) :
    OkPost (staticPathSelectWith structureOf owner target stepCtx) (fun r => deepAlg c r.alg) := by
  unfold staticPathSelectWith
  split
  · exact okPost_error _
  · rename_i name steps hp
    refine okPost_bind (dPost_lookupLexicalPropertyNoted ho hc) (fun r hr => ?_)
    refine okPost_bind (gPost_aliasStepNavigate structureOf hc hs _ steps r.alg (some r) name hr.2.2
      (fun x hx => by cases hx; exact hr.2.2)) (fun o ho' => ?_)
    cases o with
    | some found => exact okPost_pure (ho' found rfl)
    | none => exact okPost_error _
  · rename_i block steps hp
    have hb : deepExpr c (.algorithmExpr block) := deep_staticAliasPath_head ht hp
    refine okPost_bind (gPost_aliasStepNavigate structureOf hc hs _ steps (wireToCaller stepCtx block) none _
      (wireToCaller_deep hc hb) (fun x hx => by cases hx)) (fun o ho' => ?_)
    cases o with
    | some found => exact okPost_pure (ho' found rfl)
    | none => exact okPost_error _
  · exact okPost_error _

end Resolved

/-! ### The two instances: `boundLevel` and the minted level -/

example {top : Nat} {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : HeapInsertionProbeSettles.BAlg top a)
    (hc : HeapInsertionProbeSettles.BCtx top ctx) :
    OkPost (lookupLexicalPropertyRaw a name ctx) (fun r => HeapInsertionProbeSettles.BAlg top r.alg) :=
  (dPost_lookupLexicalPropertyRaw ha hc).mono (fun _ h => h.2.2)

example {w : MintWorld} {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : MAlg w a) (hc : MCtx w ctx) :
    OkPost (lookupLexicalPropertyRaw a name ctx) (fun r => minted w r) :=
  dPost_lookupLexicalPropertyRaw (c := mintedLevel w) ha hc


/-- The bound on a deep scope supplies navigation's bound on the levels of its parent chain. -/
theorem chainRecorded_of_bound {top : Nat} :
    ∀ {chain : Option ScopeCtx}, HeapInsertionProbeSettles.BChain top chain →
      NavigationAdmission.ChainRecorded top chain
  | none, _ => by simp only [NavigationAdmission.ChainRecorded]
  | some (.mk parent _ _ _ _ _ _ _), h => by
    rw [NavigationAdmission.ChainRecorded]
    exact ⟨h.2.2.2.2.2, chainRecorded_of_bound h.1⟩

/-- The activation part of navigation admission follows from a minted site and the actual
    state's activation count. The site scope is bounded by the `LevelNone` contract
    `siteScope?_deep` at the bound instance. No premise about parameter cells is used here. -/
theorem navigation_anchored {w : MintWorld} {s : EvalState} {ctx : EvalCtx} (hs : MInv w s)
    (hc : MCtx w ctx) (name : Ident) : NavigationReread.anchored name ctx s = true := by
  apply NavigationAdmission.anchored_of_chainRecorded
  rw [← hs.bound]
  exact chainRecorded_of_bound (siteScope?_deep (HeapInsertionProbeSettles.bCtx_of_minted hc))

/-! ## 3. Steps that keep the world -/

/-- The existing heap-and-activation preservation contract keeps the minting world. -/
theorem inert_msound {α : Type} {m : EvalM α} (h : Inert m) (w : MintWorld) : MSound w m (fun v _ => w = v) := by
  intro s hs
  refine ⟨w, .refl _, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · rw [(h s).2]; exact hs.bound
  · intro i c hc; rw [(h s).1] at hc; exact hs.cells i c hc

/-- A world-keeping step whose values satisfy `P` is sound in its own world. -/
theorem msound_keeps {α : Type} {m : EvalM α} {P : α → Prop} (hk : Inert m) (hp : OkPost m P) (w : MintWorld) :
    MSound w m (fun v x => w = v ∧ P x) := by
  intro s hs
  obtain ⟨v, hle, hv, hq⟩ := inert_msound hk w s hs
  exact ⟨v, hle, hv, fun x hx => ⟨hq x hx, hp s x (m.runState s).2 (Prod.ext hx rfl)⟩⟩

/-- **THE LEXICAL SELECTION A STEP CONSUMES** keeps the world and selects a minted binding. -/
theorem lookupNoted_msound {w : MintWorld} {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : MAlg w a)
    (hc : MCtx w ctx) :
    MSound w (lookupLexicalPropertyNoted a name ctx) (fun v r => w = v ∧ minted w r) :=
  msound_keeps (inert_lookupLexicalPropertyNoted a name ctx) (dPost_lookupLexicalPropertyNoted (c := mintedLevel w) ha hc) w

/-! ## 4. The member steps of a static path -/

/-- **NAVIGATION AS A DIALOGUE.** Each receiver's structure is a recursive request; given that every
    such request answers a minted algorithm, every selected binding is minted in the world the walk
    ends in. A declared member is wired to its minted receiver in the step's own context. -/
theorem nav_dialogue_minted (resolve : EvalRec → Algorithm → EvalCtx → EvalM (Option Algorithm))
    (hr : ∀ a c, Sequential (fun r => resolve r a c)) (ctx : EvalCtx) (err : Error) {base : MintWorld}
    (hres : ∀ w a t, base.Le w → MInv w t → MAlg w a → MCtx w ctx →
      DialogueMinted (fun v o => ∀ x, o = some x → MAlg v x) w ((hr a ctx) t).1) :
    ∀ (steps : List Ident) (w : MintWorld) (value : Algorithm) (last : Option ResolvedProperty) (name : String)
      (s : EvalState), base.Le w → MInv w s → MAlg w value → MCtx w ctx → minted w last →
      DialogueMinted (fun v o => minted v o) w
        ((Proofs.KatLang.aliasStepNavigateWith resolve hr ctx err value last name steps) s).1
  | [], w, value, last, name, s, _, hs, _, _, hl => by
    dm_open
    exact dm_const hs (MSound.pure _ hl)
  | m :: rest, w, value, last, name, s, h0, hs, hv, hc, _ => by
    dm_open
    apply dm_bind (R := fun v o => ∀ x, o = some x → MAlg v x)
    · exact hres w value s h0 hs hv hc
    · intro v o t hle ht ho
      dm_norm
      dm_cases hO
      · exact dm_const ht (MSound.error _)
      · rename_i receiver
        have hrecv : MAlg v receiver := ho receiver rfl
        dm_cases hp
        · exact dm_const ht (by split <;> exact MSound.error _)
        · rename_i p
          have hprop : MAlg v p.alg := deep_lookupPropDefAny hrecv hp
          -- A member the receiver declares twice is refused (`memberDuplicate?`).
          dm_cases hdup
          · dm_cases hadm
            · exact dm_const ht (MSound.error _)
            · apply dm_bind (R := fun u _ => v = u)
              · dm_norm
                exact dm_const ht (inert_msound (inert_noteMemberAccess _ _ _) v)
              · rintro u _ t' _ ht' rfl
                dm_norm
                have hw := childOfInContext_minted hrecv hprop (hc.mono hle)
                exact nav_dialogue_minted resolve hr ctx err hres rest v _ _ _ t' (h0.trans hle) ht' hw (hc.mono hle)
                  (fun x hx => by cases hx; exact ⟨hrecv, deepProp_of_alg hprop, hw⟩)
          · exact dm_const ht (MSound.error _)


/-! ## 5. The alias chase body

`resolveAliasChase` is discharged in every mode and for every algorithm. A non-alias answers
itself with the incoming binding. A reference-free carrier outside the carrier-following modes does
the same. A revisit is the cycle error. Otherwise the route probe (`aliasStepIsRuntime`) is asked
in the entry world with the structure context of this step. A runtime step outside projection
answers the alias. A projected runtime step (`runtimeAliasStepWith`) establishes the binding cell,
judges its retained reuse, and attempts the cell's callable projection. That projection is the
single request of this step, issued from the cell's world. A static step (`staticPathSelectWith`)
reads the lexical or open lookup and navigates member paths through nested structure chases. The
recursive chase then runs in the world the step returned, with the extended visited list. -/

/-- A visited list extended by the key of an alias minted in the world stays minted. -/
theorem minted_keys_cons {w : MintWorld} {a : Algorithm} {vis : List AliasChaseKey} (ha : MAlg w a)
    (hv : minted w vis) : minted w (aliasChaseKey a :: vis) := by
  intro k hk
  rcases List.mem_cons.1 hk with rfl | hk
  · exact ⟨a, rfl, ha⟩
  · exact hv k hk

/-- The structure context a chase step hands to its nested structure chases is minted. -/
theorem minted_structureContext {w : MintWorld} {a : Algorithm} {vis : List AliasChaseKey} (fc : Bool)
    (ha : MAlg w a) (hv : minted w vis) : minted w (aliasStructureContext fc (aliasChaseKey a) vis) := by
  unfold aliasStructureContext
  split
  · intro k hk; cases hk
  · exact minted_keys_cons ha hv

set_option maxHeartbeats 4000000 in
/-- **THE ALIAS CASE OF THE CHASE.** From minted inputs and a described state, every request the
    chase body issues for an alias is minted in an extension describing its entry state: the route
    probe (`aliasStepIsRuntime`), the projection a runtime step attempts on its binding cell
    (`projectNeedCallable`), each nested structure chase of a static path, and the recursive chase
    with the extended visited list. The binding cell's establishment may enter the alias body and
    extend the world; the retained-cell judgment, input-record reads and member-access notes keep
    it. Every completed answer is accepted in the world its contract returns, and the result is
    minted where the dialogue ends. -/
theorem chase_alias_dialogue_minted (fc pr : Bool) (p : Option ScopeCtx) (o : List Expr) (ps : List PropDef) (t : Expr)
    (id : Option PropertyIdentity) (ref : Bool) (ctx : EvalCtx) (vis : List AliasChaseKey)
    (last : Option (Algorithm × PropDef)) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.resolveAliasChase fc pr (.alias p o ps t id ref) ctx vis last)) :
    DialogueMinted (fun v x => CallPostM v (.resolveAliasChase fc pr (.alias p o ps t id ref) ctx vis last) x) w
      (body (.resolveAliasChase fc pr (.alias p o ps t id ref) ctx vis last) s) := by
  obtain ⟨ha, hctx, hv, hl⟩ := hc
  dm_norm
  apply dm_ite
  · intro _; dm_norm; exact dm_const hs (MSound.pure _ ⟨ha, hl⟩)
  · intro _
    dm_norm
    apply dm_ite
    · intro _; dm_norm; exact dm_const hs (MSound.error _)
    · intro _
      dm_norm
      apply dm_bind (R := fun _ _ => True)
      · dm_norm
        exact dm_ask hs ⟨ha, ha.2.2.2, hctx, minted_structureContext fc ha hv⟩ (fun _ _ _ _ => trivial)
      · intro v b s1 hle hs1 _
        have ha1 : MAlg v _ := ha.mono hle
        have hc1 : MCtx v ctx := hctx.mono hle
        have hv1 : minted v vis := Minted.mono hle vis hv
        dm_norm
        apply dm_ite
        · intro _
          dm_norm
          apply dm_ite
          · intro _; dm_norm; exact dm_const hs1 (MSound.pure _ ha1)
          · intro _
            dm_norm
            apply dm_bind (R := fun v r => ∀ x, r = RuntimeAliasStep.continue x → MAlg v x)
            · dm_norm
              apply dm_bind (R := fun _ _ => True)
              · dm_norm
                exact dm_const hs1 (aliasBindingCell_msound ha1 ha1.2.2.2 hc1)
              · intro v2 cell s2 hle2 hs2 _
                dm_norm
                apply dm_bind (R := fun v o => ∀ x, o = some x → MAlg v x)
                · dm_norm
                  apply dm_bind (R := fun u _ => v2 = u)
                  · dm_norm
                    exact dm_const hs2 (inert_msound (inert_cellInputsStep _) v2)
                  · rintro u _ s3 _ hs3 rfl
                    dm_norm
                    apply dm_bind (R := fun u _ => v2 = u)
                    · dm_norm
                      exact dm_const hs3 (inert_msound (fun _ => ⟨rfl, rfl⟩) v2)
                    · rintro u entered s4 _ hs4 rfl
                      dm_norm
                      apply dm_bind (R := fun u _ => v2 = u)
                      · dm_norm
                        exact dm_const hs4 (inert_msound (inert_cellInputsStep _) v2)
                      · rintro u _ s5 _ hs5 rfl
                        dm_norm
                        apply dm_bind (R := fun v o => ∀ x, o = .ok x → ∀ y, x = some y → MAlg v y)
                        · dm_norm
                          apply dm_attempt (R := fun v x => CallPostM v (.projectNeedCallable cell) x)
                          · dm_norm
                            exact dm_ask hs5 trivial (fun _ _ _ h => h)
                          · intro v o _ h x hx
                            exact h x hx
                        · intro v6 outcome s6 hle6 hs6 hout
                          dm_norm
                          refine dm_const hs6 (MSound.bind (inert_msound (inert_cellInputsStep _) v6) ?_)
                          rintro u _ - rfl
                          cases outcome with
                          | ok value => exact MSound.pure _ (hout value rfl)
                          | error e => exact MSound.error _
                · intro v8 o s8 hle8 hs8 ho
                  dm_norm
                  refine dm_const hs8 ?_
                  cases o with
                  | none => exact MSound.pure _ (fun x hx => nomatch hx)
                  | some y => exact MSound.pure _ (fun x hx => by cases hx; exact ho y rfl)
            · intro v9 r s9 hle9 hs9 hr
              dm_norm
              dm_cases
              · exact dm_const hs9 (MSound.pure _ (ha1.mono hle9))
              · rename_i next
                exact dm_ask hs9 ⟨hr next rfl, hc1.mono hle9, minted_keys_cons (ha1.mono hle9) (Minted.mono hle9 vis hv1),
                  fun x hx => nomatch hx⟩ (fun _ _ _ h => h)
        · intro _
          dm_norm
          apply dm_bind (R := fun v r => minted v r)
          · dm_norm
            dm_cases hsp
            · exact dm_const hs1 (MSound.error _)
            · rename_i val
              obtain ⟨head, steps⟩ := val
              cases head
              all_goals dm_norm
              all_goals (repeat dm_rec)
              all_goals (first | exact dm_const hs1 (MSound.error _) | skip)
              · rename_i name
                apply dm_bind (R := fun u r => v = u ∧ minted v r)
                · dm_norm
                  exact dm_const hs1 (lookupNoted_msound ha1 (push_minted ha1 hc1))
                · rintro u resolved s2 _ hs2 ⟨rfl, hres⟩
                  dm_norm
                  apply dm_bind (R := fun u o => minted u o)
                  · dm_norm
                    refine nav_dialogue_minted _ _ _ _ ?_ steps _ _ _ _ _ (MintWorld.Le.refl _) hs2 hres.2.2
                      (push_minted ha1 hc1) (fun x hx => by cases hx; exact hres)
                    intro w2 a2 t2 hle2 ht2 ha2 hc2
                    dm_norm
                    apply dm_bind (R := fun u r => minted u r)
                    · dm_norm
                      exact dm_ask ht2 ⟨ha2, hc2, minted_structureContext fc (ha1.mono hle2) (Minted.mono hle2 vis hv1),
                        fun x hx => nomatch hx⟩ (fun _ _ _ h => h)
                    · intro u r t3 _ ht3 hr3
                      dm_norm
                      refine dm_const ht3 ?_
                      cases r with
                      | identity found l => exact MSound.pure _ (fun x hx => by cases hx; exact hr3.1)
                      | valueView a => exact MSound.pure _ (fun x hx => nomatch hx)
                      | runtime a => exact MSound.pure _ (fun x hx => nomatch hx)
                  · intro u o s3 _ hs3 ho
                    dm_norm
                    refine dm_const hs3 ?_
                    cases o with
                    | none => exact MSound.error _
                    | some found => exact MSound.pure _ (ho found rfl)
              · rename_i block
                have hb : MAlg v block := deep_staticAliasPath_head ha1.2.2.2 hsp
                apply dm_bind (R := fun u o => minted u o)
                · dm_norm
                  refine nav_dialogue_minted _ _ _ _ ?_ steps _ _ _ _ _ (MintWorld.Le.refl _) hs1
                    (wireToCaller_minted (push_minted ha1 hc1) hb) (push_minted ha1 hc1) (fun x hx => nomatch hx)
                  intro w2 a2 t2 hle2 ht2 ha2 hc2
                  dm_norm
                  apply dm_bind (R := fun u r => minted u r)
                  · dm_norm
                    exact dm_ask ht2 ⟨ha2, hc2, minted_structureContext fc (ha1.mono hle2) (Minted.mono hle2 vis hv1),
                      fun x hx => nomatch hx⟩ (fun _ _ _ h => h)
                  · intro u r t3 _ ht3 hr3
                    dm_norm
                    refine dm_const ht3 ?_
                    cases r with
                    | identity found l => exact MSound.pure _ (fun x hx => by cases hx; exact hr3.1)
                    | valueView a => exact MSound.pure _ (fun x hx => nomatch hx)
                    | runtime a => exact MSound.pure _ (fun x hx => nomatch hx)
                · intro u o s3 _ hs3 ho
                  dm_norm
                  refine dm_const hs3 ?_
                  cases o with
                  | none => exact MSound.error _
                  | some found => exact MSound.pure _ (ho found rfl)
          · intro v' next s' hle' hs' hn
            dm_norm
            exact dm_ask hs' ⟨hn.2.2, hc1.mono hle', minted_keys_cons (ha1.mono hle') (Minted.mono hle' vis hv1),
              fun x hx => by cases hx; exact ⟨hn.1, hn.2.1⟩⟩ (fun _ _ _ h => h)

/-- **THE CHASE BODY.** Every algorithm, every chase mode. -/
theorem chase_dialogue_minted (fc pr : Bool) (a : Algorithm) (ctx : EvalCtx) (vis : List AliasChaseKey)
    (last : Option (Algorithm × PropDef)) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.resolveAliasChase fc pr a ctx vis last)) :
    DialogueMinted (fun v x => CallPostM v (.resolveAliasChase fc pr a ctx vis last) x) w
      (body (.resolveAliasChase fc pr a ctx vis last) s) := by
  cases a
  case alias p o ps t id ref => exact chase_alias_dialogue_minted fc pr p o ps t id ref ctx vis last hs hc
  all_goals (dm_norm; exact dm_const hs (MSound.pure _ ⟨hc.1, hc.2.2.2⟩))

/-! ### The route probe

`aliasStepIsRuntime` answers a Boolean, so its only obligations are its requests and states. A
dot-member row whose receiver is not parameter-headed decides its route inside an attempt. A static
receiver path is read like a static step (lexical or open lookup, then member navigation through
nested structure chases in the asking chase's structure context) and its last binding's structure
is asked once more. Any other receiver asks `algorithmIntrinsicRoute` in the alias's own scope. -/

set_option maxHeartbeats 4000000 in
/-- **THE ROUTE PROBE.** Every request of `aliasStepIsRuntime` is minted in an extension describing
    its entry state. -/
theorem route_probe_dialogue_minted (step : Algorithm) (target : Expr) (ctx : EvalCtx) (vis : List AliasChaseKey)
    {w : MintWorld} {s : EvalState}
    (hs : MInv w s) (hc : CallPreM w (.aliasStepIsRuntime step target ctx vis)) :
    DialogueMinted (fun v x => CallPostM v (.aliasStepIsRuntime step target ctx vis) x) w
      (body (.aliasStepIsRuntime step target ctx vis) s) := by
  obtain ⟨ha, ht, hctx, hv⟩ := hc
  dm_norm
  apply dm_ite
  · intro _; dm_norm; exact dm_const hs (MSound.pure _ trivial)
  · intro hrow
    dm_norm
    cases target
    all_goals dm_norm
    all_goals (repeat dm_rec)
    all_goals (first | exact dm_const hs (MSound.pure _ trivial) | skip)
    rename_i receiver name fallback argsOpt
    cases argsOpt
    all_goals dm_norm
    all_goals (repeat dm_rec)
    all_goals (first | exact dm_const hs (MSound.pure _ trivial) | skip)
    apply dm_ite
    · intro _; dm_norm; exact dm_const hs (MSound.pure _ trivial)
    · intro _
      dm_norm
      -- A computed receiver whose member is no `Algorithm` takes the static step at once (C2-1).
      apply dm_ite
      · intro _; dm_norm; exact dm_const hs (MSound.pure _ trivial)
      · intro _
        dm_norm
        apply dm_bind (R := fun _ _ => True)
        · dm_norm
          apply dm_attempt (R := fun _ _ => True)
          · dm_norm
            apply dm_ite
            · intro _
              dm_norm
              dm_open
              dm_cases hsp
              · rw [mpr_val _ _ _ (by funext r; rw [hsp])]
                dm_norm
                apply dm_bind (R := fun _ _ => False)
                · dm_norm; exact dm_const hs (MSound.error _)
                · intro _ _ _ _ _ hf; exact hf.elim
              · rename_i val
                obtain ⟨head, steps⟩ := val
                cases head
                all_goals dm_norm
                all_goals (repeat dm_rec)
                all_goals (first
                  | (rw [mpr_val _ _ _ (by funext r; rw [hsp])]
                     dm_norm
                     apply dm_bind (R := fun _ _ => False)
                     · dm_norm; exact dm_const hs (MSound.error _)
                     · intro _ _ _ _ _ hf; exact hf.elim)
                  | skip)
                · rename_i name
                  apply dm_bind (R := fun u r => w = u ∧ minted w r)
                  · dm_norm
                    exact dm_const hs (lookupNoted_msound ha (push_minted ha hctx))
                  · rintro u resolved s2 _ hs2 ⟨rfl, hres⟩
                    dm_norm
                    apply dm_bind (R := fun u o => minted u o)
                    · dm_norm
                      refine nav_dialogue_minted _ _ _ _ ?_ steps _ _ _ _ _ (MintWorld.Le.refl _) hs2 hres.2.2
                        (push_minted ha hctx) (fun x hx => by cases hx; exact hres)
                      intro w2 a2 t2 hle2 ht2 ha2 hc2
                      dm_norm
                      apply dm_bind (R := fun u r => minted u r)
                      · dm_norm
                        exact dm_ask ht2 ⟨ha2, hc2, Minted.mono hle2 vis hv, fun x hx => nomatch hx⟩ (fun _ _ _ h => h)
                      · intro u r t3 _ ht3 hr3
                        dm_norm
                        refine dm_const ht3 ?_
                        cases r with
                        | identity found l => exact MSound.pure _ (fun x hx => by cases hx; exact hr3.1)
                        | valueView a => exact MSound.error _
                        | runtime a => exact MSound.error _
                    · intro u found s3 hle3 hs3 hfound
                      cases found with
                      | none =>
                        dm_norm
                        exact dm_const hs3 (MSound.bind (Q := fun _ _ => False) (MSound.error _) (fun _ _ _ h => h.elim))
                      | some r =>
                        dm_norm
                        apply dm_bind (R := fun _ _ => True)
                        · dm_norm
                          apply dm_bind (R := fun _ _ => True)
                          · dm_norm
                            exact dm_ask hs3 ⟨(hfound r rfl).2.2, push_minted (ha.mono hle3) (hctx.mono hle3),
                              Minted.mono hle3 vis hv, fun x hx => nomatch hx⟩ (fun _ _ _ _ => trivial)
                          · intro _ _ t4 _ ht4 _
                            dm_norm
                            exact dm_const ht4 (by split <;> first | exact MSound.pure _ trivial | exact MSound.error _)
                        · intro _ _ t5 _ ht5 _
                          dm_norm
                          exact dm_const ht5 (by dsimp only; split <;> exact MSound.pure _ trivial)
                · rename_i block
                  have hb : MAlg w block := deep_staticAliasPath_head ht.1 hsp
                  apply dm_bind (R := fun u o => minted u o)
                  · dm_norm
                    refine nav_dialogue_minted _ _ _ _ ?_ steps _ _ _ _ _ (MintWorld.Le.refl _) hs
                      (wireToCaller_minted (push_minted ha hctx) hb) (push_minted ha hctx) (fun x hx => nomatch hx)
                    intro w2 a2 t2 hle2 ht2 ha2 hc2
                    dm_norm
                    apply dm_bind (R := fun u r => minted u r)
                    · dm_norm
                      exact dm_ask ht2 ⟨ha2, hc2, Minted.mono hle2 vis hv, fun x hx => nomatch hx⟩ (fun _ _ _ h => h)
                    · intro u r t3 _ ht3 hr3
                      dm_norm
                      refine dm_const ht3 ?_
                      cases r with
                      | identity found l => exact MSound.pure _ (fun x hx => by cases hx; exact hr3.1)
                      | valueView a => exact MSound.error _
                      | runtime a => exact MSound.error _
                  · intro u found s3 hle3 hs3 hfound
                    cases found with
                    | none =>
                      dm_norm
                      exact dm_const hs3 (MSound.bind (Q := fun _ _ => False) (MSound.error _) (fun _ _ _ h => h.elim))
                    | some r =>
                      dm_norm
                      apply dm_bind (R := fun _ _ => True)
                      · dm_norm
                        apply dm_bind (R := fun _ _ => True)
                        · dm_norm
                          exact dm_ask hs3 ⟨(hfound r rfl).2.2, push_minted (ha.mono hle3) (hctx.mono hle3),
                            Minted.mono hle3 vis hv, fun x hx => nomatch hx⟩ (fun _ _ _ _ => trivial)
                        · intro _ _ t4 _ ht4 _
                          dm_norm
                          exact dm_const ht4 (by split <;> first | exact MSound.pure _ trivial | exact MSound.error _)
                      · intro _ _ t5 _ ht5 _
                        dm_norm
                        exact dm_const ht5 (by dsimp only; split <;> exact MSound.pure _ trivial)
            · intro _
              dm_norm
              exact dm_ask hs ⟨ht.1, push_minted ha hctx⟩ (fun _ _ _ _ => trivial)
          · intros; trivial
        · intro v o t _ ht' _
          dm_norm
          refine dm_const ht' ?_
          cases o <;> exact MSound.pure _ trivial

/-! ## 6. Lexical lookup, output readers and callable projection

Both lookups read the noted lexical lookup in the entry world. A selected alias is chased by one
wrapper request in that world. The prepared body reader checks admission, then enters the body. An
installing entry continues in the minted world at the fresh index, and the row request carries the
entered context in that world. -/

/-- The callable lexical lookup: an alias binding keeps its binding and takes its invocation target. -/
theorem lookup_dialogue_minted (a : Algorithm) (name : Ident) (ctx : EvalCtx) {w : MintWorld} {s : EvalState}
    (hs : MInv w s) (hc : CallPreM w (.lookupLexicalProperty a name ctx)) :
    DialogueMinted (fun v x => CallPostM v (.lookupLexicalProperty a name ctx) x) w
      (body (.lookupLexicalProperty a name ctx) s) := by
  obtain ⟨ha, hctx⟩ := hc
  dm_norm
  apply dm_bind (R := fun u r => w = u ∧ minted w r)
  · dm_norm
    exact dm_const hs (lookupNoted_msound ha hctx)
  · rintro u ⟨owner, binding, alg, oa, oadm⟩ t _ ht ⟨rfl, hr⟩
    cases alg
    all_goals dm_norm
    all_goals (repeat dm_rec)
    all_goals (first | exact dm_const ht (MSound.pure _ hr) | skip)
    apply dm_bind (R := fun u x => minted u x)
    · dm_norm
      exact dm_ask ht ⟨hr.2.2, hctx⟩ (fun _ _ _ h => h)
    · intro u x t' hle ht' hx
      dm_norm
      exact dm_const ht' (MSound.pure _ ⟨Minted.mono hle _ hr.1, Minted.mono hle _ hr.2.1, hx⟩)

/-- The value lexical lookup: an alias binding is read through its value chase. -/
theorem value_lookup_dialogue_minted (a : Algorithm) (name : Ident) (ctx : EvalCtx) {w : MintWorld}
    {s : EvalState} (hs : MInv w s) (hc : CallPreM w (.lookupLexicalValueProperty a name ctx)) :
    DialogueMinted (fun v x => CallPostM v (.lookupLexicalValueProperty a name ctx) x) w
      (body (.lookupLexicalValueProperty a name ctx) s) := by
  obtain ⟨ha, hctx⟩ := hc
  dm_norm
  apply dm_bind (R := fun u r => w = u ∧ minted w r)
  · dm_norm
    exact dm_const hs (lookupNoted_msound ha hctx)
  · rintro u ⟨owner, binding, alg, oa, oadm⟩ t _ ht ⟨rfl, hr⟩
    cases alg
    all_goals dm_norm
    all_goals (repeat dm_rec)
    all_goals (first | exact dm_const ht (MSound.pure _ hr) | skip)
    exact dm_ask ht ⟨hr.2.2, hctx⟩ (fun _ _ _ h => h)

theorem keeps_check (a : Algorithm) : Inert (ActivatedBody.check a) := by
  intro s
  unfold ActivatedBody.check
  split <;> exact ⟨rfl, rfl⟩

/-- After a non-builtin passes admission, the row request uses the installer's world.
    A builtin or failed admission exits before that request. -/
theorem prepared_dialogue_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld}
    {s : EvalState} (hs : MInv w s) (hc : CallPreM w (.evalAlgOutputPreparedCore a ctx env)) :
    DialogueMinted (fun v x => CallPostM v (.evalAlgOutputPreparedCore a ctx env) x) w
      (body (.evalAlgOutputPreparedCore a ctx env) s) := by
  obtain ⟨ha, hctx⟩ := hc
  cases a
  all_goals dm_norm
  all_goals (repeat dm_rec)
  all_goals (first | exact dm_const hs (MSound.error _) | skip)
  all_goals
    apply dm_bind (R := fun u _ => w = u)
    · dm_norm
      exact dm_const hs (inert_msound (keeps_check _) w)
    · rintro u _ t _ ht rfl
      dm_norm
      apply dm_bind (R := fun u c => MCtx u c)
      · dm_norm
        exact dm_const ht (enterAlgorithmBody_msound env ha hctx)
      · intro u entered t' hle ht' hent
        dm_norm
        exact dm_ask ht' ⟨fun _ he => deepExprs_mem (ha.mono hle).output he, hent⟩ (fun _ _ _ h => h)

/-- The counted reader used after family selection calls the prepared reader and returns its counted output. -/
theorem counted_body_dialogue_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld}
    {s : EvalState} (hs : MInv w s) (hc : CallPreM w (.evalAlgOutputCountedCore a ctx env)) :
    DialogueMinted (fun v x => CallPostM v (.evalAlgOutputCountedCore a ctx env) x) w
      (body (.evalAlgOutputCountedCore a ctx env) s) := by
  dm_norm
  apply dm_bind (R := fun _ _ => True)
  · dm_norm
    exact dm_ask hs hc (fun _ _ _ _ => trivial)
  · intro _ _ t _ ht _
    dm_norm
    exact dm_const ht (MSound.pure _ ⟨trivial, trivial⟩)

/-- Marking a projection or publishing its outcome changes only the callable field of a stored cell. -/
private theorem write_callable_msound (w : MintWorld) (addr : Nat) (val : NeedCallableState) (hv : minted w val) :
    MSound w (modify fun s => { s with needs := s.needs.modify addr (fun cell => { cell with callable := val }) })
      (fun v _ => w = v) := by
  intro s hs
  rw [EvalM.modify_runState]
  refine ⟨w, .refl _, ⟨hs.bound, ?_⟩, fun _ _ => rfl⟩
  intro i cell hi
  rcases CallPlan.bookkeeping_get _ _ _ _ _ hi with ⟨_, old, ho, rfl⟩ | ⟨_, ho⟩
  · exact ⟨(hs.cells i old ho).1, hv, (hs.cells i old ho).2.2⟩
  · exact hs.cells i cell ho

/-- The retained cell can be cold. Its written projection runs in the suspension's context and
    the memo write accepts the actual outcome in the world returned by that request. -/
theorem project_callable_dialogue_minted (addr : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s) :
    DialogueMinted (fun v x => CallPostM v (.projectNeedCallable addr) x) w (body (.projectNeedCallable addr) s) := by
  dm_norm
  apply dm_bind (R := fun v snapshot => MInv v snapshot)
  · dm_norm
    exact dm_const hs (fun t ht => ⟨w, .refl _, ht, fun x hx => by cases hx; exact ht⟩)
  · intro v snapshot t _ ht hsnap
    dm_norm
    dm_cases hc
    · rw [mpr_val _ _ _ (by funext r; rw [hc])]
      exact dm_const ht (MSound.error _)
    · rename_i cell
      have hcell := hsnap.cells addr cell hc
      dm_cases hm
      · apply dm_bind (R := fun u _ => v = u)
        · dm_norm
          exact dm_const ht (write_callable_msound v addr .projecting trivial)
        · rintro u _ t' _ ht' rfl
          dm_norm
          apply dm_bind (R := fun u out => minted u out)
          · dm_norm
            apply dm_attempt (R := fun u val => minted u val)
            · dm_norm
              have hsusp := hcell.1
              dm_cases hsu
              all_goals rw [hsu] at hsusp
              all_goals first | exact dm_const ht' (MSound.pure _ (fun x hx => nomatch hx)) | skip
              apply dm_ite
              · intro _; dm_norm; exact dm_const ht' (MSound.pure _ (fun x hx => nomatch hx))
              · intro _; dm_norm; exact dm_ask ht' hsusp (fun _ _ _ h => h)
            · exact fun _ _ _ h => h
          · intro u out t'' _ hu hout
            dm_norm
            apply dm_const hu
            refine MSound.bind (write_callable_msound u addr (.projected out) hout) ?_
            rintro _ _ _ rfl
            cases out with
            | ok val => exact MSound.pure _ (hout val rfl)
            | error e => exact MSound.error _
      · exact dm_const ht (MSound.error _)
      · rename_i out
        have hpub : mintedCallable v cell.callable := hcell.2.1
        rw [hm] at hpub
        cases out with
        | ok val => exact dm_const ht (MSound.pure _ (hpub val rfl))
        | error e => exact dm_const ht (MSound.error _)

/-- The intrinsic route asks the receiver probe in the same context and only inspects its reply. -/
theorem intrinsic_route_dialogue_minted (receiver : Expr) (ctx : EvalCtx) {w : MintWorld} {s : EvalState}
    (hs : MInv w s) (hc : CallPreM w (.algorithmIntrinsicRoute receiver ctx)) :
    DialogueMinted (fun v x => CallPostM v (.algorithmIntrinsicRoute receiver ctx) x) w
      (body (.algorithmIntrinsicRoute receiver ctx) s) := by
  dm_norm
  apply dm_bind (R := fun _ _ => True)
  · dm_norm
    exact dm_ask hs hc (fun _ _ _ _ => trivial)
  · intro _ _ t _ ht _
    dm_norm
    exact dm_const ht (by split <;> exact MSound.pure _ trivial)

/-- Normalizing a planned callee asks the target of an alias and otherwise returns the callee. -/
theorem normalize_callee_dialogue_minted (a : Algorithm) (ctx : EvalCtx) {w : MintWorld} {s : EvalState}
    (hs : MInv w s) (hc : CallPreM w (.needPlanNormalizeCallee a ctx)) :
    DialogueMinted (fun v x => CallPostM v (.needPlanNormalizeCallee a ctx) x) w
      (body (.needPlanNormalizeCallee a ctx) s) := by
  cases a <;> dm_norm <;> (repeat dm_rec)
  all_goals first | exact dm_const hs (MSound.pure _ hc.1) | exact dm_ask hs hc (fun _ _ _ h => h)

/-! ### Alias reads: the bare read and the publication origin

`aliasValue` and `aliasOriginBinding?` read a runtime-target alias through its binding cell
(`aliasBindingCell_msound`). The cell and plan steps below keep the world: appending a minted
suspension, recording a receiver, route or callee, and supplying a callee. The dialogues of
`cellCalleeBinding?` and `NeedLink.decodeCallee` are proved once each and reused at every exit. -/

/-- Appending a minted cell keeps the world's description of the state. -/
theorem minv_pushCell {w : MintWorld} {s : EvalState} (hs : MInv w s) {cell : NeedCell} (hc : minted w cell) :
    MInv w { s with needs := s.needs.push cell } := by
  refine ⟨hs.bound, fun i c h => ?_⟩
  change (s.needs.push cell)[i]? = some c at h
  rw [Array.getElem?_push] at h
  split at h
  · cases h; exact hc
  · exact hs.cells i c h

/-- A fresh cell of any invocation role over a minted suspension keeps the world. -/
theorem allocateAs_msound {w : MintWorld} (role : NeedInvocationRole) {susp : NeedSuspension} (h : minted w susp) :
    MSound w (allocateNeedAs role susp) (fun v _ => w = v) := by
  intro s hs
  exact ⟨w, .refl _, minv_pushCell hs ⟨h, trivial, trivial⟩, fun _ _ => rfl⟩

/-- The one supplier keeps the world. A refused parameter changes nothing, a bound parameter
    transports its existing cell, and every other source appends a minted suspension. -/
theorem supplyNeed_msound {w : MintWorld} {source : Expr} {caller : EvalCtx} (values : ValEnv)
    (hsrc : MExpr w source) (hc : MCtx w caller) :
    MSound w (supplyNeed source caller values) (fun v _ => w = v) := by
  intro s hs
  by_cases hp : ∃ n, source = .param n
  · obtain ⟨n, rfl⟩ := hp
    rcases NeedControl.Allocation.captured_outcome n caller s with herr | ⟨act, t, hr, hframe, _⟩
    · rw [NeedControl.Allocation.supply_param_refused _ _ _ _ _ herr]
      exact ⟨w, .refl _, hs, fun _ _ => rfl⟩
    · have hstate : MInv w t := by rw [hframe]; exact ⟨hs.bound, hs.cells⟩
      cases hfind : lookupAssoc n (act.map ParameterActivation.needs |>.getD caller.needEnv) with
      | some addr =>
        rw [NeedControl.Allocation.supply_param_transports _ _ _ _ _ _ _ hr hfind]
        exact ⟨w, .refl _, hstate, fun _ _ => rfl⟩
      | none =>
        rw [NeedControl.Allocation.supply_unbound_param _ _ _ _ _ _ hr hfind]
        exact ⟨w, .refl _, minv_pushCell hstate ⟨⟨hsrc, hc⟩, trivial, trivial⟩, fun _ _ => rfl⟩
  · rw [NeedControl.Allocation.supply_nonparameter _ _ _ _ (fun n h => hp ⟨n, h⟩)]
    exact ⟨w, .refl _, minv_pushCell hs ⟨⟨hsrc, hc⟩, trivial, trivial⟩, fun _ _ => rfl⟩

/-- Rewriting one stored cell keeps the world when the rewrite keeps every cell minted. -/
theorem modifyCell_msound (w : MintWorld) (addr : Nat) (g : NeedCell → NeedCell)
    (hg : ∀ c, minted w c → minted w (g c)) :
    MSound w (modify fun s => { s with needs := s.needs.modify addr g }) (fun v _ => w = v) := by
  intro s hs
  rw [EvalM.modify_runState]
  refine ⟨w, .refl _, ⟨hs.bound, ?_⟩, fun _ _ => rfl⟩
  intro i cell hi
  rcases CallPlan.bookkeeping_get _ _ _ _ _ hi with ⟨_, old, ho, rfl⟩ | ⟨_, ho⟩
  · exact hg old (hs.cells i old ho)
  · exact hs.cells i cell ho

/-- The receiver and fallback of a `.Algorithm` link edge satisfy the edge's level condition. -/
theorem linkEdge_deep {c : LevelCond} {e r f : Expr} (h : linkEdge? e = some (r, f)) (he : deepExpr c e) :
    deepExpr c r ∧ deepExpr c f := by
  unfold linkEdge? at h
  split at h
  · split at h
    · cases h; exact ⟨he.1, he.2.1⟩
    · cases h
  · cases h

/-- A link's receiver supply keeps the world under either receiver evaluator. -/
theorem supplyReceiver_msound {w : MintWorld} (role : NeedInvocationRole) {source receiver : Expr} {caller : EvalCtx}
    (values : ValEnv) (hs : MExpr w source) (hr : MExpr w receiver) (hc : MCtx w caller) :
    MSound w (NeedLink.supplyReceiver role source receiver caller values) (fun v _ => w = v) := by
  unfold NeedLink.supplyReceiver
  split
  · exact allocateAs_msound _ ⟨hs, hc⟩
  · exact supplyNeed_msound _ hr hc

/-- Establishing a link's receiver cell keeps the world: it reads the recorded receiver, or supplies
    one from the link's minted suspension and records it. -/
theorem receiverCell_msound (w : MintWorld) (a : Nat) :
    MSound w (NeedLink.receiverCell a) (fun v _ => w = v) := by
  intro s hs
  unfold NeedLink.receiverCell
  rw [HeapInsertionBinderExits.get_bind_run]
  split
  · rename_i cell hc
    split
    · exact (MSound.pure (Q := fun v _ => w = v) _ rfl) s hs
    · split
      · rename_i source caller values hsusp
        split
        · rename_i receiver fb hl
          have hm := (hs.cells a cell hc).1
          rw [hsusp] at hm
          refine (MSound.bind (supplyReceiver_msound cell.invocation values hm.1 (linkEdge_deep hl hm.1).1 hm.2)
            (fun w' r _ hw => ?_)) s hs
          subst hw
          exact MSound.bind (modifyCell_msound w a _ (fun c hc => hc)) (fun _ _ _ hw => by subst hw; exact MSound.pure _ rfl)
        · exact (MSound.error _) s hs
      · exact (MSound.error _) s hs
  · exact (MSound.error _) s hs

/-- Supplying a plan's effective callee keeps the world on every route. -/
theorem supplyCallee_msound {w : MintWorld} {eff : NeedPlan.CallShape} (r : PlanRoute) (h1 : MExpr w eff.callee)
    (h2 : MCtx w eff.caller) : MSound w (NeedPlan.supplyCallee eff r) (fun v _ => w = v) := by
  unfold NeedPlan.supplyCallee
  split
  · exact allocateAs_msound _ ⟨h1, h2⟩
  · exact supplyNeed_msound _ h1 h2

/-- The scope-carrying parts of a written invocation's shape. -/
def MShape (w : MintWorld) (shape : NeedPlan.CallShape) : Prop :=
  MExpr w shape.callee ∧ MCtx w shape.caller ∧
    ∀ receiver name fallback, shape.form = .dot receiver name fallback → MExpr w receiver ∧ MExpr w fallback

/-- A minted shape stays minted in an extension. -/
theorem MShape.mono {w w' : MintWorld} (h : w.Le w') {shape : NeedPlan.CallShape} (hs : MShape w shape) :
    MShape w' shape :=
  ⟨hs.1.mono h, hs.2.1.mono h, fun r n f hf => ⟨(hs.2.2 r n f hf).1.mono h, (hs.2.2 r n f hf).2.mono h⟩⟩

/-- The shape of a minted written invocation is minted. -/
theorem ofSuspension_minted {w : MintWorld} {susp : NeedSuspension} {shape : NeedPlan.CallShape}
    (h : NeedPlan.ofSuspension? susp = some shape) (hs : minted w susp) : MShape w shape := by
  cases susp with
  | expression source caller values =>
    obtain ⟨hsrc, hc⟩ := hs
    simp only [NeedPlan.ofSuspension?, NeedPlan.callShape?] at h
    split at h
    · rename_i f args
      split at h
      all_goals first
        | (cases h; exact ⟨hsrc.1, hc, fun _ _ _ hf => nomatch hf⟩)
        | cases h
    · rename_i receiver name fallback args
      cases h
      exact ⟨⟨hsrc.1, hsrc.2.1, trivial⟩, hc, fun r n f hf => by cases hf; exact ⟨hsrc.1, hsrc.2.1⟩⟩
    · cases h
  | collector => cases h
  | ready => cases h
  | applied => cases h

/-- The effective callee of a minted shape and its caller are minted on every route. -/
theorem effective_minted {w : MintWorld} {shape : NeedPlan.CallShape} (hs : MShape w shape) (r : PlanRoute) :
    MExpr w (NeedPlan.effective shape r).callee ∧ MCtx w (NeedPlan.effective shape r).caller := by
  unfold NeedPlan.effective
  split
  · split
    · rename_i receiver name fallback hf
      exact ⟨(hs.2.2 receiver name fallback hf).2, hs.2.1⟩
    · exact ⟨hs.1, hs.2.1⟩
  · exact ⟨hs.1, hs.2.1⟩

/-- Decoding a call reference reads and writes no state. -/
theorem decodeCallRef_msound (w : MintWorld) (val : Result) :
    MSound w (decodeCallRef val) (fun v _ => w = v) := by
  unfold decodeCallRef
  split
  · exact MSound.pure _ rfl
  · exact MSound.error _

/-- The dialogue of `NeedLink.decodeCallee` at the production plan route, named for reuse. -/
noncomputable def decodeCalleeWitness (cell : Nat) :
    Sequential (fun rec => NeedLink.decodeCallee rec.planRoute.classify rec.demandNeedRecursive cell) := by
  dialogue

set_option maxHeartbeats 4000000 in
/-- **THE DECODED CALLEE.** Every request of `NeedLink.decodeCallee` at the production route meets
    its contract. The receiver demand has no precondition. Route classification asks its receiver
    probes with parts of the plan's shape, which is minted in the world of the plan's snapshot. The
    receiver, route and callee records keep the world. -/
theorem decode_callee_minted (cell : Nat) {v : MintWorld} {t : EvalState} (ht : MInv v t) :
    DialogueMinted (fun _ _ => True) v ((decodeCalleeWitness cell) t).1 := by
  dm_open
  apply dm_bind (R := fun _ _ => True)
  · dm_norm
    exact dm_const ht (MSound.conseq (receiverCell_msound v cell) (fun _ _ _ _ => trivial))
  intro v1 recv t1 hle1 ht1 _
  dm_norm
  apply dm_bind (R := fun _ _ => True)
  · dm_norm
    exact dm_ask ht1 trivial (fun _ _ _ _ => trivial)
  intro v2 res t2 hle2 ht2 _
  dm_norm
  obtain ⟨value, count⟩ := res
  dm_norm
  apply dm_bind (R := fun _ _ => True)
  · dm_norm
    exact dm_const ht2 (MSound.conseq (decodeCallRef_msound v2 _) (fun _ _ _ _ => trivial))
  intro v3 plan t3 hle3 ht3 _
  dm_norm
  apply dm_bind (R := fun v snap => MInv v snap)
  · dm_norm
    exact dm_const ht3 (fun u hu => ⟨v3, .refl _, hu, fun x hx => by cases hx; exact hu⟩)
  intro v4 snap t4 hle4 ht4 hsnap
  dm_norm
  dm_cases hcell
  · rw [mpr_val _ _ _ (by funext r; rw [hcell])]
    exact dm_const ht4 (MSound.error _)
  rename_i pc
  dm_cases hcal
  rotate_left
  · exact dm_const ht4 (MSound.pure (Q := fun _ _ => True) _ trivial)
  dm_cases hsh
  · exact dm_const ht4 (MSound.error _)
  rename_i shape
  have hshape : MShape v4 shape := ofSuspension_minted hsh (hsnap.cells plan pc hcell).1
  apply dm_bind (R := fun _ _ => True)
  · dm_norm
    apply dm_bind (R := fun _ _ => True)
    · dm_norm
      exact dm_const ht4 (fun u hu => ⟨v4, .refl _, hu, fun _ _ => trivial⟩)
    intro v5 snap5 t5 hle5 ht5 _
    dm_norm
    dm_cases hc5
    · rw [mpr_val _ _ _ (by funext r; rw [hc5])]
      exact dm_const ht5 (MSound.error _)
    rename_i c5
    dm_cases hr5
    rotate_left
    · exact dm_const ht5 (MSound.pure (Q := fun _ _ => True) _ trivial)
    have hs5 := hshape.mono hle5
    apply dm_bind (R := fun _ _ => True)
    · dm_norm
      dm_cases hf
      all_goals dm_norm
      all_goals (repeat dm_rec)
      · dm_cases hl
        · exact dm_const ht5 (MSound.pure (Q := fun _ _ => True) _ trivial)
        rename_i edge
        obtain ⟨receiver, fb⟩ := edge
        apply dm_bind (R := fun _ _ => True)
        · dm_norm; exact dm_ask ht5 ⟨(linkEdge_deep hl hs5.1).1, hs5.2.1⟩ (fun _ _ _ _ => trivial)
        intro v6 b t6 _ ht6 _
        dm_norm
        exact dm_const ht6 (by split <;> exact MSound.pure (Q := fun _ _ => True) _ trivial)
      · rename_i receiver name fb
        have hrv := hs5.2.2 receiver name fb hf
        apply dm_bind (R := fun _ _ => True)
        · dm_norm; exact dm_ask ht5 ⟨hrv.1, hs5.2.1⟩ (fun _ _ _ _ => trivial)
        intro v6 o t6 _ ht6 _
        dm_norm
        refine dm_const ht6 ?_
        split
        · exact MSound.error _
        · exact MSound.bind (inert_msound (inert_noteMemberAccess _ _ _) v6) (fun _ _ _ _ => MSound.pure (Q := fun _ _ => True) _ trivial)
        · exact MSound.pure _ trivial
    intro v6 r t6 _ ht6 _
    refine dm_const ht6 (fun s hs => ?_)
    rw [HeapInsertionBinderExits.get_bind_run]
    split
    · exact (MSound.pure (Q := fun _ _ => True) _ trivial) s hs
    · exact (MSound.bind (modifyCell_msound v6 plan (fun cell => { cell with route := some r }) (fun c hc => hc)) (fun _ _ _ _ => MSound.pure (Q := fun _ _ => True) r trivial)) s hs
  intro v7 r7 t7 hle7 ht7 _
  have he := effective_minted (hshape.mono hle7) r7
  refine dm_const ht7 ?_
  dsimp only
  split
  · exact MSound.bind (Q := fun _ _ => False) (MSound.error _) (fun _ _ _ h => h.elim)
  · exact MSound.bind (supplyCallee_msound r7 he.1 he.2) (fun w8 c _ hw => by
      subst hw
      exact MSound.bind (modifyCell_msound _ plan (fun cell => { cell with callee := some c }) (fun c hc => hc)) (fun _ _ _ _ => MSound.pure (Q := fun _ _ => True) c trivial))

/-- An attempt of an inert step is inert. -/
theorem inert_attempt {α : Type} {m : EvalM α} (h : Inert m) : Inert (evalAttempt m) := by
  intro s
  rw [HeapInsertionBinderExits.evalAttempt_run]
  have hm := h s
  split <;> exact hm

/-- A stored suspension of a described state is minted. -/
theorem susp_minted {w : MintWorld} {s : EvalState} (hs : MInv w s) {i : Nat} {susp : NeedSuspension}
    (h : Option.map NeedCell.suspension s.needs[i]? = some susp) : minted w susp := by
  cases hc : s.needs[i]? with
  | none => rw [hc] at h; cases h
  | some c => rw [hc] at h; cases h; exact (hs.cells i c hc).1

/-- A constant `none` answer meets every postcondition that `none` meets. -/
theorem dm_none {α : Type} {Q : MintWorld → Option α → Prop} {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hq : Q w none) : DialogueMinted Q w ((seq_const (pure none)) s).1 := dm_const hs (MSound.pure _ hq)

/-- The dialogue of `EvalBody.cellCalleeBinding?`, named for reuse by `aliasOriginBinding?`. -/
noncomputable def cellCalleeWitness (addr : Nat) : Sequential (fun rec => EvalBody.cellCalleeBinding? rec addr) := by
  dialogue

set_option maxHeartbeats 4000000 in
/-- **THE CELL'S WRITTEN CALLEE.** Reading the origin binding of a stored cell asks only about its
    minted written source in its own minted caller context. A lexical callee uses the derived
    `LevelNone` lookup contract at the minted level. -/
theorem cell_callee_minted (addr : Nat) {v : MintWorld} {t : EvalState} (ht : MInv v t) :
    DialogueMinted (fun u (x : Option (Algorithm × PropDef)) => minted u x) v ((cellCalleeWitness addr) t).1 := by
  dm_open
  apply dm_bind (R := fun v snap => MInv v snap)
  · dm_norm
    exact dm_const ht (fun u hu => ⟨v, .refl _, hu, fun x hx => by cases hx; exact hu⟩)
  · intro v3 snap t3 hle3 ht3 hsnap
    dm_norm
    dm_cases hc
    · rw [mpr_val _ _ _ (by funext r; rw [hc])]
      exact dm_none ht3 (fun x hx => nomatch hx)
    · rename_i susp
      have hsusp : minted v3 susp := susp_minted hsnap hc
      cases susp
      all_goals dm_norm
      all_goals (repeat dm_rec)
      all_goals (try rw [mpr_val _ _ _ (by funext r; rw [hc])])
      all_goals (first | exact dm_none ht3 (fun x hx => nomatch hx) | skip)
      rename_i source caller values
      obtain ⟨hsrc, hcaller⟩ := hsusp
      cases source
      all_goals dm_norm
      all_goals (repeat dm_rec)
      all_goals (first | exact dm_none ht3 (fun x hx => nomatch hx) | skip)
      case resolve n =>
        dm_cases hstk
        · exact dm_none ht3 (fun x hx => nomatch hx)
        · rename_i owner rest
          have howner : MAlg v3 owner := hcaller.1 owner (by rw [hstk]; exact List.mem_cons_self)
          apply dm_bind (R := fun u o => v3 = u ∧ ∀ r, o = .ok r → minted v3 r)
          · dm_norm
            exact dm_const ht3 (msound_keeps (inert_attempt (inert_stateFree (MemberSettled.sf_lookupLexicalPropertyRaw _ _ _)))
              (okPost_attempt (dPost_lookupLexicalPropertyRaw (c := mintedLevel v3) howner hcaller)) v3)
          · rintro u o t4 _ ht4 ⟨rfl, ho⟩
            dm_norm
            dm_cases hO
            · exact dm_none ht4 (fun x hx => nomatch hx)
            · rename_i resolved
              have hr := ho resolved rfl
              obtain ⟨owner', binding, alg, oa, oadm⟩ := resolved
              cases alg
              all_goals dm_norm
              all_goals (repeat dm_rec)
              case alias => exact dm_ask ht4 ⟨hr.2.2, hcaller⟩ (fun _ _ _ h => h)
              all_goals exact dm_const ht4 (MSound.pure _ (fun x hx => by cases hx; exact ⟨hr.1, hr.2.1⟩))
      case dotMember receiver name fb args =>
        cases args
        all_goals dm_norm
        all_goals (repeat dm_rec)
        all_goals (first | exact dm_none ht3 (fun x hx => nomatch hx) | skip)
        apply dm_bind (R := fun v o => ∀ x, o = .ok x → minted v x)
        · dm_norm
          apply dm_attempt (R := fun v x => CallPostM v (.projectNeedStructuralMember receiver caller) x)
          · dm_norm; exact dm_ask ht3 ⟨hsrc.1, hcaller⟩ (fun _ _ _ h => h)
          · intro v o _ h x hx; exact h x hx
        · intro v4 o t4 hle4 ht4 ho
          dm_norm
          dm_cases hO
          · exact dm_none ht4 (fun x hx => nomatch hx)
          · rename_i sel
            have hsel := ho sel rfl
            cases sel
            all_goals dm_norm
            all_goals (repeat dm_rec)
            all_goals (first | exact dm_none ht4 (fun x hx => nomatch hx) | skip)
            rename_i selected
            have hselected : MAlg v4 selected := hsel selected rfl
            apply dm_bind (R := fun v o => ∀ x, o = .ok x → minted v x)
            · dm_norm
              apply dm_attempt (R := fun v x => CallPostM v (.resolveAliasStructure selected caller) x)
              · dm_norm; exact dm_ask ht4 ⟨hselected, hcaller.mono hle4⟩ (fun _ _ _ h => h)
              · intro v o _ h x hx; exact h x hx
            · intro v5 o t5 hle5 ht5 ho5
              dm_norm
              dm_cases hO5
              · exact dm_none ht5 (fun x hx => nomatch hx)
              · rename_i cont
                have hcont := ho5 cont rfl
                cases cont
                all_goals dm_norm
                all_goals (repeat dm_rec)
                all_goals (first | exact dm_none ht5 (fun x hx => nomatch hx) | skip)
                rename_i container
                have hcontainer : MAlg v5 container := hcont container rfl
                dm_cases hp
                · exact dm_none ht5 (fun x hx => nomatch hx)
                · rename_i property
                  have hprop : MAlg v5 property.alg := deep_lookupPropDefAny hcontainer hp
                  have hwm := childOfInContext_minted hcontainer hprop ((hcaller.mono hle4).mono hle5)
                  dm_cases hw
                  case alias => exact dm_ask ht5 ⟨hwm, (hcaller.mono hle4).mono hle5⟩ (fun _ _ _ h => h)
                  all_goals rw [mpr_val _ _ _ (by funext r; rw [hw])]
                  all_goals exact dm_const ht5 (MSound.pure _ (fun x hx => by cases hx; exact ⟨hcontainer, deepProp_of_alg hprop⟩))

/-- **THE BARE ALIAS READ.** A parameter row asks for its parameter in the context with the alias
    pushed on the caller. Any other runtime target establishes the binding cell, notes the
    retained-cell admission and demands the cell. A non-alias algorithm issues one zero-argument
    demand in the entry world and state. Family dispatch behind that request stays in
    `DialogueBodyMintedRest`. -/
theorem alias_value_dialogue_minted (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld}
    {s : EvalState} (hs : MInv w s) (hc : CallPreM w (.aliasValue wired ctx env)) :
    DialogueMinted (fun v x => CallPostM v (.aliasValue wired ctx env) x) w
      (body (.aliasValue wired ctx env) s) := by
  obtain ⟨ha, hctx⟩ := hc
  cases wired
  case alias p o ps t id ref =>
    cases t
    all_goals dm_norm
    all_goals (repeat dm_rec)
    case param x =>
      exact dm_ask hs ⟨trivial, push_minted ha hctx⟩ (fun _ _ _ _ => ⟨trivial, trivial⟩)
    all_goals
      apply dm_bind (R := fun _ _ => True)
      · dm_norm
        exact dm_const hs (aliasBindingCell_msound ha ha.2.2.2 hctx)
      · intro v cell s1 hle hs1 _
        dm_norm
        apply dm_bind (R := fun u _ => v = u)
        · dm_norm
          exact dm_const hs1 (inert_msound (inert_cellInputsStep _) v)
        · rintro u _ s2 _ hs2 rfl
          dm_norm
          apply dm_bind (R := fun u _ => v = u)
          · dm_norm
            exact dm_const hs2 (inert_msound (fun _ => ⟨rfl, rfl⟩) v)
          · rintro u entered s3 _ hs3 rfl
            dm_norm
            apply dm_bind (R := fun u _ => v = u)
            · dm_norm
              exact dm_const hs3 (inert_msound (inert_cellInputsStep _) v)
            · rintro u _ s4 _ hs4 rfl
              dm_norm
              apply dm_bind (R := fun _ _ => True)
              · dm_norm
                apply dm_attempt (R := fun _ _ => True)
                · dm_norm
                  exact dm_ask hs4 trivial (fun _ _ _ _ => trivial)
                · intros; trivial
              · intro v5 outcome s5 _ hs5 _
                dm_norm
                refine dm_const hs5 (MSound.bind (inert_msound (inert_cellInputsStep _) v5) ?_)
                rintro u _ - rfl
                cases outcome with
                | ok value => exact MSound.pure _ ⟨trivial, trivial⟩
                | error e => exact MSound.error _
  all_goals (dm_norm; exact dm_ask hs ⟨ha, hctx⟩ (fun _ _ _ _ => ⟨trivial, trivial⟩))

set_option maxHeartbeats 4000000 in
/-- **THE PUBLICATION ORIGIN OF AN ALIAS.** The value chase is one request. A runtime-target alias
    establishes its binding cell and asks the intrinsic route of a `.Algorithm` link in the cell's
    own caller context. It then reads the decoded plan's callee cell or the binding cell itself
    through `cellCalleeBinding?`. -/
theorem origin_binding_dialogue_minted (a : Algorithm) (ctx : EvalCtx) {w : MintWorld} {s : EvalState}
    (hs : MInv w s) (hc : CallPreM w (.aliasOriginBinding? a ctx)) :
    DialogueMinted (fun v x => CallPostM v (.aliasOriginBinding? a ctx) x) w
      (body (.aliasOriginBinding? a ctx) s) := by
  obtain ⟨ha, hctx⟩ := hc
  dm_norm
  apply dm_bind (R := fun v o => ∀ x, o = .ok x → minted v x)
  · dm_norm
    apply dm_attempt (R := fun v x => CallPostM v (.resolveAliasValueTarget a ctx) x)
    · dm_norm; exact dm_ask hs ⟨ha, hctx⟩ (fun _ _ _ h => h)
    · intro v o _ h x hx; exact h x hx
  · intro v o t hle ht ho
    dm_norm
    dm_cases hO
    · exact dm_none ht (fun x hx => nomatch hx)
    rename_i term
    have hterm := ho term rfl
    cases term
    all_goals dm_norm
    all_goals (repeat dm_rec)
    case plain => exact dm_none ht (fun x hx => nomatch hx)
    case binding owner binding alg nested =>
      exact dm_const ht (MSound.pure _ (fun x hx => by cases hx; exact ⟨hterm.1, hterm.2.1⟩))
    rename_i alias nested
    cases alias
    all_goals dm_norm
    all_goals (repeat dm_rec)
    all_goals (first | exact dm_none ht (fun x hx => nomatch hx) | skip)
    rename_i p o ps tgt id ref
    have hal : MAlg v (.alias p o ps tgt id ref) := hterm
    apply dm_bind (R := fun _ _ => True)
    · dm_norm
      exact dm_const ht (aliasBindingCell_msound hal hal.2.2.2 (hctx.mono hle))
    · intro v1 cell t1 hle1 ht1 _
      dm_norm
      apply dm_bind (R := fun v snap => MInv v snap)
      · dm_norm
        exact dm_const ht1 (fun u hu => ⟨v1, .refl _, hu, fun x hx => by cases hx; exact hu⟩)
      · intro v2 snap t2 hle2 ht2 hsnap
        dm_norm
        dm_cases hcell
        · rw [mpr_val _ _ _ (by funext r; rw [hcell])]
          change DialogueMinted _ v2 ((cellCalleeWitness cell) t2).1
          exact cell_callee_minted cell ht2
        rename_i susp
        have hsusp : minted v2 susp := susp_minted hsnap hcell
        cases susp
        all_goals dm_norm
        all_goals (repeat dm_rec)
        all_goals (try rw [mpr_val _ _ _ (by funext r; rw [hcell])])
        all_goals (first | (change DialogueMinted _ v2 ((cellCalleeWitness cell) t2).1; exact cell_callee_minted cell ht2) | skip)
        rename_i source caller values
        obtain ⟨hsrc, hcaller⟩ := hsusp
        dm_cases hl
        · change DialogueMinted _ v2 ((cellCalleeWitness cell) t2).1
          exact cell_callee_minted cell ht2
        rename_i edge
        obtain ⟨receiver, fb⟩ := edge
        have hrecv := (linkEdge_deep hl hsrc).1
        apply dm_bind (R := fun _ _ => True)
        · dm_norm
          exact dm_ask ht2 ⟨hrecv, hcaller⟩ (fun _ _ _ _ => trivial)
        · intro v3 b t3 hle3 ht3 _
          dm_norm
          apply dm_ite
          · intro hb
            dm_norm
            apply dm_bind (R := fun _ _ => True)
            · dm_norm
              apply dm_attempt (R := fun _ _ => True)
              · change DialogueMinted _ v3 ((decodeCalleeWitness cell) t3).1
                exact decode_callee_minted cell ht3
              · intros; trivial
            intro v4 o t4 _ ht4 _
            dm_norm
            dm_cases hD
            · exact dm_none ht4 (fun x hx => nomatch hx)
            · change DialogueMinted _ v4 ((cellCalleeWitness _) t4).1
              exact cell_callee_minted _ ht4
          · intro hb
            dm_norm
            change DialogueMinted _ v3 ((cellCalleeWitness cell) t3).1
            exact cell_callee_minted cell ht3

/-! ## 7. The remaining obligation

`dischargedCall` names the calls whose body dialogues are proved here or in
`ActivationChainMinting` (§ 5 wrappers). The open obligation is the same statement over the other
calls, and it implies the full `DialogueBodyMinted`. Family dispatch is part of it:
`family_dispatch_requests` gives the exact request and entry state through which a bare alias read
reaches it. -/

/-- Production calls whose complete body dialogues preserve minting. -/
def dischargedCall : EvalCall → Bool
  | .resolveAliasChase .. | .resolveAliasTarget .. | .resolveAliasStructure .. | .resolveAliasValueTarget ..
  | .aliasStepIsRuntime .. | .lookupLexicalProperty .. | .lookupLexicalValueProperty ..
  | .algorithmIntrinsicRoute .. | .needPlanNormalizeCallee .. | .projectNeedCallable ..
  | .evalAlgOutputPreparedCore .. | .evalAlgOutputCountedCore ..
  | .aliasValue .. | .aliasOriginBinding? .. => true
  | _ => false

/-- The checked body dialogues. -/
theorem discharged_dialogue_minted (c : EvalCall) (w : MintWorld) (s : EvalState) (hd : dischargedCall c = true)
    (hs : MInv w s) (hc : CallPreM w c) : DialogueMinted (fun v x => CallPostM v c x) w (body c s) := by
  cases c
  all_goals first | exact absurd hd Bool.false_ne_true | skip
  case resolveAliasChase fc pr a ctx vis last => exact chase_dialogue_minted fc pr a ctx vis last hs hc
  case resolveAliasTarget => exact invocation_dialogue_minted hs hc
  case resolveAliasStructure => exact structure_dialogue_minted hs hc
  case resolveAliasValueTarget => exact value_dialogue_minted hs hc
  case aliasStepIsRuntime step target ctx vis => exact route_probe_dialogue_minted step target ctx vis hs hc
  case lookupLexicalProperty a name ctx => exact lookup_dialogue_minted a name ctx hs hc
  case lookupLexicalValueProperty a name ctx => exact value_lookup_dialogue_minted a name ctx hs hc
  case algorithmIntrinsicRoute receiver ctx => exact intrinsic_route_dialogue_minted receiver ctx hs hc
  case needPlanNormalizeCallee a ctx => exact normalize_callee_dialogue_minted a ctx hs hc
  case projectNeedCallable addr => exact project_callable_dialogue_minted addr hs
  case evalAlgOutputPreparedCore a ctx env => exact prepared_dialogue_minted a ctx env hs hc
  case evalAlgOutputCountedCore a ctx env => exact counted_body_dialogue_minted a ctx env hs hc
  case aliasValue wired ctx env => exact alias_value_dialogue_minted wired ctx env hs hc
  case aliasOriginBinding? a ctx => exact origin_binding_dialogue_minted a ctx hs hc

/-- **THE OPEN OBLIGATION.** `DialogueBodyMinted` for the calls outside `dischargedCall`. -/
def DialogueBodyMintedRest : Prop :=
  ∀ c w s, dischargedCall c = false → MInv w s → CallPreM w c →
    DialogueMinted (fun v x => CallPostM v c x) w (body c s)

/-- **THE FAMILY-DISPATCH PREMISE.** A bare read of a clause family `fam` from entry state `s` makes
    one request: the zero-argument demand of `fam` in the same context, at `s`, with the inputs
    `alias_value_dialogue_minted` checks in the entry world. That body asks the argumentless
    conditional call at `s`, whose body asks `.evalNeedFamilySupply fam [] ctx env "conditional"`
    at `s`. None of the three requested bodies is in `dischargedCall`. The last one runs the clause
    binder and then the counted reader. `selected_branch_request` covers its activation step. -/
theorem family_dispatch_requests (p : Option ScopeCtx) (o : List Expr) (bs : List CondBranch)
    (id : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    body (.aliasValue (.conditional p o bs id) ctx env) s =
      .ask (.evalZeroArgumentDemandOutputCounted (.conditional p o bs id) ctx env) s Dialogue.done ∧
    body (.evalZeroArgumentDemandOutputCounted (.conditional p o bs id) ctx env) s =
      .ask (.evalConditionalCallCounted (.conditional p o bs id) [] ctx env "conditional") s Dialogue.done ∧
    body (.evalConditionalCallCounted (.conditional p o bs id) [] ctx env "conditional") s =
      .ask (.evalNeedFamilySupply (.conditional p o bs id) [] ctx env "conditional") s Dialogue.done :=
  ⟨rfl, rfl, rfl⟩

theorem dialogueBodyMinted_of_rest (h : DialogueBodyMintedRest) : DialogueBodyMinted := by
  intro c w s hs hc
  cases hd : dischargedCall c
  · exact h c w s hd hs hc
  · exact discharged_dialogue_minted c w s hd hs hc

/-- The narrowed obligation is equivalent to the full one. -/
theorem dialogueBodyMinted_iff_rest : DialogueBodyMinted ↔ DialogueBodyMintedRest :=
  ⟨fun h c w s _ => h c w s, dialogueBodyMinted_of_rest⟩

/-- Endpoint preservation on the remaining bodies, with no intermediate request obligation. -/
def BodyMintedRest : Prop :=
  ∀ rec, RecMinted rec → ∀ c w, dischargedCall c = false → CallPreM w c →
    MSound w (evalStep rec c) (fun v x => CallPostM v c x)

theorem bodyMinted_iff_rest : BodyMinted ↔ BodyMintedRest := by
  constructor
  · exact fun h rec hr c w _ => h rec hr c w
  · intro h rec hr c w hc
    cases hd : dischargedCall c
    · exact h rec hr c w hd hc
    · exact body_endpoint_of_dialogue (fun s hs => discharged_dialogue_minted c w s hd hs hc) rec hr

/-- `public_chase_association` conditional on the narrowed obligation. -/
theorem public_chase_association_of_rest (h : DialogueBodyMintedRest) (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result) (outer : Nat → List (Option Nat)),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      (ProductionCompletes (evalUnbounded root) EvalState.empty → ∃ n,
        (history (fun _ _ => false) n root EvalState.empty).answer =
          (evalUnbounded root).runState EvalState.empty) ∧
      ∀ fc pr a ctx keys last s,
        ObservedAt root EvalState.empty (.resolveAliasChase fc pr a ctx keys last) s → MintedChain outer a.parent :=
  public_chase_association (dialogueBodyMinted_of_rest h) program rows

/-- `public_chase_repeat` conditional on the narrowed obligation. -/
theorem public_chase_repeat_of_rest (h : DialogueBodyMintedRest) (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ a (past : List Algorithm), ObservedChaseAlgorithm root a → (∀ b ∈ past, ObservedChaseAlgorithm root b) →
        (chainComponent a ∈ past.map chainComponent ↔ nearestComponent a ∈ past.map nearestComponent) :=
  public_chase_repeat (dialogueBodyMinted_of_rest h) program rows

/-- `public_minted` conditional on the narrowed obligation. -/
theorem public_minted_of_rest (h : DialogueBodyMintedRest) (e : Expr) (rows : RootRowInputs) (w : MintWorld) :
    MSound w (runResultM e rows) (fun _ _ => True) :=
  public_minted (dialogueBodyMinted_of_rest h).endpoints e rows w

/-- The unrestricted public endpoint already follows from the remaining endpoint contracts alone. -/
theorem public_minted_of_endpoint_rest (h : BodyMintedRest) (e : Expr) (rows : RootRowInputs) (w : MintWorld) :
    MSound w (runResultM e rows) (fun _ _ => True) :=
  public_minted (bodyMinted_iff_rest.mpr h) e rows w

/-! ## 8. Installer controls

Body entry records an activation exactly under its control `entryRecords`: the invocation mark, a
parameter, or a property that is not exported. A property-style read never carries the mark. Family
dispatch always records one. A recording installer takes the index `s.lexicalActivations.size`,
which the world describing `s` calls `w.bound`. The entry world then stops describing the state,
so a dialogue crossing an installer continues in the world minted at that index over the installed
level's parent chain (`prepared_dialogue_minted` does so at body entry). The closing examples run
both outcomes of the control on one concrete block. -/

open KatLang.WhileRoundProduction (entryRecords enteredActivation)

/-- An unmarked parameterless body with only exported members leaves the state unchanged. -/
theorem enter_skips (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (h : entryRecords a ctx = false) : (enterAlgorithmBody a ctx env).runState s = (.ok (ctx.push a), s) := by
  simp [WhileRoundProduction.enter_run, WhileRoundProduction.enteredCtx, WhileRoundProduction.enteredState, h]

/-- A recording entry marks the head with the next index and appends the activation for this entry. -/
theorem enter_installs (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (h : entryRecords a ctx = true) :
    (enterAlgorithmBody a ctx env).runState s =
      (.ok { ctx.push a with headScope := some (a.asScopeCtx.withActivation s.lexicalActivations.size) },
        { s with lexicalActivations := s.lexicalActivations.push (enteredActivation a ctx env) }) := by
  simp [WhileRoundProduction.enter_run, WhileRoundProduction.enteredCtx, WhileRoundProduction.enteredState, h]

private theorem minv_push {w : MintWorld} {s : EvalState} (hs : MInv w s) (chain : List (Option Nat))
    (act : ParameterActivation) :
    MInv (w.mint chain) { s with lexicalActivations := s.lexicalActivations.push act } :=
  ⟨by simp [hs.bound], fun i c h => Minted.mono (w.le_mint chain) c (hs.cells i c h)⟩

private theorem not_minv_push {w : MintWorld} {s : EvalState} (hs : MInv w s) (act : ParameterActivation) :
    ¬ MInv w { s with lexicalActivations := s.lexicalActivations.push act } := fun h => by
  have := h.bound
  rw [hs.bound] at this
  simp at this

/-- **BODY ENTRY MOVES THE WORLD.** From a state the world `w` describes, an installing entry leaves
    a state `w` cannot describe. The world minted at `w.bound` over the algorithm's parent chain
    describes it, the entered head level is activated at `w.bound`, and that index sits over the
    parent chain in the new world. -/
theorem enter_requires_mint {w : MintWorld} {s : EvalState} (hs : MInv w s) (a : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) (h : entryRecords a ctx = true) :
    ¬ MInv w ((enterAlgorithmBody a ctx env).runState s).2 ∧
    MInv (w.mint (ScopeCtx.activationChain a.parent)) ((enterAlgorithmBody a ctx env).runState s).2 ∧
    ((enterAlgorithmBody a ctx env).runState s).1 =
      .ok { ctx.push a with headScope := some (a.asScopeCtx.withActivation w.bound) } ∧
    (w.mint (ScopeCtx.activationChain a.parent)).outer w.bound = ScopeCtx.activationChain a.parent := by
  have hrun := enter_installs a ctx env s h
  refine ⟨?_, ?_, ?_, MintWorld.mint_outer_self w _⟩ <;> rw [hrun]
  · exact not_minv_push hs _
  · exact minv_push hs _ _
  · rw [hs.bound]

/-- Body entry outside the control keeps the world: the state is unchanged. -/
theorem enter_keeps_world {w : MintWorld} {s : EvalState} (hs : MInv w s) (a : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) (h : entryRecords a ctx = false) :
    MInv w ((enterAlgorithmBody a ctx env).runState s).2 ∧
    ((enterAlgorithmBody a ctx env).runState s).1 = .ok (ctx.push a) := by
  rw [enter_skips a ctx env s h]
  exact ⟨hs, rfl⟩

/-- **FAMILY DISPATCH MOVES THE WORLD.** The selected clause body is always installed: the entry
    world stops describing the state, and the world minted at its bound over the family's parent
    chain describes it. -/
theorem dispatch_requires_mint {w : MintWorld} {s : EvalState} (hs : MInv w s) (callee body : Algorithm)
    (names : List Ident) (ctx : EvalCtx) (env : ValEnv) :
    ¬ MInv w ((wireSelectedBranchBody callee body names ctx env).runState s).2 ∧
    MInv (w.mint (ScopeCtx.activationChain callee.parent)) ((wireSelectedBranchBody callee body names ctx env).runState s).2 ∧
    ((wireSelectedBranchBody callee body names ctx env).runState s).1 =
      .ok (body.withParent (some (.mk callee.parent names callee.opens callee.props callee.output
        callee.branches (some w.bound) callee.declarationId))) := by
  unfold wireSelectedBranchBody
  simp only [EvalM.bind_runState, OwnerContextStability.recordParameterActivation_run]
  exact ⟨not_minv_push hs _, minv_push hs _ _, by rw [hs.bound]; rfl⟩

/-- After a successful family match, the selected branch, its context and the state satisfy
    the ordinary output reader's precondition in the world minted over the family's parent. -/
theorem selected_branch_request {w : MintWorld} {callee : Algorithm} {ctx : EvalCtx} (env : ValEnv)
    (branch : CondBranch) (bindings : NeedEnv) (ha : MAlg w callee) (hc : MCtx w ctx) (hb : MAlg w branch.body) :
    MSound w (needActivateBranch callee ctx env branch bindings) (fun v r =>
      v = w.mint (ScopeCtx.activationChain callee.parent) ∧ CallPreM v (.evalAlgOutputCountedCore r.1 r.2.1 r.2.2)) := by
  unfold needActivateBranch
  refine MSound.bind (Q := fun v next => v = w ∧ MCtx v next) ?_ ?_
  · intro s hs
    rw [WhileRoundProduction.needBindingContext_run]
    exact ⟨w, .refl _, ⟨hs.bound, hs.cells⟩, fun x hx => by cases hx; exact ⟨rfl, push_minted ha hc⟩⟩
  · rintro u next _ ⟨hu, hn⟩ s hs
    subst u
    let names := bindings.map Prod.fst
    let values := ValEnv.shadow env names
    have hbody := (wireSelectedBranchBody_minted callee branch.body names next values w s hs.bound ha hb).2.2
    have hstate := (dispatch_requires_mint hs callee branch.body names next values).2.1
    let v := w.mint (ScopeCtx.activationChain callee.parent)
    refine ⟨v, w.le_mint _, ?_⟩
    rw [EvalM.bind_runState]
    generalize (wireSelectedBranchBody callee branch.body names next values).runState s = reply at hbody hstate ⊢
    rcases reply with ⟨out, t⟩
    cases out with
    | error err => exact ⟨hstate, fun _ h => nomatch h⟩
    | ok b => exact ⟨hstate, fun x hx => by cases hx; exact ⟨rfl, hbody b rfl, hn.mono (w.le_mint _)⟩⟩

/-- A property read disregards the caller's invocation mark. Its actual exit state either
    appends the inherited, unmarked activation or stays unchanged according to the body alone. -/
theorem property_entry_control (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) (bc : Nat) (s : EvalState) :
    ((enterPropertyOwnerBody a ctx env bc).runState s).2 =
      if WhileRoundProduction.recordsActivation a then
        { s with lexicalActivations :=
            s.lexicalActivations.push (enteredActivation a { ctx with bindingContext := bc, enteringInvocation := false } env) }
      else s := by
  simp [PropertyOwnerContext.enterPropertyOwnerBody_run, WhileRoundProduction.enteredState, entryRecords]

/-! Concrete controls: one parameterless block with no properties. Read in value position it
    installs nothing; under the invocation mark it installs index 0. -/

def controlBlock : Algorithm := .mk none [] [] [] [.num 1] none

example : entryRecords controlBlock { callStack := [] } = false := rfl
example : entryRecords controlBlock { callStack := [], enteringInvocation := true } = true := rfl
example : ((enterAlgorithmBody controlBlock { callStack := [] } []).runState EvalState.empty).2.lexicalActivations.size = 0 := rfl
example : ((enterAlgorithmBody controlBlock { callStack := [], enteringInvocation := true } []).runState
    EvalState.empty).2.lexicalActivations.size = 1 := rfl
example : ((enterPropertyOwnerBody controlBlock { callStack := [], enteringInvocation := true } [] 7).runState
    EvalState.empty).2 = EvalState.empty := rfl
example : ¬ MInv MintWorld.empty
    ((enterAlgorithmBody controlBlock { callStack := [], enteringInvocation := true } []).runState EvalState.empty).2 :=
  (enter_requires_mint minv_empty controlBlock _ [] rfl).1

/-! Caller and clause-activation controls. Minting holds trivially at unactivated levels, so
    minting alone does not detect a parameter row read without its caller or a selected clause
    wired without its activation. The statements below pin both against the production
    definitions. The family guard observes the request after binding, so it also catches dispatch
    passing an unwired body or the wrong context to the reader. -/

/-- **THE PARAMETER ROW KEEPS ITS CALLER.** A parameter-target alias is read by exactly one request:
    the parameter, in the context with the alias pushed on the caller, at the entry state. -/
theorem alias_param_request (p : Option ScopeCtx) (o : List Expr) (ps : List PropDef) (x : Ident)
    (id : Option PropertyIdentity) (ref : Bool) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    body (.aliasValue (.alias p o ps (.param x) id ref) ctx env) s =
      .ask (.evalCounted (.param x) (ctx.push (.alias p o ps (.param x) id ref)) env) s Dialogue.done := rfl

/-- One clause family over `controlBlock`, binding `x`. -/
def controlFamily : Algorithm := .conditional none [] [⟨.bind "x", controlBlock⟩]

/-- The production dispatch asks the counted reader with the family pushed onto the original
    caller, `x` bound to cell 0, and the body wired to the one installed invocation activation. -/
def family_reader_request : Bool :=
  let probe : EvalRec := fun
    | .evalAlgOutputCountedCore clause next _ => do
      let s ← get
      let keepsCaller := match next.callStack with
        | [.conditional .., .builtin .ifBuiltin] => true
        | _ => false
      pure (.bool (keepsCaller && next.needEnv == [("x", 0)] &&
        s.lexicalActivations.size == 1 && (s.lexicalActivations[0]?.map (·.ownsInvocation)) == some true &&
        (clause.parent.bind ScopeCtx.activation) == some 0), 1)
    | _ => throw (Error.illegalInEval "unexpected family dispatch request")
  let entry := { EvalState.empty with needs := #[{ suspension := .ready (.bool true, 1) }] }
  let call := EvalCall.evalNeedFamilySupply controlFamily [0] { callStack := [.builtin .ifBuiltin] } [] "conditional"
  match ((evalStep probe call).runState entry).1 with
  | .ok (.bool true, 1) => true
  | _ => false

#guard family_reader_request

end KatLang.ActivationChainDialogues
