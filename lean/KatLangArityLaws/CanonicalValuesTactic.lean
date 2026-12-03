import KatLangArityLaws.CanonicalValues

open KatLang KatLang.AddressInvariant KatLang.EvaluatorCore

/-!
# Q-50 (VAL-03): the syntax-directed `CSound` procedure

`cs_tac` proves a goal `CSound m Q` by symbolic execution of `m`, in the manner of `ht_tac`
(`AddressInvariantTactic`, whose term classification, `match` reduction and unfolding it reuses):
`pure`, binds of binds, `<$>`, local definitions, `match` and `if` are normalized or split; a bind
whose head is an ATOMIC operation is cut at THE TYPE-DIRECTED POSTCONDITION of the head's result
type (`canon`), so the continuation receives that fact as a hypothesis. An atomic operation is a
recursive call `rec c` (contract `CallPreC c` / `CallPostC c` from the hypothesis `RecCanon rec`),
a helper with a registered contract (`cs_spec`), a callback with a local contract hypothesis, or
an unregistered non-recursive helper, which is unfolded in its own subgoal. Because canonicity is
heap-independent, no precondition is threaded: the facts a leaf needs are ordinary hypotheses.

The leaves are the operations' input requirements and the final postcondition, closed by
`cs_leaf`: `canon` is unfolded along the structure of the term (`cs_simp`), the forward lemmas
(`cs_fwd`) saturate the hypotheses — reading a cell of a `CInv` state — and the backward lemmas
(`cs_lemmas`) close the goal by `htBwd`.
-/

namespace KatLang.CanonicalValues

/-! ## Structural lemmas the procedure applies -/

theorem CSound.pure_bind {α β : Type} {x : α} {f : α → EvalM β} {Q : β → Prop}
    (h : CSound (f x) Q) : CSound (Pure.pure x >>= f) Q :=
  CSound.of_run (fun s => by rw [EvalM.bind_runState]; rfl) h

theorem CSound.bind_assoc {α β γ : Type} {m : EvalM α} {g : α → EvalM β} {f : β → EvalM γ}
    {Q : γ → Prop} (h : CSound (m >>= fun x => g x >>= f) Q) : CSound ((m >>= g) >>= f) Q := by
  refine CSound.of_run (fun s => ?_) h
  rw [EvalM.bind_runState, EvalM.bind_runState, EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o with
  | error e => rfl
  | ok x => dsimp only; rw [EvalM.bind_runState]

theorem CSound.map_bind {α β γ : Type} {m : EvalM α} {g : α → β} {f : β → EvalM γ} {Q : γ → Prop}
    (h : CSound (m >>= fun x => f (g x)) Q) : CSound ((g <$> m) >>= f) Q := by
  refine CSound.of_run (fun s => ?_) h
  rw [EvalM.bind_runState, KatLang.CallPlan.map_run, EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o <;> rfl

theorem CSound.map_tail {α β : Type} {m : EvalM α} {g : α → β} {Q : β → Prop}
    (h : CSound (m >>= fun x => Pure.pure (g x)) Q) : CSound (g <$> m) Q := by
  refine CSound.of_run (fun s => ?_) h
  rw [KatLang.CallPlan.map_run, EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o <;> rfl

theorem CSound.throw_bind {α β : Type} {Q : β → Prop} (e : Error) (f : α → EvalM β) :
    CSound ((MonadExcept.throw e : EvalM α) >>= f) Q := by
  intro s vs
  rw [EvalM.bind_runState]
  exact ⟨vs, fun _ h => by cases h⟩

theorem CSound.error_bind {α β : Type} {Q : β → Prop} (e : Error) (f : α → EvalM β) :
    CSound ((EvalM.error e : EvalM α) >>= f) Q := by
  intro s vs
  rw [EvalM.bind_runState]
  exact ⟨vs, fun _ h => by cases h⟩

/-- THE CUT at a bind: the head at the type-directed postcondition of its result type. -/
theorem CSound.cut {α β : Type} [Canonical α] {m : EvalM α} {f : α → EvalM β} {R : β → Prop}
    (hm : CSound m (fun a => canon a)) (hf : ∀ a, canon a → CSound (f a) R) : CSound (m >>= f) R :=
  CSound.bind hm hf

/-- An atomic operation in tail position: its type-directed postcondition, then the consequence. -/
theorem CSound.tail {α : Type} [Canonical α] {m : EvalM α} {R : α → Prop}
    (hm : CSound m (fun a => canon a)) (hq : ∀ a, canon a → R a) : CSound m R :=
  CSound.conseq hm hq

/-- A recursive call under its contract, at the type-directed postcondition. -/
theorem CSound.rec_call {rec : EvalRec} (hrec : RecCanon rec) {c : EvalCall} {R : c.Ret → Prop}
    (hpre : CallPreC c) (hpost : ∀ x, CallPostC c x → R x) : CSound (rec c) R :=
  CSound.conseq (hrec c hpre) hpost

/-! ### Type-directed forms of the wrappers -/

theorem CSound.attempt_canon {α : Type} [Canonical α] {m : EvalM α}
    (hm : CSound m (fun a => canon a)) : CSound (evalAttempt m) (fun r => canon r) :=
  CSound.attempt hm

theorem CSound.withCtx_canon {α : Type} [Canonical α] {m : EvalM α} (c : String)
    (hm : CSound m (fun a => canon a)) : CSound (KatLang.withCtx c m) (fun a => canon a) :=
  CSound.withCtx c hm

theorem CSound.withMissingOutputCtx_canon {α : Type} [Canonical α] {m : EvalM α} (c : String)
    (hm : CSound m (fun a => canon a)) : CSound (KatLang.withMissingOutputCtx c m) (fun a => canon a) :=
  CSound.withMissingOutputCtx c hm

theorem CSound.withNestedMissingOutput_canon {α : Type} [Canonical α] {m : EvalM α}
    (hm : CSound m (fun a => canon a)) : CSound (KatLang.withNestedMissingOutput m) (fun a => canon a) :=
  CSound.withNestedMissingOutput hm

theorem CSound.withMissingOutputNesting_canon {α : Type} [Canonical α] {m : EvalM α} (nested : Bool)
    (hm : CSound m (fun a => canon a)) :
    CSound (KatLang.withMissingOutputNesting nested m) (fun a => canon a) :=
  CSound.withMissingOutputNesting nested hm

theorem CSound.servingDetached_canon {α : Type} [Canonical α] {m : EvalM α} (owners : List Nat)
    (hm : CSound m (fun a => canon a)) : CSound (KatLang.servingDetached owners m) (fun a => canon a) :=
  CSound.servingDetached owners hm

theorem CSound.tryCatch_canon {α : Type} [Canonical α] {m : EvalM α} {handler : Error → EvalM α}
    (hm : CSound m (fun a => canon a)) (hh : ∀ e, CSound (handler e) (fun a => canon a)) :
    CSound (tryCatchThe Error m handler) (fun a => canon a) :=
  CSound.tryCatch hm hh

theorem CSound.captureMeta_canon {name : Ident} {m : EvalM Nat}
    (hm : CSound m (fun a => canon a)) : CSound (NeedBinder.captureMeta name m) (fun a => canon a) :=
  CSound.tryCatch hm (fun _ => CSound.throw _)

theorem CSound.lift_canon {α : Type} [Canonical α] {e : Except Error α} (he : canon e) :
    CSound (monadLift e : EvalM α) (fun a => canon a) :=
  CSound.conseq (CSound.lift e) (fun x hx => he x hx)

theorem CSound.liftM_canon {α : Type} [Canonical α] {e : Except Error α} (he : canon e) :
    CSound (_root_.liftM e : EvalM α) (fun a => canon a) :=
  CSound.conseq (CSound.liftM e) (fun x hx => he x hx)

theorem CSound.get_canon : CSound (MonadState.get : EvalM EvalState) (fun st => canon st) := CSound.get

theorem CSound.set_canon {t : EvalState} (vt : canon t) :
    CSound (MonadStateOf.set t : EvalM PUnit) (fun a => canon a) :=
  CSound.conseq (CSound.set vt) (fun _ _ => trivial)

theorem CSound.modify_canon {f : EvalState → EvalState} (hf : ∀ s, canon s → canon (f s)) :
    CSound (_root_.modify f : EvalM PUnit) (fun a => canon a) :=
  CSound.conseq (CSound.modify hf) (fun _ _ => trivial)

theorem CSound.cellInputsStep_canon {α : Type} (step : CellRecords → Except Error (α × CellRecords)) :
    CSound (KatLang.cellInputsStep step) (fun a => @canon α instCanonicalDefault a) :=
  CSound.cellInputsStep step

/-- `mapM` at the type-directed postcondition of its elements; the result keeps the input's
    length (what lets a materialized sequence keep its shape). -/
theorem CSound.mapM_canon {α β : Type} [Canonical β] {f : α → EvalM β} {xs : List α}
    (hf : ∀ x ∈ xs, CSound (f x) (fun b => canon b)) :
    CSound (xs.mapM f) (fun ys => canon ys ∧ ys.length = xs.length) :=
  CSound.conseq (CSound.mapM xs hf) (fun _ h => ⟨h.2, h.1⟩)

attribute [cs_spec] CSound.attempt_canon CSound.withCtx_canon CSound.withMissingOutputCtx_canon
  CSound.withNestedMissingOutput_canon CSound.withMissingOutputNesting_canon
  CSound.servingDetached_canon CSound.tryCatch_canon CSound.captureMeta_canon CSound.lift_canon
  CSound.liftM_canon CSound.get_canon CSound.set_canon CSound.modify_canon
  CSound.cellInputsStep_canon CSound.mapM_canon

/-! ## The leaf solver -/

/-- Extra leaf-solving steps (extended by later modules). -/
syntax "cs_leaf_ext" : tactic
macro_rules | `(tactic| cs_leaf_ext) => `(tactic| fail "no leaf extension")

open Lean Meta Elab Tactic in
/-- Forward saturation of a leaf (two rounds): every `cs_fwd` lemma whose explicit premises are
    all matched (with backtracking) by hypotheses adds its conclusion, unless already present.
    (`ht_fwd` over this module's label.) -/
elab "cs_fwd" : tactic => do
  let lemmas ← Lean.labelled `cs_fwd
  for _ in [0:2] do
    let goal ← getMainGoal
    let g ← goal.withContext do
      let mut g := goal
      let hyps := (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d
      let mut known : Array Lean.Expr := hyps.map (·.type)
      for L in lemmas do
        let c ← mkConstWithFreshMVarLevels L
        let (args, binfos, _) ← forallMetaTelescope (← inferType c)
        let explicit := (List.range args.size).filter (fun i => binfos[i]! == .default)
        let rec search (todo : List Nat) : MetaM (List (Array Lean.Expr)) := do
          match todo with
          | [] =>
            let pf ← instantiateMVars (mkAppN c args)
            if pf.hasExprMVar then return [] else return [#[pf]]
          | i :: rest =>
            let mut out := []
            for d in hyps do
              let saved ← saveState
              if ← withReducible (isDefEq (← inferType args[i]!) d.type) then
                if ← isDefEq args[i]! d.toExpr then
                  out := out ++ (← search rest)
              restoreState saved
              if out.length > 4 then break
            return out
        let found ← search explicit
        for pfs in found do
          let pf := pfs[0]!
          let ty := (← instantiateMVars (← inferType pf)).headBeta
          let dup ← known.anyM (fun k => withReducible (isDefEq k ty))
          unless dup do
            let (_, g') ← (← g.assert `fwd ty pf).intro1P
            g := g'
            known := known.push ty
      return g
    replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- The conclusion heads of the `cs_lemmas` lemmas. -/
def csLemmaHeads : MetaM (Array (Name × Option Name)) := do
  let env ← getEnv
  let ls ← Lean.labelled `cs_lemmas
  return ls.map fun L =>
    match env.find? L with
    | some info => (L, htPropHead (htConclusion info.type))
    | none => (L, none)

open Lean Meta Elab Tactic in
/-- The canonicity lemmas every leaf may use (`htBwd`, depth 6). -/
elab "cs_sbe" : tactic => do
  let g ← getMainGoal
  let lemmas ← csLemmaHeads
  if ← htBwd lemmas 6 g then replaceMainGoal []
  else throwError "cs_sbe: no proof"

/-- The definitional unfoldings of `canon` along the structure of a term, and of the contracts. -/
syntax "cs_simp" (Lean.Parser.Tactic.location)? : tactic

/-- A leaf obligation: the accumulated facts imply a requirement or the final postcondition. -/
syntax "cs_leaf" : tactic

/-! ## The procedure -/

open Lean Meta Elab Tactic

/-- The `CSound` components of a goal: `(m, Q)`. -/
def csGoal? (ty : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  if ty.isAppOfArity ``CSound 3 then some (ty.getArg! 1, ty.getArg! 2) else none

def csReplaceComputation (goal : MVarId) (ty m' : Lean.Expr) : MetaM MVarId :=
  goal.replaceTargetDefEq (mkAppN ty.getAppFn #[ty.getArg! 0, m', ty.getArg! 2])

/-- The head key of a contract's computation (`none` for a callback, i.e. a bound variable). -/
def csSpecKey? (t : Lean.Expr) : Option (Option Name) :=
  let concl := htConclusion t
  if concl.isAppOfArity ``CSound 3 then
    let m := (concl.getArg! 1).headBeta
    match m.getAppFn with
    | .const c _ => some (some c)
    | .bvar _ => some none
    | _ => none
  else none

/-- The registered contracts whose computation head is `key`. -/
def csSpecsFor (key : Option Name) : MetaM (List Name) := do
  let all ← Lean.labelled `cs_spec
  let env ← getEnv
  return all.toList.filter fun L =>
    match env.find? L with
    | some info => csSpecKey? info.type == some key
    | none => false

/-- Whether a postcondition is syntactically the type-directed one, `fun a => canon a`. -/
def csIsCanonPost (q : Lean.Expr) : Bool :=
  match q with
  | .lam _ _ b _ => b.isAppOfArity ``Canonical.canon 3 && b.getArg! 2 == .bvar 0
  | _ => false

/-- An ATOMIC operation at its type-directed postcondition: a local contract hypothesis (the
    recursive answer's, a callback's) or a registered contract. Returns the premises left. -/
def csAtomic (goal : MVarId) (key : Option Name) : MetaM (Option (List MVarId)) := do
  -- local contract hypotheses first
  let hypGoals ← goal.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      -- the recursive answer's contract
      if t.isAppOfArity ``RecCanon 1 then
        let saved ← saveState
        -- an UNKNOWN postcondition (the head of a bind) takes the call's own
        let gty0 ← instantiateMVars (← goal.getType)
        if (gty0.getArg! 2).getAppFn.isMVar then
          try
            let gs ← goal.apply d.toExpr
            return some (← gs.filterM fun g => return !(← g.isAssigned))
          catch _ => restoreState saved
        try
          let gs ← goal.apply (← mkConstWithFreshMVarLevels ``CSound.rec_call)
          -- goals: hrec, hpre, hpost (in some order); close hrec by the hypothesis
          let mut rest := []
          for g in gs do
            if ← g.isAssigned then continue
            let gty ← instantiateMVars (← g.getType)
            if gty.isAppOfArity ``RecCanon 1 then
              unless ← isDefEq (mkMVar g) d.toExpr do throwError "cs: rec"
            else rest := rest ++ [g]
          return some rest
        catch _ => restoreState saved
      unless (htConclusion t).isAppOfArity ``CSound 3 do continue
      let saved ← saveState
      try
        let gs ← withReducible (goal.apply d.toExpr)
        return some gs
      catch _ => restoreState saved
    return none
  if let some gs := hypGoals then return some gs
  for L in ← csSpecsFor key do
    let saved ← saveState
    try
      let gs ← withReducible (goal.apply (← mkConstWithFreshMVarLevels L))
      let mut rest := []
      for g in gs do
        if ← g.isAssigned then continue
        let closed ← try (withReducible g.assumption); pure true catch _ => pure false
        unless closed do rest := rest ++ [g]
      return some rest
    catch _ => restoreState saved
  return none

/-- One step of the procedure on the main goal. -/
elab "cs_step" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  match csGoal? ty with
  | none =>
    if ty.isForall then
      if (csGoal? (htConclusion ty)).isSome then evalTactic (← `(tactic| intro_syntactic))
      else evalTactic (← `(tactic| cs_leaf))
    else evalTactic (← `(tactic| cs_leaf))
  | some (m, q) =>
    let m ← instantiateMVars m
    -- an atomic operation, or the unfolding of an unregistered one
    let atomicOrUnfold (key : Option Name) (c? : Option Name) : TacticM Unit := do
      let entry ← saveState
      -- a contract whose postcondition is the goal's
      let direct ← if csIsCanonPost q then csAtomic goal key else pure none
      if let some prem := direct then
        replaceMainGoal prem
        return
      restoreState entry
      -- a contract at its OWN postcondition, then the consequence
      let viaConseq ← do
        let gs ← goal.apply (← mkConstWithFreshMVarLevels ``CSound.conseq)
        match gs with
        | hm :: rest =>
          match ← csAtomic hm key with
          | some prem => pure (some (prem ++ (← rest.filterM fun g => return !(← g.isAssigned))))
          | none => pure none
        | [] => pure none
      match viaConseq with
      | some gs => replaceMainGoal gs
      | none =>
        -- no contract: undo the consequence step and unfold in place
        restoreState entry
        let m' ← whnfCore m
        if m' != m then replaceMainGoal [← csReplaceComputation goal ty m']
        else
          match c? with
          | some c => replaceMainGoal [← htUnfoldConst goal c]
          | none => throwError "cs: no contract for {m}"
    match ← htClassify m with
    | .letE => replaceMainGoal [← csReplaceComputation goal ty (htZeta m)]
    | .pure => evalTactic (← `(tactic| refine CSound.pure _ ?_))
    | .throw => evalTactic (← `(tactic| first | exact CSound.throw _ | exact CSound.error _))
    | .branch =>
      match ← htReduceMatch m with
      | some m' => replaceMainGoal [← csReplaceComputation goal ty m']
      | none => evalTactic (← `(tactic| split))
    | .map => evalTactic (← `(tactic| apply CSound.map_tail))
    | .fvarApp =>
      let saved ← saveState
      try atomicOrUnfold none none
      catch e => restoreState saved; throw e
    | .other =>
      let m' ← whnfCore m
      if m' == m then throwError "cs: stuck on {m}"
      replaceMainGoal [← csReplaceComputation goal ty m']
    | .const c =>
      let saved ← saveState
      try atomicOrUnfold (some c) (some c)
      catch e => restoreState saved; throw e
    | .bind x =>
      let x ← instantiateMVars x
      match ← htClassify x with
      | .pure => evalTactic (← `(tactic| apply CSound.pure_bind))
      | .bind _ => evalTactic (← `(tactic| apply CSound.bind_assoc))
      | .map => evalTactic (← `(tactic| apply CSound.map_bind))
      | .throw => evalTactic (← `(tactic| first | exact CSound.throw_bind _ _ | exact CSound.error_bind _ _))
      | .branch =>
        match ← htReduceMatch x with
        | some x' =>
          let m' := mkAppN m.getAppFn (m.getAppArgs.set! 4 x')
          replaceMainGoal [← csReplaceComputation goal ty m']
        | none => evalTactic (← `(tactic| split))
      | .letE =>
        let m' := mkAppN m.getAppFn (m.getAppArgs.set! 4 (htZeta x))
        replaceMainGoal [← csReplaceComputation goal ty m']
      | .other =>
        let x' ← whnfCore x
        if x' == x then throwError "cs: stuck on bind head {x}"
        let m' := mkAppN m.getAppFn (m.getAppArgs.set! 4 x')
        replaceMainGoal [← csReplaceComputation goal ty m']
      | .fvarApp | .const _ =>
        -- the head's contract at its OWN postcondition
        let key := match x.headBeta.getAppFn with
          | .const c _ => some c
          | _ => none
        let entry ← saveState
        let viaContract ← try
            let gs ← goal.apply (← mkConstWithFreshMVarLevels ``CSound.bind)
            match gs with
            | hm :: rest =>
              match ← csAtomic hm key with
              | some prem => pure (some (prem ++ (← rest.filterM fun g => return !(← g.isAssigned))))
              | none => pure none
            | [] => pure none
          catch _ => pure none
        match viaContract with
        | some gs => replaceMainGoal gs
        | none =>
          restoreState entry
          -- THE CUT: an operation without a contract, at its type-directed postcondition
          evalTactic (← `(tactic| refine CSound.cut ?_ ?_))

/-- The evaluator helpers `rec.f args` are `rec (.f args)` (the shared list `evalrec_unfold`,
    `EvaluatorCore`). Local definitions are kept: `cs_step` reduces one when it reaches it. -/
macro "cs_unfold_rec" : tactic => `(tactic| evalrec_unfold (config := { proj := false, zeta := false }) [])

/-- The whole procedure. -/
macro "cs_tac" : tactic =>
  `(tactic| without_info_trees ((try cs_unfold_rec) <;> repeat' (first | disc_absurd | (beta_all; cs_step) | cs_step)))

/-! ## The leaf solver's vocabulary -/

/-- The cells of a heap hold canonical values. -/
def CellsC (h : Array NeedCell) : Prop := ∀ (a : Nat) (c : NeedCell), h[a]? = some c → CellC c

/-- The saved activations hold canonical values. -/
def ActsC (acts : Array ParameterActivation) : Prop :=
  ∀ (i : Nat) (act : ParameterActivation), acts[i]? = some act → canon act.values

/-- The property cache holds canonical values. -/
def CacheC (cache : ZeroArgPropertyCache) : Prop := ∀ p ∈ cache, canon p.2

theorem cinv_iff (s : EvalState) :
    CInv s ↔ CellsC s.needs ∧ ActsC s.lexicalActivations ∧ CacheC s.zeroArgPropertyCache :=
  ⟨fun h => ⟨h.cells, h.activations, h.cache⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem cellC_iff (c : NeedCell) : CellC c ↔ SuspC c.suspension ∧ StateC c.state :=
  ⟨fun h => ⟨h.susp, h.state⟩, fun h => ⟨h.1, h.2⟩⟩

theorem canon_evalState (s : EvalState) : canon s = CInv s := rfl
theorem canon_cell (c : NeedCell) : canon c = CellC c := rfl
theorem canon_susp (s : NeedSuspension) : canon s = SuspC s := rfl
theorem canon_needState (s : NeedState) : canon s = StateC s := rfl
theorem canon_spreadSupply (s : SpreadSupply) : canon s = SpreadSupplyC s := rfl
theorem canon_spreadOpening (s : SpreadOpening) : canon s = SpreadOpeningC s := rfl
theorem canon_suffix (s : PreparedSequenceBuiltinSuffixArg) : canon s = SuffixC s := rfl
theorem canon_item (item : CallableCallItem) : canon item = canon item.value? := rfl
theorem canon_prepared (p : PreparedAlgorithmOutput) :
    canon p = (canon p.counted ∧ canon p.outputSlots) := rfl
theorem canon_preparedInput (p : PreparedSequenceBuiltinInput) : canon p = canon p.items := rfl
theorem canon_collectedInput (p : CollectedSequenceBuiltinInput) : canon p = canon p.items := rfl
theorem canon_bound_ordinary (p : PreparedSequenceBuiltinInput) (sa : List PreparedSequenceBuiltinSuffixArg) :
    canon (BoundSequenceBuiltinArguments.ordinary p sa) = (canon p.items ∧ canon sa) := rfl
theorem canon_bound_argumentView (a : Nat) : canon (BoundSequenceBuiltinArguments.argumentView a) = True := rfl
theorem canon_bound_retainedSlice (slice : List Nat) (sa : List PreparedSequenceBuiltinSuffixArg) :
    canon (BoundSequenceBuiltinArguments.retainedSlice slice sa) = canon sa := rfl
theorem canon_bound_pendingCandidates (candidates : List (Nat × Nat)) (sa : List PreparedSequenceBuiltinSuffixArg) :
    canon (BoundSequenceBuiltinArguments.pendingCandidates candidates sa) = canon sa := rfl
/-- The fold's counted view is canonical exactly when the prepared items it is derived from are. -/
theorem canon_iterationItems (p : PreparedSequenceBuiltinInput) :
    canon p.iterationItems = canon p.items := by
  apply propext
  constructor
  · intro h x m
    exact (h (x, 1) (List.mem_map_of_mem m)).1
  · intro h q m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    exact ⟨h x mx, trivial⟩
theorem canon_callShape (shape : NeedPlan.CallShape) : canon shape = canon shape.values := rfl
theorem canon_activation (act : ParameterActivation) : canon act = canon act.values := rfl

theorem suspC_expression (e : Expr) (caller : EvalCtx) (values : ValEnv) :
    SuspC (.expression e caller values) = canon values := rfl
theorem suspC_collector (slice : List Nat) : SuspC (.collector slice) = True := rfl
theorem suspC_ready (value : CountedResult) : SuspC (.ready value) = canon value := rfl
theorem suspC_applied (callee : Algorithm) (cells : List (Nat × Option Expr)) (caller : EvalCtx)
    (values : ValEnv) (name : String) : SuspC (.applied callee cells caller values name) = canon values := rfl
theorem stateC_suspended : StateC .suspended = True := rfl
theorem stateC_evaluating : StateC .evaluating = True := rfl
theorem stateC_completed_ok (r : CountedResult) : StateC (.completed (.ok r)) = canon r := rfl
theorem stateC_completed_error (e : Error) : StateC (.completed (.error e)) = True := rfl
theorem spreadSupplyC_items (values : List Result) : SpreadSupplyC (.items values) = canon values := rfl
theorem spreadSupplyC_cells (cells : List (Nat × Option Expr)) : SpreadSupplyC (.cells cells) = True := rfl
theorem spreadOpeningC_items (values : List Result) : SpreadOpeningC (.items values) = canon values := rfl
theorem spreadOpeningC_view (plan : Nat) : SpreadOpeningC (.view plan) = True := rfl
theorem suffixC_value (r : Result) : SuffixC (.value r) = canon r := rfl
theorem suffixC_deferred (item : CallableCallItem) : SuffixC (.deferred item) = canon item := rfl
theorem suffixC_algorithm (a : Algorithm) : SuffixC (.algorithm a) = True := rfl
theorem suffixC_needAlgorithm (a : Nat) : SuffixC (.needAlgorithm a) = True := rfl
theorem suffixC_wholeNumber (n : Int) : SuffixC (.wholeNumber n) = True := rfl

theorem canon_nil_eq {α : Type} [Canonical α] : canon ([] : List α) = True := eq_true canon_nil
theorem canon_none_eq {α : Type} [Canonical α] : canon (none : Option α) = True := eq_true canon_none
theorem canon_error_eq {α : Type} [Canonical α] (e : Error) :
    canon (Except.error e : Except Error α) = True := eq_true (canon_error e)
theorem canon_atom_eq (n : Int) : canon (Result.atom n) = True := eq_true (canon_atom n)
theorem canon_str_eq (s : String) : canon (Result.str s) = True := eq_true (canon_str s)
theorem canon_bool_eq (b : Bool) : canon (Result.bool b) = True := eq_true (canon_bool b)
theorem canon_callRef_eq (a : Nat) : canon (Result.callRef a) = True := eq_true (canon_callRef a)
theorem canon_argView_eq (a : Nat) : canon (Result.argView a) = True := eq_true (canon_argView a)
theorem canon_deferred_eq (a : Nat) : canon (Result.deferred a) = True := eq_true (canon_deferred a)
theorem canon_pendingList_eq (cs : List (Nat × Nat)) : canon (Result.pendingList cs) = True :=
  eq_true (canon_pendingList cs)
theorem canon_emptySequence_eq : canon (Result.sequenceValue []) = True := eq_true canon_emptySequence
theorem canon_normalize_eq (r : Result) : canon r.normalize = True := eq_true (canon_normalize r)
theorem canon_append_iff {α : Type} [Canonical α] {xs ys : List α} :
    canon (xs ++ ys) ↔ canon xs ∧ canon ys :=
  ⟨fun h => ⟨canon_append_left h, canon_append_right h⟩, fun h => canon_append h.1 h.2⟩
theorem canon_reverse_iff {α : Type} [Canonical α] {xs : List α} : canon xs.reverse ↔ canon xs :=
  ⟨fun h => canon_sub h (fun _ m => List.mem_reverse.mpr m), canon_reverse⟩

/-! ### Reading the state -/

theorem CellsC.get {h : Array NeedCell} {a : Nat} {c : NeedCell} (hc : h[a]? = some c) (v : CellsC h) :
    CellC c := v a c hc

/-- D-3: a pushed cell BORN with an invocation role (`allocateNeedAs`); the role holds no value. -/
theorem CellsC.push_as {h : Array NeedCell} {susp : NeedSuspension} {role : NeedInvocationRole}
    (v : CellsC h) (hs : SuspC susp) : CellsC (h.push { suspension := susp, invocation := role }) := by
  intro a cell hcell
  simp only [Array.getElem?_push] at hcell
  split at hcell
  · cases hcell
    exact ⟨hs, trivial⟩
  · exact v a cell hcell

theorem CellsC.push {h : Array NeedCell} {susp : NeedSuspension} (v : CellsC h) (hs : SuspC susp) :
    CellsC (h.push { suspension := susp }) :=
  CellsC.push_as (role := .supplied) v hs

theorem CellsC.modify {h : Array NeedCell} {a : Nat} {f : NeedCell → NeedCell} (v : CellsC h)
    (hf : ∀ c, CellC c → CellC (f c)) : CellsC (h.modify a f) := by
  intro b cell hcell
  rw [KatLang.CallPlan.modify_get] at hcell
  split at hcell
  · rename_i hab; subst hab
    cases hc : h[a]? with
    | none => rw [hc] at hcell; cases hcell
    | some c0 =>
      rw [hc] at hcell; cases hcell
      exact hf c0 (v a c0 hc)
  · exact v b cell hcell

theorem ActsC.push {acts : Array ParameterActivation} {act : ParameterActivation} (v : ActsC acts)
    (ha : canon act.values) : ActsC (acts.push act) := by
  intro i x e
  simp only [Array.getElem?_push] at e
  split at e
  · cases e; exact ha
  · exact v i x e

theorem ActsC.get? {acts : Array ParameterActivation} (v : ActsC acts) (i : Nat) : canon (acts[i]?) :=
  fun act e => v i act e

theorem ActsC.get {acts : Array ParameterActivation} {i : Nat} {act : ParameterActivation}
    (e : acts[i]? = some act) (v : ActsC acts) : canon act.values := v i act e

theorem CacheC.insert {cache : ZeroArgPropertyCache} {key : ZeroArgPropertyCacheKey} {v : CountedResult}
    (h : CacheC cache) (hv : canon v) : CacheC (ZeroArgPropertyCache.insert cache key v) := by
  intro p m
  rcases KatLang.AddressInvariant.cache_insert_mem _ key v p m with h' | h'
  · exact h p h'
  · subst h'; exact hv

theorem CacheC.lookup {cache : ZeroArgPropertyCache} {key : ZeroArgPropertyCacheKey} {v : CountedResult}
    (e : ZeroArgPropertyCache.lookup cache key = some v) (h : CacheC cache) : canon v :=
  canon_cache_lookup h e

theorem CacheC.lookup? {cache : ZeroArgPropertyCache} (h : CacheC cache) (key : ZeroArgPropertyCacheKey) :
    canon (ZeroArgPropertyCache.lookup cache key) := fun _ e => canon_cache_lookup h e

/-! ### Reading a cell -/

theorem SuspC.expr_values {s : NeedSuspension} {e : Expr} {caller : EvalCtx} {vals : ValEnv}
    (hs : s = .expression e caller vals) (v : SuspC s) : canon vals := by
  subst hs; exact v
theorem SuspC.ready {s : NeedSuspension} {r : CountedResult} (hs : s = .ready r) (v : SuspC s) :
    canon r := by
  subst hs; exact v
theorem SuspC.applied_values {s : NeedSuspension} {callee : Algorithm} {cells : List (Nat × Option Expr)}
    {caller : EvalCtx} {vals : ValEnv} {name : String}
    (hs : s = .applied callee cells caller vals name) (v : SuspC s) : canon vals := by
  subst hs; exact v
theorem StateC.completed {s : NeedState} {o : Except Error CountedResult} (hs : s = .completed o)
    (v : StateC s) : canon o := by
  subst hs
  intro r e
  subst e
  exact v
theorem StateC.completed_ok {s : NeedState} {r : CountedResult} (hs : s = .completed (.ok r))
    (v : StateC s) : canon r := by
  subst hs; exact v
theorem StateC.of_outcome {o : Except Error CountedResult} (v : canon o) : StateC (.completed o) := by
  cases o with
  | ok r => exact v r rfl
  | error _ => trivial

/-- The suspension a cell read through `Option.map NeedCell.suspension` holds. -/
theorem CellsC.susp_map {h : Array NeedCell} {i : Nat} {s : NeedSuspension}
    (e : Option.map NeedCell.suspension h[i]? = some s) (v : CellsC h) : SuspC s := by
  cases hc : h[i]? with
  | none => rw [hc] at e; cases e
  | some c =>
    rw [hc] at e
    simp only [Option.map_some, Option.some.injEq] at e
    subst e
    exact (v i c hc).susp

attribute [cs_fwd] CellsC.get ActsC.get CacheC.lookup SuspC.expr_values SuspC.ready SuspC.applied_values
  StateC.completed StateC.completed_ok CellsC.susp_map canon_list_items canon_seq_items
  canon_of_eq_some canon_of_eq_ok canon_of_some canon_of_ok canon_fst canon_snd canon_head canon_tail

theorem SuspC.of_ready {v : CountedResult} (h : canon v) : SuspC (.ready v) := h
theorem SuspC.of_expression {e : Expr} {caller : EvalCtx} {vals : ValEnv} (h : canon vals) :
    SuspC (.expression e caller vals) := h
theorem SuspC.of_applied {callee : Algorithm} {cells : List (Nat × Option Expr)} {caller : EvalCtx}
    {vals : ValEnv} {name : String} (h : canon vals) : SuspC (.applied callee cells caller vals name) := h
theorem SuspC.of_collector {slice : List Nat} : SuspC (.collector slice) := trivial

theorem canon_pair {α β : Type} [Canonical α] [Canonical β] {a : α} {b : β} (ha : canon a) (hb : canon b) :
    canon (a, b) := ⟨ha, hb⟩

attribute [cs_fwd] canon_mem
attribute [cs_lemmas] canon_pair canon_mem
attribute [cs_lemmas] canon_trivial SuspC.of_ready SuspC.of_expression SuspC.of_applied SuspC.of_collector
attribute [cs_lemmas] CellsC.push CellsC.push_as CellsC.modify ActsC.push ActsC.get? CacheC.insert CacheC.lookup?
  StateC.of_outcome canon_atom canon_str canon_bool canon_callRef canon_argView canon_deferred
  canon_pendingList canon_normalize canon_list canon_emptySequence canon_nil canon_cons canon_append
  canon_reverse canon_take canon_drop canon_dropLast canon_filter canon_singleton canon_fst canon_snd
  canon_some canon_none canon_ok canon_error

macro_rules
  | `(tactic| cs_simp $[$loc]?) => `(tactic| simp only [canon_trivial_eq, canon_default, canon_prod, canon_cons_iff,
      canon_nil_eq, canon_some_iff, canon_none_eq, canon_ok_iff, canon_error_eq, canon_append_iff,
      canon_reverse_iff, canon_evalState, cinv_iff, canon_cell, cellC_iff, canon_susp, canon_needState,
      suspC_expression, suspC_collector, suspC_ready, suspC_applied, stateC_suspended,
      stateC_evaluating, stateC_completed_ok, stateC_completed_error, canon_spreadSupply,
      spreadSupplyC_items, spreadSupplyC_cells, canon_spreadOpening, spreadOpeningC_items,
      spreadOpeningC_view, canon_suffix, suffixC_value, suffixC_deferred, suffixC_algorithm,
      suffixC_needAlgorithm, suffixC_wholeNumber, canon_item, canon_prepared, canon_preparedInput, canon_collectedInput,
      canon_bound_ordinary, canon_bound_argumentView, canon_bound_retainedSlice, canon_bound_pendingCandidates,
      canon_iterationItems, canon_callShape, canon_activation, CallPreC, CallPostC,
      canon_atom_eq, canon_str_eq,
      canon_bool_eq, canon_callRef_eq, canon_argView_eq, canon_deferred_eq, canon_pendingList_eq,
      canon_emptySequence_eq, canon_normalize_eq, canon_list_iff, and_true, true_and, implies_true,
      forall_const] $[$loc]?)

set_option hygiene false in
macro_rules | `(tactic| cs_leaf) => `(tactic| (
    intros
    try split_ands
    try cs_simp at *
    try split_ands
    all_goals (try cs_fwd)
    all_goals (try cs_simp at *)
    all_goals (try split_ands)
    all_goals (try cs_fwd)
    all_goals (try cs_simp at *)
    all_goals (try split_ands)
    all_goals repeat' (first
      | exact True.intro
      | assumption
      | rfl
      | cs_leaf_ext
      | (with_reducible apply And.intro)
      | cs_sbe
      | split)
    done))

set_option hygiene false in
/-- A cell write: the suspension is kept, and the state is kept, a marker, or a completed outcome
    (left to the backward lemmas). -/
macro_rules | `(tactic| cs_leaf_ext) => `(tactic| (
    refine CellsC.modify ‹CellsC _› ?_
    intro c hc
    obtain ⟨hs, ht⟩ := (cellC_iff c).1 hc
    refine (cellC_iff _).2 ⟨hs, ?_⟩
    first | exact ht | exact trivial | skip))

end KatLang.CanonicalValues
