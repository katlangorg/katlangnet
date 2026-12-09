import KatLangArityLaws.HeapInsertionBinderExits
import KatLangArityLaws.ActivationChainMinting
import KatLangArityLaws.EvaluatorDiscipline

open KatLang KatLang.EvaluatorCore

/-!
# The retained-collector probe on born heaps (ledger E-18.11, E-33)

`HeapInsertionBinderExits.lean` proves the binder's fragment of `BodyInserted` from the states where production's
retained-collector probe is fuel-stable (`ProbeFuel`). Its guard `not_bodyInsertedAt` shows that the selection cannot
be dropped over unrestricted states. This module proves the selection for production's probe from a heap fact.

On a heap satisfying `CellsBorn`, production's probe is fuel-stable for every extra fuel (`fuelStable_of_born`), and
from a LIVE starting cell it settles within the original bound (`settles_of_born_live`). An absent address takes
one inspection, so every address settles on a nonempty born heap (`settles_of_born_nonempty`). On the EMPTY heap
every walk is fuel-stable and no walk settles within the bound (`not_settles_zero`). Every hop of the walk
reaches a cell older than the cell it leaves. A hop from a suspended
written reference at `a` reads the parameter row of the reference's transparent target. That row's cell is in the
caller context's own need tier or in the snapshot of an activation that a level of the target's lexical chain names,
and that chain names only activations below any bound of the caller (§2 to §4). A cell is BORN when its caller's
need tier, and the snapshots of the activations below a bound of its source and caller, lie below its address. That
condition suffices at allocation (`bornSusp_fresh`). Suspensions and recorded activations persist, so from a live
born cell over a born prefix the walk takes at most `a + 1 ≤ s.needs.size` inspections. Section 9 also covers hits
and errors on any heap and certifies settling misses at the actual binder entries of individual public runs.
`HeapInsertionCellsBorn.lean` proves where born cells come from along a run.

* **§1. Values a computation completes with** (`OkPost`), closed under `pure`, errors, `>>=`, `<$>`,
  `evalAttempt`, `withCtx`, `List.mapM` and `forIn`.
* **§2. An activation bound at every depth** (`boundLevel`, `BAlg`, `BCtx`): every activated level names an
  activation below the bound. E-37's minted data is bounded by its world's bound (`bAlg_of_minted`), and the
  in-context wiring helpers keep every bound (`scopeInContext_bnd`, `childOfInContext_bnd`, `anchorChain_bnd`).
* **§3. Static selection keeps every bound.** Every algorithm the lexical lookup selects
  (`lookupLexicalPropertyRaw`, the `open` walk included), every member a static path selects (`staticPathSelectWith`)
  and every alias step (`resolveAliasStepWith`) is within every bound of the inputs.
* **§4. The static chases keep every bound** (`RecStatic`): the static-only and VALUE alias chases, the VALUE target
  and the VALUE lookup answer an algorithm within every bound of their arguments. Every fuel iterate of the
  evaluator has this property (`recStatic_evalFuel`), and so does production (`recStatic_evalUnbounded`). Only a
  route decision (`aliasStepIsRuntime`, a Boolean) may evaluate, and it carries no algorithm back.
* **§5. Completed runs keep the heap and the activations** (`RecKeeps`): every completed request keeps each existing
  cell's suspension (`EvaluatorDiscipline`) and the activation array as a prefix (`OwnerContextStability`), for
  every fuel iterate (`recKeeps_evalFuel`) and production (`recKeeps_evalUnbounded`). So does a completed probe hop
  (`keepsNF_hop`).
* **§6. The hop descends** (`hop_descends`) from a BORN cell (`BornSusp`): its caller's need tier lies below its
  address, and its source and caller are within a bound whose activations are all recorded, with snapshots below
  its address.
* **§7. The walk settles** (`walk_settles`) within `a + 1` inspections from a cell `a` over born cells, so within
  the heap's size from a live cell (`settles_of_born_live`). From every state whose cells are born (`CellsBorn`)
  it is fuel-stable for every extra fuel, an absent starting address included (`fuelStable_of_born`,
  `probeFuel_of_born`); with no inspection nothing settles (`not_settles_zero`). The
  binder's fragment of `BodyInserted` holds on EVERY born state of `P` (`bind_bodyInsertedAt_born`), in particular
  for every fuel iterate and for production (`bind_bodyInsertedAt_production`).
* **§8. Where born cells come from.** No cell at the public entry (`cellsBorn_empty`). A push of a born cell
  (`cellsBorn_push`) and an activation append (`cellsBorn_recordActivation`) keep `CellsBorn`. Existing cells stay
  born across every state change that keeps their suspensions and extends the activation array (`BornBelow.kept`),
  every production request included (`cellsBorn_production`). A pushed suspended expression is born when its
  caller's need tier and every recorded activation's need tier lie in the heap before the push (E-5:
  `HeapAddressValidity.ValidCtx`, `ValidActivations`) and its source and caller are bounded by the count of recorded
  activations (`bornSusp_fresh`); a source and caller minted in E-37's world are (`bornSusp_of_invariants`).
* **§9. Reached binder entries.** Every production binder returning a retained slice satisfies `ProbeSettles`
  (`retained_exit_settles`). On a miss, `distinguishes_iff` identifies the next address and state that would
  have to distinguish the two bounds. `public_entry_settles` applies to every probing binder of a public run
  whose E-26 replay completes. One such public replay certifies every evaluator fuel (`public_entry_settles_allFuel`).

NOT proved here: `CellsBorn` on every reachable state. `HeapInsertionCellsBorn.lean` derives E-5's address facts at
every reached request, proves `bornSusp_fresh`'s premises at every direct allocation of a suspended expression from
its enclosing operation's own inputs, and carries `CellsBorn` from a builtin call over written arguments to its
binder. It states the per-body obligation of the other calls: the activation bound of the context and arguments
each of them passes on. `BornPassProduction.lean` proves that obligation on every call, so every request of every
public run is entered in a state whose cells are born (`BornPass.public_entries_reached`) and the probe at every
reached binder settles within the entry heap's size (`BornPass.public_probe_fuelStable`).
`HeapInsertionProbeSettlesGuards.lean` shows what the born premise excludes: with a caller naming an activation
recorded with a need tier at or above its cell, production's own hop climbs to a younger cell, or loops on the cell
itself so that the walk never settles.
-/

namespace KatLang.HeapInsertionProbeSettles

open KatLang.ActivationChainMinting
open KatLang.HeapInsertionBinderExits (FuelStable Settles fuelStable_of_settles ProbeFuel BinderCalls CellInputsBlind
  get_bind_run)
open KatLang.HeapInsertionPendingStages (BodyInsertedAt)
open KatLang.OwnerContextStability (ActivationPrefix)
open KatLang.CallPlan (HeapKept)

/-! ## 1. Values a computation completes with -/

/-- Every value `m` completes with satisfies `P`, from every entry state. -/
def OkPost {α : Type} (m : EvalM α) (P : α → Prop) : Prop :=
  ∀ s a t, m.runState s = (.ok a, t) → P a

theorem okPost_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : OkPost (pure a : EvalM α) P := by
  intro s b t hr
  cases hr
  exact h

theorem okPost_error {α : Type} {P : α → Prop} (e : Error) : OkPost (EvalM.error e : EvalM α) P := by
  intro s b t hr
  cases hr

theorem okPost_throw {α : Type} {P : α → Prop} (e : Error) : OkPost (throw e : EvalM α) P := by
  intro s b t hr
  cases hr

theorem OkPost.mono {α : Type} {m : EvalM α} {P Q : α → Prop} (h : OkPost m P) (hPQ : ∀ a, P a → Q a) :
    OkPost m Q :=
  fun s a t hr => hPQ a (h s a t hr)

/-- Sequencing: the continuation runs on a value the head completed with. -/
theorem okPost_bind {α β : Type} {m : EvalM α} {f : α → EvalM β} {Q : α → Prop} {P : β → Prop}
    (hm : OkPost m Q) (hf : ∀ a, Q a → OkPost (f a) P) : OkPost (m >>= f) P := by
  intro s b t hr
  rw [EvalM.bind_runState] at hr
  rcases hmr : m.runState s with ⟨_ | a, s'⟩ <;> rw [hmr] at hr
  · cases hr
  · exact hf a (hm s a s' hmr) s' b t hr

/-- Sequencing after a head about whose value nothing is needed. -/
theorem okPost_bind_any {α β : Type} {m : EvalM α} {f : α → EvalM β} {P : β → Prop}
    (hf : ∀ a, OkPost (f a) P) : OkPost (m >>= f) P :=
  okPost_bind (Q := fun _ => True) (fun _ _ _ _ => trivial) (fun a _ => hf a)

theorem okPost_map {α β : Type} {m : EvalM α} {g : α → β} {Q : α → Prop} {P : β → Prop}
    (hm : OkPost m Q) (hg : ∀ a, Q a → P (g a)) : OkPost (g <$> m) P := by
  have e : (g <$> m) = (m >>= fun a => pure (g a)) := rfl
  rw [e]
  exact okPost_bind hm (fun a ha => okPost_pure (hg a ha))

/-- `evalAttempt` captures a completed outcome: its success is the computation's. -/
theorem okPost_attempt {α : Type} {m : EvalM α} {P : α → Prop} (hm : OkPost m P) :
    OkPost (evalAttempt m) (fun r => ∀ a, r = .ok a → P a) := by
  intro s r t hr a ha
  subst ha
  rw [HeapInsertionBinderExits.evalAttempt_run] at hr
  rcases hmr : m.runState s with ⟨o, u⟩
  rw [hmr] at hr
  dsimp only at hr
  split at hr
  · cases hr
  · injection hr with h1 _
    injection h1 with h1
    subst h1
    exact hm s a u hmr

/-- `withCtx` reframes an error and keeps every success. -/
theorem okPost_withCtx {α : Type} {m : EvalM α} {P : α → Prop} (msg : String) (hm : OkPost m P) :
    OkPost (withCtx msg m) P := by
  unfold withCtx
  refine okPost_bind (okPost_attempt hm) (fun r hr => ?_)
  cases r with
  | ok x => exact okPost_pure (hr x rfl)
  | error e => exact okPost_error _

theorem okPost_mapM {α β : Type} {f : α → EvalM β} {xs : List α} {Q : α → Prop} {P : β → Prop}
    (hxs : ∀ x ∈ xs, Q x) (hf : ∀ x, Q x → OkPost (f x) P) :
    OkPost (xs.mapM f) (fun ys => ∀ y ∈ ys, P y) := by
  suffices h : ∀ (ys acc : List _), (∀ y ∈ ys, Q y) → (∀ b ∈ acc, P b) →
      OkPost (List.mapM.loop f ys acc) (fun zs => ∀ z ∈ zs, P z) by
    exact h xs [] hxs (fun _ hb => nomatch hb)
  intro ys
  induction ys with
  | nil =>
    intro acc _ hacc
    refine okPost_pure (fun z hz => hacc z ?_)
    exact List.mem_reverse.mp hz
  | cons y ys ih =>
    intro acc hys hacc
    show OkPost (f y >>= fun b => List.mapM.loop f ys (b :: acc)) _
    refine okPost_bind (hf y (hys y List.mem_cons_self)) (fun b hb => ?_)
    refine ih (b :: acc) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (fun z hz => ?_)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hb
    · exact hacc z hz

theorem okPost_forIn'_loop {α β : Type} (as : List α) (f : (a : α) → a ∈ as → β → EvalM (ForInStep β))
    (Inv : β → Prop) (hf : ∀ a h b, Inv b → OkPost (f a h b) (fun r => Inv r.value)) :
    ∀ (as' : List α) (b : β) (h : ∃ bs, bs ++ as' = as), Inv b →
      OkPost (List.forIn'.loop as f as' b h) Inv
  | [], b, h, hb => by unfold List.forIn'.loop; exact okPost_pure hb
  | a :: as', b, h, hb => by
    unfold List.forIn'.loop
    refine okPost_bind (hf _ _ _ hb) (fun r hr => ?_)
    cases r with
    | done b' => exact okPost_pure hr
    | yield b' => exact okPost_forIn'_loop as f Inv hf as' b' _ hr

/-- **A loop keeps an invariant** that every step keeps. -/
theorem okPost_forIn {α β : Type} (xs : List α) (init : β) (f : α → β → EvalM (ForInStep β))
    (Inv : β → Prop)
    (h0 : Inv init) (hf : ∀ a ∈ xs, ∀ b, Inv b → OkPost (f a b) (fun r => Inv r.value)) :
    OkPost (forIn xs init f) Inv :=
  okPost_forIn'_loop xs (fun a _ b => f a b) Inv (fun a h b hb => hf a h b hb) xs init ⟨[], rfl⟩ h0

/-! ## 2. An activation bound at every depth

A scope chain is BOUNDED by `top` when every activated level of it names an activation below `top`, at every
depth of every expression, property and branch it retains (`ActivationChainMinting.deepAlg` over `boundLevel`). Every
minted world bounds its data by its bound (`bAlg_of_minted`); a bound asks nothing about the chains the activations
were minted over. The helpers below are E-37's in-context wiring lemmas for this weaker level condition. -/

/-- **AN ACTIVATION BOUND** as a level condition: an activated level names an activation below `top`. -/
def boundLevel (top : Nat) : LevelCond := fun _ activation => ∀ k, activation = some k → k < top

theorem boundLevel_none (top : Nat) (parent : Option ScopeCtx) : boundLevel top parent none :=
  fun _ h => nomatch h

/-- A bound stays a bound when more activations are recorded. -/
theorem boundLevel_mono {top top' : Nat} (h : top ≤ top') {parent : Option ScopeCtx} {activation : Option Nat}
    (hl : boundLevel top parent activation) : boundLevel top' parent activation :=
  fun k hk => Nat.lt_of_lt_of_le (hl k hk) h

abbrev BExpr (top : Nat) : Expr → Prop := deepExpr (boundLevel top)
abbrev BExprs (top : Nat) : List Expr → Prop := deepExprs (boundLevel top)
abbrev BProps (top : Nat) : List PropDef → Prop := deepProps (boundLevel top)
abbrev BAlg (top : Nat) : Algorithm → Prop := deepAlg (boundLevel top)
abbrev BScope (top : Nat) : ScopeCtx → Prop := deepScope (boundLevel top)
abbrev BChain (top : Nat) : Option ScopeCtx → Prop := deepOptScope (boundLevel top)

/-- A bounded context: every algorithm of its call stack and its head scope. -/
def BCtx (top : Nat) (ctx : EvalCtx) : Prop :=
  (∀ a ∈ ctx.callStack, BAlg top a) ∧ BChain top ctx.headScope

theorem BExpr.mono {top top' : Nat} (h : top ≤ top') {e : Expr} (he : BExpr top e) : BExpr top' e :=
  deepExpr_mono (fun _ _ => boundLevel_mono h) e he
theorem BExprs.mono {top top' : Nat} (h : top ≤ top') {xs : List Expr} (hx : BExprs top xs) : BExprs top' xs :=
  deepExprs_mono (fun _ _ => boundLevel_mono h) xs hx
theorem BAlg.mono {top top' : Nat} (h : top ≤ top') {a : Algorithm} (ha : BAlg top a) : BAlg top' a :=
  deepAlg_mono (fun _ _ => boundLevel_mono h) a ha
theorem BScope.mono {top top' : Nat} (h : top ≤ top') {s : ScopeCtx} (hs : BScope top s) : BScope top' s :=
  deepScope_mono (fun _ _ => boundLevel_mono h) s hs
theorem BChain.mono {top top' : Nat} (h : top ≤ top') {c : Option ScopeCtx} (hc : BChain top c) : BChain top' c :=
  deepOptScope_mono (fun _ _ => boundLevel_mono h) c hc
theorem BCtx.mono {top top' : Nat} (h : top ≤ top') {ctx : EvalCtx} (hc : BCtx top ctx) : BCtx top' ctx :=
  ⟨fun a ha => BAlg.mono h (hc.1 a ha), BChain.mono h hc.2⟩

section Bound

variable {top : Nat}

theorem BAlg.parent {a : Algorithm} (h : BAlg top a) : BChain top a.parent := by
  cases a <;> first | exact trivial | exact h.1
theorem BAlg.opens {a : Algorithm} (h : BAlg top a) : BExprs top a.opens := by
  cases a <;> first | exact trivial | exact h.2.1
theorem BAlg.props {a : Algorithm} (h : BAlg top a) : BProps top a.props := by
  cases a with
  | mk => exact h.2.2.1
  | builtin => exact trivial
  | conditional => exact trivial
  | alias => exact h.2.2.1
theorem BAlg.output {a : Algorithm} (h : BAlg top a) : BExprs top a.output := by
  cases a with
  | mk => exact h.2.2.2
  | builtin => exact trivial
  | conditional => exact trivial
  | alias => exact ⟨h.2.2.2, trivial⟩
theorem BAlg.branches {a : Algorithm} (h : BAlg top a) : deepBranches (boundLevel top) a.branches := by
  cases a with
  | conditional => exact h.2.2
  | _ => exact trivial

theorem asScopeCtx_bnd {a : Algorithm} (h : BAlg top a) : BScope top a.asScopeCtx :=
  ⟨h.parent, h.opens, h.props, h.output, h.branches, boundLevel_none top _⟩

theorem withParent_bnd {p : Option ScopeCtx} {a : Algorithm} (hp : BChain top p) (ha : BAlg top a) :
    BAlg top (a.withParent p) := withParent_deep hp ha

theorem childOf_bnd {a child : Algorithm} (ha : BAlg top a) (hc : BAlg top child) : BAlg top (a.childOf child) :=
  withParent_bnd (asScopeCtx_bnd ha) hc

theorem activeDeclaration?_bnd (required : ScopeCtx) :
    ∀ {level : Option ScopeCtx}, BChain top level → ∀ x, activeDeclaration? required level = some x →
      BScope top x
  | none, _, _, hx => by simp [activeDeclaration?] at hx
  | some (.mk parent ps op props out branches activation id), h, x, hx => by
      simp only [activeDeclaration?] at hx
      split at hx
      · cases hx; exact h
      · exact activeDeclaration?_bnd required h.1 x hx

theorem activatedDeclaration?_bnd (required : ScopeCtx) :
    ∀ {level : Option ScopeCtx}, BChain top level → ∀ x, activatedDeclaration? required level = some x →
      BScope top x
  | none, _, _, hx => by simp [activatedDeclaration?] at hx
  | some (.mk parent ps op props out branches activation id), h, x, hx => by
      simp only [activatedDeclaration?] at hx
      split at hx
      · cases hx; exact h
      · exact activatedDeclaration?_bnd required h.1 x hx

theorem anchorChain_bnd {site : Option ScopeCtx} (hsite : BChain top site) :
    ∀ {chain : Option ScopeCtx}, BChain top chain → BChain top (anchorChain site chain)
  | none, _ => by rw [anchorChain]; exact trivial
  | some (.mk parent ps op props out branches activation id), h => by
      unfold anchorChain
      split
      · exact h
      · rename_i hkeep
        split
        · rename_i active hact
          exact activatedDeclaration?_bnd _ hsite active hact
        · have hnone : activation = none := by
            cases activation with
            | none => rfl
            | some _ => simp at hkeep
          subst hnone
          exact ⟨anchorChain_bnd hsite h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, boundLevel_none top _⟩

theorem siteScope?_bnd {ctx : EvalCtx} (hc : BCtx top ctx) : BChain top (siteScope? ctx) := by
  unfold siteScope?
  cases hh : ctx.headScope with
  | some s => have := hc.2; rw [hh] at this; exact this
  | none =>
    simp only [Option.orElse]
    cases hs : ctx.callStack with
    | nil => simp only [EvalCtx.head?, hs, List.head?_nil, Option.map_none]; exact trivial
    | cons a rest =>
      simp only [EvalCtx.head?, hs, List.head?_cons, Option.map_some]
      exact asScopeCtx_bnd (hc.1 a (by rw [hs]; exact List.mem_cons_self))

theorem scopeInContext_bnd {a : Algorithm} {ctx : EvalCtx} (ha : BAlg top a) (hc : BCtx top ctx) :
    BScope top (scopeInContext a ctx) := by
  unfold scopeInContext
  simp only
  split
  · exact asScopeCtx_bnd ha
  · split
    · rename_i active hact
      exact activeDeclaration?_bnd _ (siteScope?_bnd hc) active hact
    · exact ⟨anchorChain_bnd (siteScope?_bnd hc) ha.parent, ha.opens, ha.props, ha.output, ha.branches,
        boundLevel_none top _⟩

theorem childOfInContext_bnd {parent child : Algorithm} {ctx : EvalCtx} (hp : BAlg top parent)
    (hch : BAlg top child) (hc : BCtx top ctx) : BAlg top (childOfInContext parent child ctx) :=
  withParent_bnd (scopeInContext_bnd hp hc) hch

theorem wireToCaller_bnd {ctx : EvalCtx} {a : Algorithm} (hc : BCtx top ctx) (ha : BAlg top a) :
    BAlg top (wireToCaller ctx a) := by
  unfold wireToCaller
  split
  · rename_i caller hcaller
    have hmem : caller ∈ ctx.callStack := by
      cases hs : ctx.callStack with
      | nil => rw [hs] at hcaller; simp at hcaller
      | cons x rest => rw [hs] at hcaller; simp at hcaller; subst hcaller; exact List.mem_cons_self
    exact childOfInContext_bnd (hc.1 caller hmem) ha hc
  · exact ha

theorem push_bnd {a : Algorithm} {ctx : EvalCtx} (ha : BAlg top a) (hc : BCtx top ctx) : BCtx top (ctx.push a) := by
  refine ⟨fun x hx => ?_, trivial⟩
  simp only [EvalCtx.push, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ha
  · exact hc.1 x hx

theorem openContext_bnd {a : Algorithm} {ctx : EvalCtx} (ha : BAlg top a) (hc : BCtx top ctx) :
    BCtx top { ctx.push a with headScope := some (scopeInContext a ctx) } :=
  ⟨(push_bnd ha hc).1, scopeInContext_bnd ha hc⟩

/-- Every activation index on a bounded chain is below the bound. -/
theorem activationChain_lt_of_bnd :
    ∀ {c : Option ScopeCtx}, BChain top c → ∀ k, some k ∈ ScopeCtx.activationChain c → k < top
  | none, _, _, hk => by simp [ScopeCtx.activationChain] at hk
  | some (.mk parent _ _ _ _ _ activation _), h, k, hk => by
      simp only [ScopeCtx.activationChain, List.mem_cons] at hk
      rcases hk with hk | hk
      · exact h.2.2.2.2.2 k hk.symm
      · exact activationChain_lt_of_bnd h.1 k hk

end Bound

/-- **A MINTED WORLD BOUNDS ITS DATA** by its bound. -/
theorem bAlg_of_minted {w : MintWorld} {a : Algorithm} (h : MAlg w a) : BAlg w.bound a :=
  deepAlg_mono (fun _ _ hl k hk => (hl k hk).1) a h

theorem bExpr_of_minted {w : MintWorld} {e : Expr} (h : MExpr w e) : BExpr w.bound e :=
  deepExpr_mono (fun _ _ hl k hk => (hl k hk).1) e h

theorem bCtx_of_minted {w : MintWorld} {ctx : EvalCtx} (h : MCtx w ctx) : BCtx w.bound ctx :=
  ⟨fun a ha => bAlg_of_minted (h.1 a ha), deepOptScope_mono (fun _ _ hl k hk => (hl k hk).1) _ h.2⟩

/-! ## 3. Static selection keeps every activation bound -/

section Static

variable {top : Nat}

theorem deepProps_mem {c : LevelCond} : ∀ {ps : List PropDef} {p : PropDef}, deepProps c ps → p ∈ ps →
    deepAlg c p.alg
  | [], _, _, hp => nomatch hp
  | q :: ps, p, h, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨_, a, _, _, _, _⟩ := p
      exact h.1
    · exact deepProps_mem h.2 hp

theorem deepExprs_mem {c : LevelCond} : ∀ {xs : List Expr} {e : Expr}, deepExprs c xs → e ∈ xs → deepExpr c e
  | [], _, _, he => nomatch he
  | x :: xs, e, h, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact deepExprs_mem h.2 he

/-- A member a property list declares is bounded with the list. -/
theorem bnd_find {ps : List PropDef} {p : PropDef} {q : PropDef → Bool} (hps : BProps top ps)
    (h : ps.find? q = some p) : BAlg top p.alg :=
  deepProps_mem hps (List.mem_of_find?_eq_some h)

theorem bnd_lookupPropDefAny {a : Algorithm} {k : Ident} {p : PropDef} (ha : BAlg top a)
    (h : a.lookupPropDefAny? k = some p) : BAlg top p.alg :=
  bnd_find ha.props h

theorem bnd_lookupPropDefPublic {a : Algorithm} {k : Ident} {p : PropDef} (ha : BAlg top a)
    (h : a.lookupPropDefPublic? k = some p) : BAlg top p.alg :=
  bnd_find ha.props h

theorem bnd_lookupPublicProp {a : Algorithm} {k : Ident} {r : Algorithm} (ha : BAlg top a)
    (h : a.lookupPublicProp k = some r) : BAlg top r := by
  unfold Algorithm.lookupPublicProp lookupPropPublic at h
  cases hp : KatLang.lookupPropDefPublic? a.props k with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    cases h
    exact bnd_find ha.props hp

theorem bnd_lookupProp {a : Algorithm} {k : Ident} {r : Algorithm} (ha : BAlg top a)
    (h : a.lookupProp k = some r) : BAlg top r := by
  unfold Algorithm.lookupProp lookupPropAny at h
  cases hp : KatLang.lookupPropDefAny? a.props k with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    cases h
    exact bnd_find ha.props hp

/-- The level the structural parent walk returns is a level of the chain, so it is bounded with it, and so is the
    member it declares. -/
theorem bnd_parentProperty {name : Ident} :
    ∀ {sc : ScopeCtx} {level : ScopeCtx} {prop : PropDef}, BScope top sc →
      parentProperty? sc name = some (level, prop) →
      BScope top level ∧ BAlg top prop.alg
  | .mk parent ps op props out br act id, level, prop, h, hp => by
    unfold parentProperty? at hp
    cases hf : KatLang.lookupPropDefAny? (ScopeCtx.props (.mk parent ps op props out br act id)) name with
    | some p =>
      rw [hf] at hp
      cases hp
      exact ⟨h, bnd_find h.2.2.1 hf⟩
    | none =>
      rw [hf] at hp
      cases parent with
      | none => cases hp
      | some sc' => exact bnd_parentProperty h.1 hp

theorem bnd_lookupInParentsDirect {sc : ScopeCtx} {name : Ident} {r : Algorithm} (h : BScope top sc)
    (hr : lookupInParentsDirect sc name = some r) : BAlg top r := by
  unfold lookupInParentsDirect at hr
  cases hp : parentProperty? sc name with
  | none => rw [hp] at hr; cases hr
  | some lp =>
    obtain ⟨level, prop⟩ := lp
    rw [hp] at hr
    cases hr
    obtain ⟨hl, hprop⟩ := bnd_parentProperty h hp
    exact withParent_bnd hl hprop

theorem bnd_lookupInParentsStructuralProperty {sc : ScopeCtx} {name : Ident} {r : ResolvedProperty}
    (h : BScope top sc) (hr : lookupInParentsStructuralProperty sc name = some r) : BAlg top r.alg := by
  unfold lookupInParentsStructuralProperty at hr
  cases hp : parentProperty? sc name with
  | none => rw [hp] at hr; cases hr
  | some lp =>
    obtain ⟨level, prop⟩ := lp
    rw [hp] at hr
    cases hr
    obtain ⟨hl, hprop⟩ := bnd_parentProperty h hp
    exact withParent_bnd hl hprop

theorem bnd_lookupLexicalDirect {a : Algorithm} {name : Ident} {r : Algorithm} (ha : BAlg top a)
    (hr : lookupLexicalDirect a name = some r) : BAlg top r := by
  unfold lookupLexicalDirect at hr
  cases hp : a.lookupProp name with
  | some child =>
    rw [hp] at hr
    cases hr
    exact childOf_bnd ha (bnd_lookupProp ha hp)
  | none =>
    rw [hp] at hr
    cases hpa : Algorithm.parent a with
    | none => rw [hpa] at hr; cases hr
    | some sc =>
      rw [hpa] at hr
      have hsc : BScope top sc := by have := ha.parent; rw [hpa] at this; exact this
      exact bnd_lookupInParentsDirect hsc hr

theorem bnd_forOpens {sc : ScopeCtx} (h : BScope top sc) : BAlg top (Algorithm.forOpens sc) := by
  obtain ⟨parent, ps, op, props, out, br, act, id⟩ := sc
  exact ⟨h, h.2.1, trivial, trivial⟩

/-- The head of a static path is a part of the path. -/
theorem bnd_staticAliasPath_head : ∀ {e head : Expr} {steps : List Ident}, BExpr top e →
    Expr.staticAliasPath? e = some (head, steps) → BExpr top head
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
        exact bnd_staticAliasPath_head he.1 hr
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

theorem bnd_wireOpenBlockToGlobalScope {ctx : EvalCtx} {a : Algorithm} (hc : BCtx top ctx) (ha : BAlg top a) :
    BAlg top (wireOpenBlockToGlobalScope ctx a) := by
  unfold wireOpenBlockToGlobalScope
  split
  · rename_i g _ hg
    have hmem : g ∈ ctx.callStack := List.mem_reverse.mp (List.mem_of_mem_head? hg)
    exact childOf_bnd (hc.1 g hmem) ha
  · exact ha

/-! ### The `open` walk -/

theorem okPost_openNavigateWith (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission)) {ctx : EvalCtx}
    (hc : BCtx top ctx) (hs : ∀ v, BAlg top v → OkPost (structureOf v) (fun r => BAlg top r.1))
    (notStatic : Error) :
    ∀ (steps : List Ident) (value : Algorithm) (rn : String), BAlg top value →
      OkPost (openNavigateWith structureOf ctx notStatic value rn steps) (fun r => ∀ v, r.1 = some v → BAlg top v)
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
        refine okPost_bind (okPost_openNavigateWith structureOf hc hs notStatic rest _ _
          (childOfInContext_bnd hr (bnd_lookupPropDefAny hr hp) hc)) (fun r hr' => ?_)
        obtain ⟨endpoint, later⟩ := r
        exact okPost_pure hr'
    | none =>
      dsimp only
      split
      · exact okPost_pure (fun v h => by cases h)
      · split
        · exact okPost_error _
        · exact okPost_error _

theorem okPost_error_bind {α β : Type} {f : α → EvalM β} {P : β → Prop} (e : Error) :
    OkPost (EvalM.error e >>= f) P :=
  okPost_bind (Q := fun _ => False) (okPost_error e) (fun _ h => h.elim)

theorem okPost_openStructure {ctx : EvalCtx} (hc : BCtx top ctx) :
    ∀ (fuel : Nat) (a : Algorithm), BAlg top a → OkPost (openStructure fuel ctx a) (fun r => BAlg top r.1)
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
        have hhead : BExpr top head := bnd_staticAliasPath_head ha.2.2.2 hp
        dsimp only
        have tail : ∀ start, BAlg top start →
            OkPost (openNavigateWith (fun value => openStructure fuel ctx value) ctx
              (Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName target))) start (openExprName head)
              steps) (fun r => ∀ v, r.1 = some v → BAlg top v) :=
          fun start hstart => okPost_openNavigateWith _ hc (fun v hv => okPost_openStructure hc fuel v hv) _ steps
            start _ hstart
        split
        · rename_i name
          split
          · rename_i found hfound
            split
            · exact okPost_error_bind _
            · refine okPost_bind (okPost_pure (bnd_lookupLexicalDirect ha hfound)) (fun start hstart => ?_)
              refine okPost_bind (tail start hstart) (fun r hr => ?_)
              obtain ⟨endpoint, walked⟩ := r
              cases endpoint with
              | none => exact okPost_pure ha
              | some value =>
                exact okPost_bind (okPost_openStructure hc fuel value (hr value rfl)) (fun r' hr' => okPost_pure hr')
          · exact okPost_error_bind _
        · rename_i block
          refine okPost_bind (okPost_pure (childOfInContext_bnd ha hhead hc)) (fun start hstart => ?_)
          refine okPost_bind (tail start hstart) (fun r hr => ?_)
          obtain ⟨endpoint, walked⟩ := r
          cases endpoint with
          | none => exact okPost_pure ha
          | some value =>
            exact okPost_bind (okPost_openStructure hc fuel value (hr value rfl)) (fun r' hr' => okPost_pure hr')
        · exact okPost_error_bind _
    · exact okPost_pure ha

theorem okPost_resolveAlgForOpen {ctx : EvalCtx} (hc : BCtx top ctx) :
    ∀ (e : Expr), BExpr top e → OkPost (resolveAlgForOpen e ctx) (fun r => BAlg top r.1)
  | .algorithmExpr a, he => by
    unfold resolveAlgForOpen
    exact okPost_pure (bnd_wireOpenBlockToGlobalScope hc he)
  | .capture _, _ => by unfold resolveAlgForOpen; exact okPost_throw _
  | .resolve n, _ => by
    unfold resolveAlgForOpen
    split
    · rename_i a rest hs
      have ha : BAlg top a := hc.1 a (by rw [hs]; exact List.mem_cons_self)
      cases hl : lookupInParentsDirect (scopeInContext a ctx) n with
      | some r =>
        dsimp only
        split
        · exact okPost_error _
        · exact okPost_pure (bnd_lookupInParentsDirect (scopeInContext_bnd ha hc) hl)
      | none => exact okPost_error _
    · exact okPost_error _
  | .dotMember o n fb none, he => by
    unfold resolveAlgForOpen
    refine okPost_bind (okPost_resolveAlgForOpen hc o he.1) (fun r hr => ?_)
    obtain ⟨receiver, path⟩ := r
    dsimp only at hr ⊢
    refine okPost_bind (okPost_openStructure hc _ receiver hr) (fun r' hr' => ?_)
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
              exact okPost_pure (childOfInContext_bnd hr' (bnd_lookupPublicProp hr' hpub) hc)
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

theorem okPost_resolveOpen {ctx : EvalCtx} (hc : BCtx top ctx) (e : Expr) (he : BExpr top e) :
    OkPost (resolveOpen e ctx) (fun r => BAlg top r.1) := by
  unfold resolveOpen
  split
  · exact okPost_error _
  · refine okPost_bind (okPost_resolveAlgForOpen hc e he) (fun r hr => ?_)
    obtain ⟨target, path⟩ := r
    dsimp only at hr ⊢
    refine okPost_bind (okPost_openStructure hc _ target hr) (fun r' hr' => ?_)
    obtain ⟨provider, crossed⟩ := r'
    dsimp only at hr' ⊢
    split
    · exact okPost_error _
    · split
      · exact okPost_error _
      · exact okPost_pure hr'

/-- The providers of a level's opens: each one a resolved target. -/
theorem okPost_resolveAllOpens {a : Algorithm} {ctx : EvalCtx} (ha : BAlg top a) (hc : BCtx top ctx) :
    OkPost (resolveAllOpens a ctx) (fun r => ∀ p ∈ r.1, BAlg top p.lib) := by
  unfold resolveAllOpens
  have htag : ∀ x ∈ List.mapIdx (fun idx e =>
      ((match e.openTargetHead with
        | Expr.algorithmExpr _ => toString "(inline#" ++ toString idx ++ toString ")"
        | Expr.capture _ => toString "(inline#" ++ toString idx ++ toString ")"
        | _ => openExprName e), e)) a.opens, BExpr top x.2 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    exact deepExprs_mem ha.opens (List.getElem_mem hi)
  refine okPost_bind (Q := fun st : List String × List (String × Expr) => ∀ x ∈ st.2, BExpr top x.2)
    (okPost_forIn _ _ _ (fun st : List String × List (String × Expr) => ∀ x ∈ st.2, BExpr top x.2)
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
    have hacc : ∀ x ∈ st.2.reverse, BExpr top x.2 := fun x hx => hst x (List.mem_reverse.mp hx)
    refine okPost_bind_any (fun _ => ?_)
    refine okPost_bind (okPost_mapM (Q := fun x : String × Expr => BExpr top x.2)
      (P := fun y : ResolvedOpen × List OpenAdmission => BAlg top y.1.lib) hacc (fun x hx => ?_))
      (fun resolved hres => ?_)
    · obtain ⟨key, e⟩ := x
      refine okPost_bind (okPost_withCtx _ (okPost_resolveOpen hc e hx)) (fun r hr => ?_)
      obtain ⟨lib, admissions⟩ := r
      exact okPost_pure (P := fun y : ResolvedOpen × List OpenAdmission => BAlg top y.1.lib) hr
    · refine okPost_pure (fun p hp => ?_)
      dsimp only at hp
      have hfold : ∀ (xs acc : List ResolvedOpen), (∀ q ∈ acc, BAlg top q.lib) →
          (∀ q ∈ xs, BAlg top q.lib) →
          ∀ q ∈ xs.foldl (fun providers r =>
            if (r.lib.declarationId.isSome && providers.any fun p => sameRepeatedCallableIdentity p.lib r.lib) = true
            then providers else providers ++ [r]) acc, BAlg top q.lib := by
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

theorem okPost_lookupOpenProperties {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : BAlg top a)
    (hc : BCtx top ctx) :
    OkPost (lookupOpenProperties a name ctx) (fun r => ∀ p, r.1 = some p → BAlg top p.alg) := by
  unfold lookupOpenProperties
  refine okPost_bind (okPost_resolveAllOpens ha (openContext_bnd ha hc)) (fun r hr => ?_)
  obtain ⟨resolvedOpens, admissions⟩ := r
  refine okPost_bind (Q := fun hits : List OpenPropertyHit => ∀ h ∈ hits, BAlg top h.property.alg)
    (okPost_forIn _ _ _ _ (fun _ h => nomatch h) ?_) (fun hits hh => ?_)
  · intro ri hri hits hhits
    dsimp only
    split
    · rename_i prop hprop
      refine okPost_pure (fun h hh => ?_)
      rcases List.mem_cons.mp hh with rfl | hh
      · exact childOfInContext_bnd (hr ri hri) (bnd_lookupPropDefPublic (hr ri hri) hprop) hc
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

theorem okPost_lookupOpenPropertiesInParentChain {name : Ident} {ctx : EvalCtx} (hc : BCtx top ctx) :
    ∀ (sc : ScopeCtx), BScope top sc →
      OkPost (lookupOpenPropertiesInParentChain sc name ctx) (fun r => ∀ p, r.1 = some p → BAlg top p.alg)
  | .mk parent ps op props out br act id, h => by
    unfold lookupOpenPropertiesInParentChain
    refine okPost_bind (okPost_lookupOpenProperties (bnd_forOpens h) hc) (fun r hr => ?_)
    obtain ⟨found, level⟩ := r
    cases found with
    | some r' => exact okPost_pure hr
    | none =>
      dsimp only
      cases parent with
      | none => exact okPost_pure (fun p hp => by cases hp)
      | some sc' =>
        dsimp only
        refine okPost_bind (okPost_lookupOpenPropertiesInParentChain hc sc' h.1) (fun r' hr' => ?_)
        obtain ⟨found', later⟩ := r'
        exact okPost_pure hr'

theorem okPost_lookupOpenPropertiesInChain {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : BAlg top a)
    (hc : BCtx top ctx) :
    OkPost (lookupOpenPropertiesInChain a name ctx) (fun r => ∀ p, r = some p → BAlg top p.alg) := by
  unfold lookupOpenPropertiesInChain
  refine okPost_bind (okPost_lookupOpenProperties ha hc) (fun r hr => ?_)
  obtain ⟨found, level⟩ := r
  cases found with
  | some r' => exact okPost_pure (fun p hp => by cases hp; exact hr r' rfl)
  | none =>
    dsimp only
    cases hpa : Algorithm.parent a with
    | none => exact okPost_pure (fun p hp => by cases hp)
    | some sc =>
      dsimp only
      have hsc : BScope top sc := by have := ha.parent; rw [hpa] at this; exact this
      refine okPost_bind (okPost_lookupOpenPropertiesInParentChain hc sc hsc) (fun r' hr' => ?_)
      obtain ⟨found', later⟩ := r'
      cases found' with
      | some r'' => exact okPost_pure (fun p hp => by cases hp; exact hr' r'' rfl)
      | none => exact okPost_pure (fun p hp => by cases hp)

/-! ### The lexical lookup and the static path -/

/-- **THE LEXICAL SELECTION KEEPS EVERY ACTIVATION BOUND**: a local member, an enclosing level's member and a member
    an `open` provides are each wired within any bound of the head and the context. -/
theorem okPost_lookupLexicalPropertyRaw {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : BAlg top a)
    (hc : BCtx top ctx) : OkPost (lookupLexicalPropertyRaw a name ctx) (fun r => BAlg top r.alg) := by
  unfold lookupLexicalPropertyRaw
  cases hp : Algorithm.lookupPropDefAny? a name with
  | some prop => exact okPost_pure (childOfInContext_bnd ha (bnd_lookupPropDefAny ha hp) hc)
  | none =>
    dsimp only
    cases hpa : Algorithm.parent a with
    | some sc =>
      dsimp only
      have hsc : BScope top sc := by have := ha.parent; rw [hpa] at this; exact this
      cases hl : lookupInParentsStructuralProperty sc name with
      | some r =>
        dsimp only
        split
        · exact okPost_error _
        · exact okPost_pure (bnd_lookupInParentsStructuralProperty hsc hl)
      | none =>
        dsimp only
        refine okPost_bind (okPost_lookupOpenPropertiesInChain ha hc) (fun r hr => ?_)
        cases r with
        | some r' => exact okPost_pure (hr r' rfl)
        | none => exact okPost_error _
    | none =>
      dsimp only
      refine okPost_bind (okPost_lookupOpenPropertiesInChain ha hc) (fun r hr => ?_)
      cases r with
      | some r' => exact okPost_pure (hr r' rfl)
      | none => exact okPost_error _

theorem okPost_lookupLexicalPropertyNoted {a : Algorithm} {name : Ident} {ctx : EvalCtx} (ha : BAlg top a)
    (hc : BCtx top ctx) : OkPost (lookupLexicalPropertyNoted a name ctx) (fun r => BAlg top r.alg) := by
  unfold lookupLexicalPropertyNoted
  refine okPost_bind (okPost_lookupLexicalPropertyRaw ha hc) (fun r hr => ?_)
  exact okPost_bind_any (fun _ => okPost_pure hr)

theorem okPost_aliasStepNavigate (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm)) {stepCtx : EvalCtx}
    (hc : BCtx top stepCtx)
    (hs : ∀ v, BAlg top v → OkPost (structureOf v stepCtx) (fun r => ∀ x, r = some x → BAlg top x))
    (notStatic : Error) :
    ∀ (steps : List Ident) (value : Algorithm) (last : Option ResolvedProperty) (rn : String), BAlg top value →
      (∀ r, last = some r → BAlg top r.alg) →
      OkPost (aliasStepNavigateWith structureOf stepCtx notStatic value last rn steps)
        (fun r => ∀ x, r = some x → BAlg top x.alg)
  | [], value, last, rn, _, hl => by
    rw [aliasStepNavigateWith]
    exact okPost_pure hl
  | member :: rest, value, last, rn, hv, _ => by
    rw [aliasStepNavigateWith]
    refine okPost_bind (hs value hv) (fun r hr => ?_)
    cases r with
    | none => exact okPost_error _
    | some receiver =>
      have hrec : BAlg top receiver := hr receiver rfl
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
          have hw := childOfInContext_bnd hrec (bnd_lookupPropDefAny hrec hp) hc
          exact okPost_aliasStepNavigate structureOf hc hs notStatic rest _ _ _ hw (fun r h => by cases h; exact hw)
      | none =>
        dsimp only
        split
        · exact okPost_error _
        · exact okPost_error _

/-- **THE BINDING A STATIC PATH SELECTS** keeps any bound of the owner, the path and the context, given receivers'
    structures that keep it. -/
theorem okPost_staticPathSelect (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm)) {owner : Algorithm}
    {target : Expr} {stepCtx : EvalCtx} (ho : BAlg top owner) (ht : BExpr top target) (hc : BCtx top stepCtx)
    (hs : ∀ v, BAlg top v → OkPost (structureOf v stepCtx) (fun r => ∀ x, r = some x → BAlg top x)) :
    OkPost (staticPathSelectWith structureOf owner target stepCtx) (fun r => BAlg top r.alg) := by
  unfold staticPathSelectWith
  split
  · exact okPost_error _
  · rename_i name steps hp
    refine okPost_bind (okPost_lookupLexicalPropertyNoted ho hc) (fun r hr => ?_)
    refine okPost_bind (okPost_aliasStepNavigate structureOf hc hs _ steps r.alg (some r) name hr
      (fun x hx => by cases hx; exact hr)) (fun o ho' => ?_)
    cases o with
    | some found => exact okPost_pure (ho' found rfl)
    | none => exact okPost_error _
  · rename_i block steps hp
    have hb : BExpr top (.algorithmExpr block) := bnd_staticAliasPath_head ht hp
    refine okPost_bind (okPost_aliasStepNavigate structureOf hc hs _ steps (wireToCaller stepCtx block) none _
      (wireToCaller_bnd hc hb) (fun x hx => by cases hx)) (fun o ho' => ?_)
    cases o with
    | some found => exact okPost_pure (ho' found rfl)
    | none => exact okPost_error _
  · exact okPost_error _

end Static


/-! ## 4. The static chases keep every activation bound -/

/-- The algorithm an alias chase ends at. -/
def chaseAlg : AliasChaseEnd → Algorithm
  | .identity alg _ => alg
  | .valueView a => a
  | .runtime a => a

/-- **THE STATIC CONTRACT** of a recursive evaluator: the alias chases that project no runtime step (the
    static-only chase and the VALUE chase), the VALUE target and the VALUE lookup each answer an algorithm within
    EVERY activation bound of their arguments. Nothing about the state: a route decision inside a chase may
    evaluate, but it answers a Boolean. -/
structure RecStatic (rec : EvalRec) : Prop where
  chase : ∀ (top : Nat) (fc : Bool) (a : Algorithm) (ctx : EvalCtx) (visited : List AliasChaseKey)
    (last : Option (Algorithm × PropDef)), BAlg top a → BCtx top ctx →
      OkPost (rec.resolveAliasChase fc false a ctx visited last) (fun r => BAlg top (chaseAlg r))
  valueTarget : ∀ (top : Nat) (a : Algorithm) (ctx : EvalCtx), BAlg top a → BCtx top ctx →
    OkPost (rec.resolveAliasValueTarget a ctx) (fun r => BAlg top r.alg)
  valueLookup : ∀ (top : Nat) (a : Algorithm) (name : Ident) (ctx : EvalCtx), BAlg top a → BCtx top ctx →
    OkPost (rec.lookupLexicalValueProperty a name ctx) (fun r => BAlg top r.alg)

section Chases

variable {rec : EvalRec} (h : RecStatic rec) (top : Nat)
include h

/-- **THE CHASE THAT PROJECTS NOTHING** (`EvalBody.resolveAliasChase` with `projectRuntime = false`): it stops at
    its argument, at the first runtime-target alias, or after a static step selected in the alias's own scope; a
    route decision is only a Boolean. -/
theorem body_chase (fc : Bool) (a : Algorithm) (ctx : EvalCtx) (visited : List AliasChaseKey)
    (last : Option (Algorithm × PropDef)) (ha : BAlg top a) (hc : BCtx top ctx) :
    OkPost (EvalBody.resolveAliasChase rec fc false a ctx visited last) (fun r => BAlg top (chaseAlg r)) := by
  unfold EvalBody.resolveAliasChase
  split
  · rename_i parent opens props target id reference
    split
    · exact okPost_pure ha
    · dsimp only
      split
      · exact okPost_error _
      · refine okPost_bind_any (fun isRuntime => ?_)
        split
        · split
          · exact okPost_pure ha
          · rename_i hnot
            exact absurd rfl hnot
        · have hstep : BCtx top (ctx.push (.alias parent opens props target id reference)) := push_bnd ha hc
          unfold resolveAliasStepWith
          refine okPost_bind (okPost_staticPathSelect _ ha ha.2.2.2 hstep (fun v hv => ?_)) (fun next hnext => ?_)
          · refine okPost_bind (h.chase top false v _ _ none hv hstep) (fun r hr => ?_)
            cases r with
            | identity found _ => exact okPost_pure (fun x hx => by cases hx; exact hr)
            | valueView _ => exact okPost_pure (fun x hx => by cases hx)
            | runtime _ => exact okPost_pure (fun x hx => by cases hx)
          · exact h.chase top fc next.alg ctx _ _ hnext hc
  · exact okPost_pure ha

/-- The VALUE target: the alias the VALUE chase ends at. -/
theorem body_valueTarget (a : Algorithm) (ctx : EvalCtx) (ha : BAlg top a) (hc : BCtx top ctx) :
    OkPost (EvalBody.resolveAliasValueTarget rec a ctx) (fun r => BAlg top r.alg) := by
  unfold EvalBody.resolveAliasValueTarget
  refine okPost_bind (h.chase top true a ctx [] none ha hc) (fun chased hchased => ?_)
  refine okPost_bind_any (fun static => ?_)
  cases chased with
  | identity target last =>
    cases last with
    | some p => obtain ⟨owner, binding⟩ := p; exact okPost_pure hchased
    | none => exact okPost_pure hchased
  | valueView alias => exact okPost_pure hchased
  | runtime alias => exact okPost_pure hchased

/-- The VALUE lookup: the selected binding, or its VALUE target. -/
theorem body_valueLookup (a : Algorithm) (name : Ident) (ctx : EvalCtx) (ha : BAlg top a) (hc : BCtx top ctx) :
    OkPost (EvalBody.lookupLexicalValueProperty rec a name ctx) (fun r => BAlg top r.alg) := by
  unfold EvalBody.lookupLexicalValueProperty
  refine okPost_bind (okPost_lookupLexicalPropertyNoted ha hc) (fun resolved hr => ?_)
  split
  · exact h.valueTarget top _ ctx hr hc
  · exact okPost_pure hr

end Chases

/-- One more evaluator step keeps the static contract. -/
theorem recStatic_evalStep {rec : EvalRec} (h : RecStatic rec) : RecStatic (evalStep rec) :=
  ⟨fun top fc a ctx visited last ha hc => body_chase h top fc a ctx visited last ha hc,
   fun top a ctx ha hc => body_valueTarget h top a ctx ha hc,
   fun top a name ctx ha hc => body_valueLookup h top a name ctx ha hc⟩

theorem OkPost.normalize {α : Type} {m : EvalM α} {P : α → Prop} (hm : OkPost m P) :
    OkPost m.normalizeIncomplete P := by
  intro s a t hr
  by_cases hi : (m.runState s).1 = .error .fuelExhausted
  · rw [normalize_of_incomplete m s hi] at hr
    cases hr
  · rw [normalize_of_complete m s hi] at hr
    exact hm s a t hr

theorem recStatic_normalize {rec : EvalRec} (h : RecStatic rec) :
    RecStatic (fun c => (rec c).normalizeIncomplete) :=
  ⟨fun top fc a ctx visited last ha hc => (h.chase top fc a ctx visited last ha hc).normalize,
   fun top a ctx ha hc => (h.valueTarget top a ctx ha hc).normalize,
   fun top a name ctx ha hc => (h.valueLookup top a name ctx ha hc).normalize⟩

/-- The everywhere-incomplete answer completes with nothing. -/
theorem okPost_evalFuel_zero (c : EvalCall) (P : c.Ret → Prop) : OkPost (evalFuel 0 c) P := by
  intro s a t hr
  cases hr

/-- **EVERY FUEL ITERATE** of the evaluator keeps the static contract. -/
theorem recStatic_evalFuel : ∀ n, RecStatic (evalFuel n)
  | 0 => ⟨fun _ fc a ctx visited last _ _ => okPost_evalFuel_zero (.resolveAliasChase fc false a ctx visited last) _,
      fun _ a ctx _ _ => okPost_evalFuel_zero (.resolveAliasValueTarget a ctx) _,
      fun _ a name ctx _ _ => okPost_evalFuel_zero (.lookupLexicalValueProperty a name ctx) _⟩
  | Nat.succ n => recStatic_normalize (recStatic_evalStep (recStatic_evalFuel n))

/-- A completed production request is answered exactly by a large enough fuel iterate. -/
theorem okPost_production {c : EvalCall} {P : c.Ret → Prop} (h : ∀ n, OkPost (evalFuel n c) P) :
    OkPost (evalUnbounded c) P := by
  intro s a t hr
  have hc : ProductionCompletes (evalUnbounded c) s := by
    unfold ProductionCompletes
    rw [hr]
    exact fun h' => nomatch h'
  obtain ⟨n, hn⟩ := evalFuel_eventually c s hc
  exact h n s a t ((hn n (Nat.le_refl n)).trans hr)

/-- **PRODUCTION** keeps the static contract. -/
theorem recStatic_evalUnbounded : RecStatic evalUnbounded :=
  ⟨fun top fc a ctx visited last ha hc => okPost_production (c := .resolveAliasChase fc false a ctx visited last)
      (fun n => (recStatic_evalFuel n).chase top fc a ctx visited last ha hc),
   fun top a ctx ha hc => okPost_production (c := .resolveAliasValueTarget a ctx)
      (fun n => (recStatic_evalFuel n).valueTarget top a ctx ha hc),
   fun top a name ctx ha hc => okPost_production (c := .lookupLexicalValueProperty a name ctx)
      (fun n => (recStatic_evalFuel n).valueLookup top a name ctx ha hc)⟩

/-- The static VALUE terminal of a written reference keeps any bound of its owner, the reference and the caller
    context. -/
theorem okPost_staticReferenceTerminal {rec : EvalRec} (h : RecStatic rec) {top : Nat} {owner : Algorithm}
    {reference : Expr} {ctx : EvalCtx} (ho : BAlg top owner) (hr : BExpr top reference) (hc : BCtx top ctx) :
    OkPost (EvalBody.staticReferenceTerminal rec owner reference ctx) (fun t => BAlg top t.alg) := by
  by_cases hname : ∃ name, reference = .resolve name
  · obtain ⟨name, rfl⟩ := hname
    rw [HeapInsertionBinderExits.staticReferenceTerminal_name]
    exact h.valueLookup top owner name ctx ho hc
  · have hn : ∀ name, reference ≠ .resolve name := fun name e => hname ⟨name, e⟩
    rw [HeapInsertionBinderExits.staticReferenceTerminal_path _ _ _ _ hn]
    refine okPost_bind (okPost_staticPathSelect _ ho hr hc (fun v hv => ?_)) (fun selected hs => ?_)
    · unfold HeapInsertionBinderExits.structureVia
      refine okPost_bind (h.chase top false v ctx [] none hv hc) (fun r hr' => ?_)
      cases r with
      | identity found _ => exact okPost_pure (fun x hx => by cases hx; exact hr')
      | valueView _ => exact okPost_pure (fun x hx => by cases hx)
      | runtime _ => exact okPost_pure (fun x hx => by cases hx)
    · exact h.valueTarget top selected.alg ctx hs hc

/-! ## 5. Completed runs keep the heap and the activations -/

/-- What the walk needs of the state between two of its points: every existing cell keeps its suspension (and the
    other `CellKept` facts), and the activation array is a prefix. -/
def Kept (s t : EvalState) : Prop := HeapKept s.needs t.needs ∧ ActivationPrefix s t

theorem Kept.refl (s : EvalState) : Kept s s := ⟨HeapKept.refl _, ActivationPrefix.refl s⟩

theorem Kept.trans {s t u : EvalState} (h₁ : Kept s t) (h₂ : Kept t u) : Kept s u :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem Kept.of_fields {s t : EvalState} (hn : t.needs = s.needs) (ha : t.lexicalActivations = s.lexicalActivations) :
    Kept s t := ⟨by rw [hn]; exact HeapKept.refl _, ActivationPrefix.of_eq ha⟩

/-- **THE KEEPING CONTRACT** of a recursive evaluator: every request that completes keeps `Kept`. -/
def RecKeeps (rec : EvalRec) : Prop :=
  ∀ c s, ((rec c).runState s).1 ≠ .error .fuelExhausted → Kept s ((rec c).runState s).2

/-- Every fuel iterate keeps the contract (`evalFuel_disciplined`, `activations_kept_core`). -/
theorem recKeeps_evalFuel (n : Nat) : RecKeeps (evalFuel n) := fun c s hne =>
  have hc : Completes (evalFuel n c) s := (evalFuel_completes_iff n c s).2 hne
  ⟨EvaluatorDiscipline.evalFuel_disciplined n c s hc, OwnerContextStability.activations_kept_core n c s hc⟩

/-- Production keeps it on every run (`evalUnbounded_disciplined`, `activations_kept`). -/
theorem recKeeps_evalUnbounded : RecKeeps evalUnbounded := fun c s _ =>
  ⟨EvaluatorDiscipline.evalUnbounded_disciplined c s, OwnerContextStability.activations_kept c s⟩

/-- A run of `m` that completes keeps `Kept`. -/
def KeepsNF {α : Type} (m : EvalM α) : Prop :=
  ∀ s, (m.runState s).1 ≠ .error .fuelExhausted → Kept s (m.runState s).2

/-- `m` leaves the heap and the activation array as they are. -/
def Inert {α : Type} (m : EvalM α) : Prop :=
  ∀ s, (m.runState s).2.needs = s.needs ∧ (m.runState s).2.lexicalActivations = s.lexicalActivations

theorem Inert.keepsNF {α : Type} {m : EvalM α} (h : Inert m) : KeepsNF m :=
  fun s _ => Kept.of_fields (h s).1 (h s).2

theorem inert_pure {α : Type} (a : α) : Inert (pure a : EvalM α) := fun _ => ⟨rfl, rfl⟩

theorem inert_bind {α β : Type} {m : EvalM α} {f : α → EvalM β} (hm : Inert m) (hf : ∀ a, Inert (f a)) :
    Inert (m >>= f) := by
  intro s
  rw [EvalM.bind_runState]
  rcases hmr : m.runState s with ⟨o, t⟩
  have ht := hm s
  rw [hmr] at ht
  cases o with
  | error e => exact ht
  | ok a =>
    dsimp only
    exact ⟨(hf a t).1.trans ht.1, (hf a t).2.trans ht.2⟩

theorem inert_stateFree {α : Type} {m : EvalM α} (h : MemberSettled.StateFree m) : Inert m := by
  obtain ⟨o, ho⟩ := h
  intro s
  rw [ho s]
  exact ⟨rfl, rfl⟩

theorem inert_cellInputsStep {α : Type} (step : CellRecords → Except Error (α × CellRecords)) :
    Inert (cellInputsStep step) := by
  intro s
  rw [cellInputsStep_run]
  cases step s.cellInputs with
  | error _ => exact ⟨rfl, rfl⟩
  | ok r => exact ⟨rfl, rfl⟩

theorem inert_noteCellInput (ctx : EvalCtx) (a : Nat) (e : Error) : Inert (noteCellInput ctx a e) := by
  unfold noteCellInput
  split
  · exact inert_pure ()
  · exact inert_cellInputsStep _

theorem inert_noteMemberAccess (ctx : EvalCtx) (reads : List Nat) (e : Error) :
    Inert (noteMemberAccess ctx reads e) := by
  unfold noteMemberAccess
  split
  · exact inert_pure ()
  · exact inert_cellInputsStep _

theorem inert_noteOpenAccess (ctx : EvalCtx) (r : ResolvedProperty) : Inert (noteOpenAccess ctx r) := by
  unfold noteOpenAccess
  split
  · refine inert_bind ?_ (fun _ => inert_noteMemberAccess _ _ _)
    generalize r.openAdmissions = admissions
    induction admissions with
    | nil => exact inert_pure _
    | cons x xs ih =>
      show Inert (noteOpenAdmission ctx x >>= fun _ => xs.forM (noteOpenAdmission ctx))
      refine inert_bind ?_ (fun _ => ih)
      unfold noteOpenAdmission
      split
      · exact inert_pure ()
      · exact inert_cellInputsStep _
  · exact inert_pure ()

theorem inert_lookupLexicalPropertyNoted (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    Inert (lookupLexicalPropertyNoted a name ctx) := by
  unfold lookupLexicalPropertyNoted
  exact inert_bind (inert_stateFree (MemberSettled.sf_lookupLexicalPropertyRaw a name ctx))
    (fun r => inert_bind (inert_noteOpenAccess ctx r) (fun _ => inert_pure r))

theorem inert_parameterNeedAddress (name : Ident) (ctx : EvalCtx) : Inert (parameterNeedAddress? name ctx) := by
  unfold parameterNeedAddress? capturedParameterActivation?
  refine inert_bind ?_ (fun _ => inert_pure _)
  split
  · exact inert_pure _
  · intro s; exact ⟨rfl, rfl⟩
  · exact inert_bind (inert_noteCellInput _ _ _) (fun _ s => ⟨rfl, rfl⟩)

theorem keepsNF_pure {α : Type} (a : α) : KeepsNF (pure a : EvalM α) := (inert_pure a).keepsNF

theorem keepsNF_error {α : Type} (e : Error) : KeepsNF (EvalM.error e : EvalM α) := fun s _ => Kept.refl s

theorem keepsNF_bind {α β : Type} {m : EvalM α} {f : α → EvalM β} (hm : KeepsNF m) (hf : ∀ a, KeepsNF (f a)) :
    KeepsNF (m >>= f) := by
  intro s hne
  have hk := hm s
  rw [EvalM.bind_runState] at hne ⊢
  generalize m.runState s = p at hne hk ⊢
  obtain ⟨o, t⟩ := p
  cases o with
  | error e =>
    dsimp only at hne hk ⊢
    exact hk (fun h' => hne (by injection h' with h'; rw [h']))
  | ok a =>
    dsimp only at hne hk ⊢
    exact (hk (fun h' => nomatch h')).trans (hf a t hne)

theorem keepsNF_attempt {α : Type} {m : EvalM α} (hm : KeepsNF m) : KeepsNF (evalAttempt m) := by
  intro s hne
  have hk := hm s
  rw [HeapInsertionBinderExits.evalAttempt_run] at hne ⊢
  generalize m.runState s = p at hne hk ⊢
  obtain ⟨o, t⟩ := p
  dsimp only at hne hk ⊢
  by_cases hi : o.isIncomplete = true
  · simp only [hi, ↓reduceIte] at hne
    exact absurd rfl hne
  · have ho : o ≠ .error .fuelExhausted := fun he => hi (by rw [he]; rfl)
    have ht : (if o.isIncomplete = true then ((.error .fuelExhausted : Except Error (Except Error α)), t)
        else (.ok o, t)).2 = t := by split <;> rfl
    rw [ht]
    exact hk ho

theorem keepsNF_rec {rec : EvalRec} (hk : RecKeeps rec) (c : EvalCall) : KeepsNF (rec c) := hk c

theorem keepsNF_aliasStepNavigate (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (hs : ∀ v c, KeepsNF (structureOf v c)) (stepCtx : EvalCtx) (notStatic : Error) :
    ∀ (steps : List Ident) (value : Algorithm) (last : Option ResolvedProperty) (rn : String),
      KeepsNF (aliasStepNavigateWith structureOf stepCtx notStatic value last rn steps)
  | [], value, last, rn => by rw [aliasStepNavigateWith]; exact keepsNF_pure _
  | member :: rest, value, last, rn => by
    rw [aliasStepNavigateWith]
    refine keepsNF_bind (hs value stepCtx) (fun r => ?_)
    cases r with
    | none => exact keepsNF_error _
    | some receiver =>
      dsimp only
      split
      · -- A member the receiver declares twice is refused (`memberDuplicate?`).
        split
        · exact keepsNF_error _
        · split
          · exact keepsNF_error _
          · exact keepsNF_bind (inert_noteMemberAccess _ _ _).keepsNF
              (fun _ => keepsNF_aliasStepNavigate structureOf hs stepCtx notStatic rest _ _ _)
      · split
        · exact keepsNF_error _
        · exact keepsNF_error _

theorem keepsNF_staticPathSelect (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (hs : ∀ v c, KeepsNF (structureOf v c)) (owner : Algorithm) (target : Expr) (stepCtx : EvalCtx) :
    KeepsNF (staticPathSelectWith structureOf owner target stepCtx) := by
  unfold staticPathSelectWith
  split
  · exact keepsNF_error _
  · refine keepsNF_bind (inert_lookupLexicalPropertyNoted _ _ _).keepsNF (fun r => ?_)
    refine keepsNF_bind (keepsNF_aliasStepNavigate structureOf hs stepCtx _ _ _ _ _) (fun o => ?_)
    cases o with
    | some _ => exact keepsNF_pure _
    | none => exact keepsNF_error _
  · refine keepsNF_bind (keepsNF_aliasStepNavigate structureOf hs stepCtx _ _ _ _ _) (fun o => ?_)
    cases o with
    | some _ => exact keepsNF_pure _
    | none => exact keepsNF_error _
  · exact keepsNF_error _

theorem keepsNF_staticReferenceTerminal {rec : EvalRec} (hk : RecKeeps rec) (owner : Algorithm) (reference : Expr)
    (ctx : EvalCtx) : KeepsNF (EvalBody.staticReferenceTerminal rec owner reference ctx) := by
  by_cases hname : ∃ name, reference = .resolve name
  · obtain ⟨name, rfl⟩ := hname
    rw [HeapInsertionBinderExits.staticReferenceTerminal_name]
    exact hk _
  · have hn : ∀ name, reference ≠ .resolve name := fun name e => hname ⟨name, e⟩
    rw [HeapInsertionBinderExits.staticReferenceTerminal_path _ _ _ _ hn]
    refine keepsNF_bind (keepsNF_staticPathSelect _ (fun v c => ?_) owner reference ctx) (fun _ => hk _)
    unfold HeapInsertionBinderExits.structureVia
    refine keepsNF_bind (hk _) (fun r => ?_)
    cases r <;> exact keepsNF_pure _

/-- **A COMPLETED HOP KEEPS THE HEAP AND THE ACTIVATIONS.** -/
theorem keepsNF_hop {rec : EvalRec} (hk : RecKeeps rec) (reference : Expr) (caller : EvalCtx) :
    KeepsNF (EvalBody.transparentRetainedCell? rec reference caller) := by
  unfold EvalBody.transparentRetainedCell?
  split
  · rename_i owner rest _ _
    refine keepsNF_bind (keepsNF_attempt (keepsNF_staticReferenceTerminal hk _ _ _)) (fun r => ?_)
    cases r with
    | error _ => exact keepsNF_pure _
    | ok terminal =>
      dsimp only
      split
      · split
        · exact keepsNF_pure _
        · exact (inert_parameterNeedAddress _ _).keepsNF
      · exact keepsNF_pure _
  · exact keepsNF_pure _


/-! ## 6. The hop descends from a born cell -/

/-- **A BORN SUSPENSION** at address `a` under the activation array `acts`. A suspended written expression's caller
    holds only cells below `a` in its own need tier, and its source and caller are bounded (`BExpr`, `BCtx`) by a
    count of activations that are all recorded, each with its need tier below `a`. Every other suspension is born. -/
def BornSusp (acts : Array ParameterActivation) (a : Nat) : NeedSuspension → Prop
  | .expression source caller _ =>
      (∀ p ∈ caller.needEnv, p.2 < a) ∧
      ∃ top : Nat, BExpr top source ∧ BCtx top caller ∧ top ≤ acts.size ∧
        ∀ k act, k < top → acts[k]? = some act → ∀ p ∈ act.needs, p.2 < a
  | _ => True

/-- **EVERY CELL IS BORN.** -/
def CellsBorn (s : EvalState) : Prop :=
  ∀ a c, s.needs[a]? = some c → BornSusp s.lexicalActivations a c.suspension

/-- A born suspension stays born while the activation array grows. -/
theorem BornSusp.mono {s t : EvalState} (h : ActivationPrefix s t) {a : Nat} :
    ∀ {susp : NeedSuspension}, BornSusp s.lexicalActivations a susp → BornSusp t.lexicalActivations a susp
  | .expression _ _ _, ⟨hn, w, hs, hc, hb, hk⟩ =>
      ⟨hn, w, hs, hc, Nat.le_trans hb h.size_le, fun k act hkb hact => by
        rw [h.lookup (Nat.lt_of_lt_of_le hkb hb)] at hact
        exact hk k act hkb hact⟩
  | .collector _, _ => trivial
  | .ready _, _ => trivial
  | .applied .., _ => trivial

theorem lookupAssoc_mem {A : Type} (name : Ident) : ∀ {env : Assoc Ident A} {v : A}, lookupAssoc name env = some v →
    (name, v) ∈ env
  | [], _, h => by simp [lookupAssoc] at h
  | (k, x) :: rest, v, h => by
    unfold lookupAssoc at h
    by_cases hk : name = k
    · subst hk
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [hk, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (lookupAssoc_mem name h)

/-- The owner level a parameter's walk finds is a level of the chain: its activation is on the chain. -/
theorem owner_activation_mem (name : Ident) : ∀ {chain : Option ScopeCtx} (sc : ScopeCtx), chain = some sc →
    ∀ owner id, requiredParameterOwner? sc name = some owner → owner.activation = some id →
      some id ∈ ScopeCtx.activationChain chain
  | none, _, h, _, _, _, _ => by cases h
  | some (.mk parent params opens props output branches activation decl), sc, h, owner, id, ho, hid => by
      cases h
      rw [KatLang.TotalLeaves.requiredParameterOwner?_equation] at ho
      split at ho
      · cases ho
        simp only [ScopeCtx.activation] at hid
        subst hid
        simp [ScopeCtx.activationChain]
      · cases hp : parent with
        | none =>
          simp only [ScopeCtx.parent, hp] at ho
          cases ho
        | some par =>
          simp only [ScopeCtx.parent, hp] at ho
          have := owner_activation_mem name (chain := parent) par hp owner id ho hid
          rw [hp] at this
          simp only [ScopeCtx.activationChain, List.mem_cons]
          exact Or.inr this

/-- **THE ACTIVATION A PARAMETER ROW READS** through the alias `A` pushed on a context is an activation of `A`'s own
    lexical chain. -/
theorem capturedParameter_push_activation {name : Ident} {ctx : EvalCtx} {A : Algorithm} {id : Nat}
    (h : capturedParameter name (ctx.push A) = .activation id) : some id ∈ ScopeCtx.activationChain A.parent := by
  have e : capturedParameter name (ctx.push A) =
      (if A.params.contains name then .own else
        match A.parent >>= fun parent => requiredParameterOwner? parent name with
        | none => .own
        | some owner =>
            match owner.activation with
            | some id => if (ctx.push A).isDetached id then .unavailable else .activation id
            | none => .unavailable) := rfl
  rw [e] at h
  split at h
  · cases h
  · cases hp : A.parent with
    | none =>
      rw [hp] at h
      cases h
    | some par =>
      have hb : (some par >>= fun parent => requiredParameterOwner? parent name) = requiredParameterOwner? par name :=
        rfl
      rw [hp, hb] at h
      cases ho : requiredParameterOwner? par name with
      | none =>
        rw [ho] at h
        cases h
      | some owner =>
        rw [ho] at h
        dsimp only at h
        cases hact : owner.activation with
        | none =>
          rw [hact] at h
          cases h
        | some id' =>
          rw [hact] at h
          dsimp only at h
          split at h
          · cases h
          · cases h
            have hmem := owner_activation_mem name par hp owner _ ho hact
            rwa [hp] at hmem

/-- **THE CELL A PARAMETER READ FINDS**: in the context's own need tier, or in the snapshot of the activation the
    read captures, recorded at the read's entry state. -/
theorem parameterNeedAddress_cases {name : Ident} {ctx : EvalCtx} {t u : EvalState} {next : Nat}
    (h : (parameterNeedAddress? name ctx).runState t = (.ok (some next), u)) :
    (name, next) ∈ ctx.needEnv ∨
      ∃ id act, capturedParameter name ctx = .activation id ∧ t.lexicalActivations[id]? = some act ∧
        (name, next) ∈ act.needs := by
  unfold parameterNeedAddress? capturedParameterActivation? at h
  rw [EvalM.bind_runState] at h
  cases hcp : capturedParameter name ctx with
  | own =>
    rw [hcp] at h
    have h' := congrArg Prod.fst h
    simp at h'
    exact Or.inl (lookupAssoc_mem name h')
  | unavailable =>
    rw [hcp] at h
    cases h
  | activation id =>
    rw [hcp] at h
    dsimp only at h
    rw [EvalM.bind_runState] at h
    rcases hn : (noteCellInput ctx id (Error.unknownName name)).runState t with ⟨o, t2⟩
    have hacts : t2.lexicalActivations = t.lexicalActivations := by
      have := (inert_noteCellInput ctx id (Error.unknownName name) t).2
      rw [hn] at this
      exact this
    rw [hn] at h
    cases o with
    | error e => cases h
    | ok _ =>
      dsimp only at h
      have hval : (get >>= fun st => (pure (st.lexicalActivations[id]?) : EvalM (Option ParameterActivation))).runState
          t2 = (.ok (t2.lexicalActivations[id]?), t2) := rfl
      rw [hval] at h
      dsimp only at h
      cases hact : t2.lexicalActivations[id]? with
      | none =>
        rw [hact] at h
        have h' := congrArg Prod.fst h
        simp at h'
        exact Or.inl (lookupAssoc_mem name h')
      | some act =>
        rw [hact] at h
        have h' := congrArg Prod.fst h
        simp at h'
        refine Or.inr ⟨id, act, rfl, ?_, lookupAssoc_mem name h'⟩
        rw [← hacts]
        exact hact

/-- **THE HOP DESCENDS.** From a born suspended written reference at `a`, a hop that answers a next cell answers
    one below `a`: the row's cell is in the caller's own need tier or in the snapshot of an activation below the
    caller's bound. -/
theorem hop_descends {rec : EvalRec} (hst : RecStatic rec) (hk : RecKeeps rec) {s : EvalState} {a : Nat}
    {source : Expr} {caller : EvalCtx} {values : ValEnv}
    (hb : BornSusp s.lexicalActivations a (.expression source caller values)) (next : Nat) {t : EvalState}
    (hrun : (EvalBody.transparentRetainedCell? rec source caller).runState s = (.ok (some next), t)) : next < a := by
  obtain ⟨hneeds, top, hsrc, hcaller, hbound, hacts⟩ := hb
  unfold EvalBody.transparentRetainedCell? at hrun
  split at hrun
  · rename_i p owner rest _ hstack
    have howner : BAlg top owner := hcaller.1 owner (by rw [hstack]; exact List.mem_cons_self)
    have hterm := okPost_attempt (okPost_staticReferenceTerminal hst howner hsrc hcaller)
    have hkeep := keepsNF_attempt (keepsNF_staticReferenceTerminal hk owner source caller)
    rw [EvalM.bind_runState] at hrun
    rcases h1 : (evalAttempt (EvalBody.staticReferenceTerminal rec owner source caller)).runState s with ⟨o1, t1⟩
    rw [h1] at hrun
    cases o1 with
    | error e => cases hrun
    | ok r =>
      have hK : Kept s t1 := by
        have := hkeep s
        rw [h1] at this
        exact this (fun h' => nomatch h')
      dsimp only at hrun
      cases r with
      | error e => cases hrun
      | ok terminal =>
        have hA : BAlg top terminal.alg := hterm s (.ok terminal) t1 h1 terminal rfl
        dsimp only at hrun
        split at hrun
        · rename_i A x hrow
          have hAm : BAlg top A := by
            unfold AliasTerminal.transparentParameterRow? at hrow
            split at hrow
            · split at hrow
              · split at hrow
                · cases hrow
                  exact hA
                · cases hrow
              · cases hrow
            · cases hrow
          split at hrun
          · cases hrun
          · rcases parameterNeedAddress_cases hrun with hmem | ⟨id, act, hcap, hact, hmem⟩
            · exact hneeds _ hmem
            · have hid : id < top :=
                activationChain_lt_of_bnd hAm.parent id (capturedParameter_push_activation hcap)
              rw [hK.2.lookup (Nat.lt_of_lt_of_le hid hbound)] at hact
              exact hacts id act hid hact _ hmem
        · cases hrun
  · cases hrun

/-! ## 7. The walk settles within the heap -/

theorem settles_mono {rec : EvalRec} {n a : Nat} {s : EvalState} (h : Settles rec n a s) :
    ∀ m, n ≤ m → Settles rec m a s := by
  induction h with
  | absent hn =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .absent hn
  | stops hc hne =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .stops hc hne
  | ends hc hs ho hno =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .ends hc hs ho hno
  | hop hc hs ho _ ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .hop hc hs ho (ih m' (by omega))

/-- **THE WALK SETTLES**: from a state whose cells up to `a` are born, the walk from `a` ends within `a + 1` hops. -/
theorem walk_settles {rec : EvalRec} (hst : RecStatic rec) (hk : RecKeeps rec) (a : Nat) :
    ∀ s : EvalState, (∀ x c, x ≤ a → s.needs[x]? = some c → BornSusp s.lexicalActivations x c.suspension) →
      Settles rec (a + 1) a s := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro s hborn
    cases hc : s.needs[a]? with
    | none => exact .absent hc
    | some c =>
      have hsize : a < s.needs.size := CallPlan.HeapKeeps.lt_of_get hc
      cases hsusp : c.suspension with
      | expression source caller values =>
        rcases hrun : (EvalBody.transparentRetainedCell? rec source caller).runState s with ⟨o, t⟩
        by_cases hnext : ∃ next, o = .ok (some next)
        · obtain ⟨next, rfl⟩ := hnext
          have hb : BornSusp s.lexicalActivations a (.expression source caller values) := by
            have := hborn a c (Nat.le_refl a) hc
            rw [hsusp] at this
            exact this
          have hlt : next < a := hop_descends hst hk hb next hrun
          have hK : Kept s t := by
            have := keepsNF_hop hk source caller s
            rw [hrun] at this
            exact this (fun h' => nomatch h')
          have hborn' : ∀ x c', x ≤ next → t.needs[x]? = some c' →
              BornSusp t.lexicalActivations x c'.suspension := by
            intro x c' hx hc'
            have hxs : x < s.needs.size := by omega
            have hc0 : s.needs[x]? = some s.needs[x] := Array.getElem?_eq_getElem hxs
            obtain ⟨c1, hc1, hkept⟩ := hK.1 x _ hc0
            rw [hc1] at hc'
            cases hc'
            rw [hkept.suspension]
            exact BornSusp.mono hK.2 (hborn x _ (by omega) hc0)
          exact .hop hc hsusp hrun (settles_mono (ih next hlt t hborn') a (by omega))
        · exact .ends hc hsusp hrun (fun next h => hnext ⟨next, h⟩)
      | collector slice => exact .stops hc (fun _ _ _ h => by rw [hsusp] at h; cases h)
      | ready v => exact .stops hc (fun _ _ _ h => by rw [hsusp] at h; cases h)
      | applied callee cells caller values name => exact .stops hc (fun _ _ _ h => by rw [hsusp] at h; cases h)

/-- **THE WALK IS FUEL-STABLE FOR EVERY EXTRA FUEL** from a state whose cells are born. -/
theorem fuelStable_of_born {rec : EvalRec} (hst : RecStatic rec) (hk : RecKeeps rec) {s : EvalState}
    (hs : CellsBorn s) (k a : Nat) : FuelStable rec k a s := by
  by_cases ha : a < s.needs.size
  · exact fuelStable_of_settles (walk_settles hst hk a s (fun x c _ hc => hs x c hc)) (by omega) k
  · have hnone : s.needs[a]? = none := Array.getElem?_eq_none (by omega)
    have hz : ∀ n, (EvalBody.retainedCellSlice? rec n a).runState s = (.ok none, s) := by
      intro n
      cases n with
      | zero => rfl
      | succ n =>
        rw [EvalBody.retainedCellSlice?, get_bind_run, hnone]
        rfl
    unfold FuelStable
    rw [hz, hz]

/-- **A LIVE STARTING CELL SETTLES WITHIN THE ORIGINAL BOUND** on a born heap: at most `a + 1 ≤ s.needs.size`
    inspections. -/
theorem settles_of_born_live {rec : EvalRec} (hst : RecStatic rec) (hk : RecKeeps rec) {s : EvalState}
    (hs : CellsBorn s) {a : Nat} (ha : a < s.needs.size) : ∃ n, n ≤ s.needs.size ∧ Settles rec n a s :=
  ⟨a + 1, ha, walk_settles hst hk a s (fun x c _ hc => hs x c hc)⟩

/-- Every starting address settles on a nonempty born heap. One inspection suffices to find
    an absent address, including an address beyond the end of the heap. -/
theorem settles_of_born_nonempty {rec : EvalRec} (hst : RecStatic rec) (hk : RecKeeps rec) {s : EvalState}
    (hs : CellsBorn s) (hne : 0 < s.needs.size) (a : Nat) : ∃ n, n ≤ s.needs.size ∧ Settles rec n a s := by
  by_cases ha : a < s.needs.size
  · exact settles_of_born_live hst hk hs ha
  · exact ⟨1, hne, .absent (Array.getElem?_eq_none (Nat.le_of_not_gt ha))⟩

/-- No walk settles without an inspection. So on an EMPTY heap, whose size offers none, no address settles within
    the original bound, although every walk there is fuel-stable (`fuelStable_of_born`): the walk from an absent
    address answers the same miss at every fuel. -/
theorem not_settles_zero {rec : EvalRec} {a : Nat} {s : EvalState} : ¬ Settles rec 0 a s := fun h => nomatch h

/-- **THE BINDER'S PROBE PREMISE HOLDS** on every born state, for every extra fuel. -/
theorem probeFuel_of_born {rec : EvalRec} (hst : RecStatic rec) (hk : RecKeeps rec) {s : EvalState}
    (hs : CellsBorn s) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (k : Nat) : ProbeFuel rec b args k s :=
  fun _ _ a _ _ _ => fuelStable_of_born hst hk hs k a

/-- Every fuel iterate of the evaluator: the probe premise on every born state. -/
theorem probeFuel_evalFuel (n : Nat) {s : EvalState} (hs : CellsBorn s) (b : Builtin)
    (args : List ResolvedArgumentAlgorithm) (k : Nat) : ProbeFuel (evalFuel n) b args k s :=
  probeFuel_of_born (recStatic_evalFuel n) (recKeeps_evalFuel n) hs b args k

/-- Production: the probe premise on every born state. -/
theorem probeFuel_evalUnbounded {s : EvalState} (hs : CellsBorn s) (b : Builtin)
    (args : List ResolvedArgumentAlgorithm) (k : Nat) : ProbeFuel evalUnbounded b args k s :=
  probeFuel_of_born recStatic_evalUnbounded recKeeps_evalUnbounded hs b args k

/-- **THE BINDER'S FRAGMENT OF `BodyInserted` ON BORN STATES**: at every call `bindSequenceBuiltinArguments …`,
    from EVERY born state of `P`, for recursive answers that keep the static and keeping contracts (every fuel iterate
    and production do: `recStatic_evalFuel`, `recKeeps_evalFuel`, `recStatic_evalUnbounded`, `recKeeps_evalUnbounded`).
    The fuel selection of `HeapInsertionBinderExits.bind_bodyInsertedAt` is discharged. -/
theorem bind_bodyInsertedAt_born (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hcalls : BinderCalls Q b metadata args ctx env) (hb : ∀ s, P s → base ≤ s.needs.size)
    (hprobe : b.readsRetainedCollector = true → CellInputsBlind P) :
    BodyInsertedAt Q P base count plan (.bindSequenceBuiltinArguments b metadata args ctx env)
      (fun reco s => CellsBorn s ∧ RecStatic reco ∧ RecKeeps reco) := by
  intro ι hbase hc hp recp reco hkeep hrec s hs
  exact HeapInsertionBinderExits.bind_bodyInsertedAt Q P base count plan b metadata args ctx env hcalls hb hprobe ι
    hbase hc hp recp reco hkeep hrec s ⟨hs.1, probeFuel_of_born hs.2.2.1 hs.2.2.2 hs.2.1 b args count⟩

/-- The same for the evaluator's own recursive answers: every fuel iterate and production. -/
theorem bind_bodyInsertedAt_production (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hcalls : BinderCalls Q b metadata args ctx env) (hb : ∀ s, P s → base ≤ s.needs.size)
    (hprobe : b.readsRetainedCollector = true → CellInputsBlind P) :
    BodyInsertedAt Q P base count plan (.bindSequenceBuiltinArguments b metadata args ctx env)
      (fun reco s => CellsBorn s ∧ (reco = evalUnbounded ∨ ∃ n, reco = evalFuel n)) := by
  intro ι hbase hc hp recp reco hkeep hrec s hs
  refine bind_bodyInsertedAt_born Q P base count plan b metadata args ctx env hcalls hb hprobe ι hbase hc hp recp
    reco hkeep hrec s ⟨hs.1, hs.2.1, ?_, ?_⟩
  · rcases hs.2.2 with rfl | ⟨n, rfl⟩
    · exact recStatic_evalUnbounded
    · exact recStatic_evalFuel n
  · rcases hs.2.2 with rfl | ⟨n, rfl⟩
    · exact recKeeps_evalUnbounded
    · exact recKeeps_evalFuel n

/-! ## 8. Where born cells come from -/

/-- The empty entry state of every public run: no cell. -/
theorem cellsBorn_empty : CellsBorn EvalState.empty := fun a c h => by
  simp [EvalState.empty] at h

/-- **A PUSH OF A BORN CELL** keeps every cell born. -/
theorem cellsBorn_push {s : EvalState} {c : NeedCell} (hs : CellsBorn s)
    (hc : BornSusp s.lexicalActivations s.needs.size c.suspension) :
    CellsBorn { s with needs := s.needs.push c } := by
  intro a c' h
  change (s.needs.push c)[a]? = some c' at h
  rw [Array.getElem?_push] at h
  split at h
  · rename_i heq
    cases h
    rw [heq]
    exact hc
  · exact hs a c' h

/-- An activation append keeps every cell born. -/
theorem cellsBorn_recordActivation {s : EvalState} (hs : CellsBorn s) (act : ParameterActivation) :
    CellsBorn { s with lexicalActivations := s.lexicalActivations.push act } :=
  fun a c h => BornSusp.mono (ActivationPrefix.push s act) (hs a c h)

/-- The cells below `n` are born. -/
def BornBelow (n : Nat) (s : EvalState) : Prop :=
  ∀ a c, a < n → s.needs[a]? = some c → BornSusp s.lexicalActivations a c.suspension

theorem cellsBorn_iff (s : EvalState) : CellsBorn s ↔ BornBelow s.needs.size s :=
  ⟨fun h a c _ hc => h a c hc, fun h a c hc => h a c (CallPlan.HeapKeeps.lt_of_get hc) hc⟩

/-- **EXISTING CELLS STAY BORN** across every state change that keeps their suspensions and extends the activation
    array: a write that keeps every suspension, and every completed request of a recursive evaluator that keeps the
    keeping contract (`recKeeps_evalFuel`, `recKeeps_evalUnbounded`). -/
theorem BornBelow.kept {n : Nat} {s t : EvalState} (hs : BornBelow n s) (hn : n ≤ s.needs.size) (hk : Kept s t) :
    BornBelow n t := by
  intro a c ha hc
  have hc0 : s.needs[a]? = some s.needs[a] := Array.getElem?_eq_getElem (by omega)
  obtain ⟨c1, hc1, hkept⟩ := hk.1 a _ hc0
  rw [hc1] at hc
  cases hc
  rw [hkept.suspension]
  exact BornSusp.mono hk.2 (hs a _ ha hc0)

theorem cellsBorn_production (c : EvalCall) {s : EvalState} (hs : CellsBorn s) :
    BornBelow s.needs.size ((evalUnbounded c).runState s).2 :=
  ((cellsBorn_iff s).1 hs).kept (Nat.le_refl _)
    ⟨EvaluatorDiscipline.evalUnbounded_disciplined c s, OwnerContextStability.activations_kept c s⟩

/-- **WHERE A BORN CELL COMES FROM.** A suspended written expression pushed at the end of the heap is born when its
    caller's need tier lies in the heap (E-5's `ValidCtx`), every recorded activation's need tier lies in the heap
    (E-5's `ValidActivations`), and its source and caller are bounded by the count of recorded activations: every
    activation index they carry was recorded before the push. -/
theorem bornSusp_fresh {s : EvalState} {source : Expr} {caller : EvalCtx} {values : ValEnv}
    (hctx : HeapAddressValidity.ValidCtx s.needs caller)
    (hacts : HeapAddressValidity.ValidActivations s.needs s.lexicalActivations)
    (hsrc : BExpr s.lexicalActivations.size source) (hcal : BCtx s.lexicalActivations.size caller) :
    BornSusp s.lexicalActivations s.needs.size (.expression source caller values) :=
  ⟨hctx, s.lexicalActivations.size, hsrc, hcal, Nat.le_refl _, fun k act _ hact => hacts k act hact⟩

/-- The same given two premises at the allocating state: E-5's `AddressInvariant.Inv` and E-37's
    `ActivationChainMinting.MInv`, for a caller and source minted in E-37's world (which bounds them by its bound,
    the count of recorded activations). -/
theorem bornSusp_of_invariants {s : EvalState} {source : Expr} {caller : EvalCtx} {values : ValEnv} {w : MintWorld}
    (hinv : AddressInvariant.Inv s) (hm : MInv w s) (hctx : HeapAddressValidity.ValidCtx s.needs caller)
    (hsrc : MExpr w source) (hcal : MCtx w caller) :
    BornSusp s.lexicalActivations s.needs.size (.expression source caller values) := by
  have hb : w.bound = s.lexicalActivations.size := hm.bound
  have hsrc' := bExpr_of_minted hsrc
  have hcal' := bCtx_of_minted hcal
  rw [hb] at hsrc' hcal'
  exact bornSusp_fresh hctx (fun i act h => (hinv.activations i act h).1) hsrc' hcal'

/-! ## 9. The original bound at an observed production entry

The residual records the next address and state only when *every* available inspection followed a reference.
This distinguishes a miss at a terminal cell from a miss caused by reaching the original fuel limit. It consumes
production's actual hop, including the state it returns. -/

def residual? (rec : EvalRec) : Nat → Nat → EvalState → Option (Nat × EvalState)
  | 0, a, s => some (a, s)
  | Nat.succ n, a, s => do
      let c ← s.needs[a]?
      let .expression src caller _ := c.suspension | none
      let (.ok (some next), t) := (EvalBody.transparentRetainedCell? rec src caller).runState s | none
      residual? rec n next t

theorem settles_of_no_residual (rec : EvalRec) : ∀ n a s, residual? rec n a s = none → Settles rec n a s
  | 0, _, _, h => by cases h
  | Nat.succ n, a, s, h => by
      cases hc : s.needs[a]? with
      | none => exact .absent hc
      | some c =>
        cases hs : c.suspension with
        | expression src caller values =>
          rcases hr : (EvalBody.transparentRetainedCell? rec src caller).runState s with ⟨o, t⟩
          cases o with
          | error e => exact .ends hc hs hr (fun _ he => nomatch he)
          | ok v =>
            cases v with
            | none => exact .ends hc hs hr (fun _ he => nomatch he)
            | some next =>
              exact .hop hc hs hr (settles_of_no_residual rec n next t (by simpa [residual?, hc, hs, hr] using h))
        | collector | ready | applied => exact .stops hc (fun _ _ _ he => by rw [hs] at he; cases he)

/-- At an exhausted bound the extra fuel runs precisely from the first uninspected address, in the state left by
    the last hop. In particular at extra fuel zero the answer is a miss in that state. -/
theorem run_at_residual (rec : EvalRec) : ∀ n a s b t, residual? rec n a s = some (b, t) → ∀ k,
    (EvalBody.retainedCellSlice? rec (n + k) a).runState s = (EvalBody.retainedCellSlice? rec k b).runState t
  | 0, _, _, _, _, h, k => by cases h; rw [Nat.zero_add]
  | Nat.succ n, a, s, b, t, h, k => by
      cases hc : s.needs[a]? with
      | none => simp [residual?, hc] at h
      | some c =>
        cases hs : c.suspension with
        | collector | ready | applied => simp [residual?, hc, hs] at h
        | expression src caller values =>
          rcases hr : (EvalBody.transparentRetainedCell? rec src caller).runState s with ⟨o, u⟩
          cases o with
          | error e => simp [residual?, hc, hs, hr] at h
          | ok v =>
            cases v with
            | none => simp [residual?, hc, hs, hr] at h
            | some next =>
              rw [Nat.succ_add, EvalBody.retainedCellSlice?, get_bind_run, hc]
              simp only [hs, EvalM.bind_runState, hr]
              exact run_at_residual rec n next u b t (by simpa [residual?, hc, hs, hr] using h) k

/-- A hit or an error at the original bound proves settlement on every heap, including at a reachable binder. -/
theorem settles_of_nonmiss (rec : EvalRec) (n a : Nat) (s : EvalState)
    (h : ((EvalBody.retainedCellSlice? rec n a).runState s).1 ≠ .ok none) : Settles rec n a s := by
  cases hr : residual? rec n a s with
  | none => exact settles_of_no_residual rec n a s hr
  | some p =>
    obtain ⟨b, t⟩ := p
    exact False.elim (h (congrArg Prod.fst (run_at_residual rec n a s b t hr 0)))

private theorem afterProbe_exits (rec : EvalRec) (b : Builtin) (m : SequenceBuiltinMetadata) (ctx : EvalCtx)
    (env : ValEnv) (ci : CallableCallItem) (rest : List CallableCallItem) (slice suffix) :
    OkPost (HeapInsertionBinderExits.afterProbe rec b m ctx env ci rest) (· ≠ .retainedSlice slice suffix) := by
  unfold HeapInsertionBinderExits.afterProbe
  refine okPost_bind_any fun item => ?_
  cases item.value? with
  | none => cases sequenceBuiltinValueDemandError? item <;> exact okPost_error_bind _
  | some value =>
    simp only [EvalM.pure_bind]
    split
    · split
      · exact okPost_pure (fun h => nomatch h)
      · exact okPost_error_bind _
    · split
      · exact okPost_bind_any (fun _ => okPost_pure (fun h => nomatch h))
      · exact okPost_bind_any (fun _ => okPost_bind_any (fun _ => okPost_bind_any (fun _ =>
          okPost_pure (fun h => nomatch h))))

/-- Every production binder that actually returns a retained slice settled its probe in the entry heap bound.
    This covers the retained-slice exit at arbitrary public entries, independently of any heap invariant or
    replay. The successful walk and the extra-fuel walk therefore have identical exit states as well as slices. -/
theorem retained_exit_settles (b : Builtin) (m : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) (s t : EvalState) (slice suffix)
    (run : (evalUnbounded (.bindSequenceBuiltinArguments b m args ctx env)).runState s =
      (.ok (.retainedSlice slice suffix), t)) :
    HeapInsertionBinderExits.ProbeSettles evalUnbounded b args s := by
  let c := EvalCall.bindSequenceBuiltinArguments b m args ctx env
  have completes : ProductionCompletes (evalUnbounded c) s := by
    unfold ProductionCompletes
    change ((evalUnbounded (.bindSequenceBuiltinArguments b m args ctx env)).runState s).1 ≠ _
    rw [run]
    nofun
  have body := (production_unfolds c s completes).trans run
  change (EvalBody.bindSequenceBuiltinArguments evalUnbounded b m args ctx env).runState s = _ at body
  intro ci rest a hi hb ha
  by_cases harity : rest.length = m.suffixArgs.length
  · rw [HeapInsertionBinderExits.body_eq _ _ _ _ _ _ _ _ hi harity,
      HeapInsertionBinderExits.probeOf, hb, ha] at body
    simp only [↓reduceIte] at body
    rw [EvalM.bind_runState] at body
    rcases hr : (EvalBody.retainedSliceAt? evalUnbounded a).runState s with ⟨o, u⟩
    rw [hr] at body
    cases o with
    | error e => cases body
    | ok found =>
      cases found with
      | none => exact False.elim (afterProbe_exits _ b m ctx env ci rest slice suffix u _ t body rfl)
      | some found =>
        refine ⟨_, Nat.le_refl _, settles_of_nonmiss evalUnbounded s.needs.size a s ?_⟩
        have h := congrArg Prod.fst hr
        change ((EvalBody.retainedCellSlice? evalUnbounded s.needs.size a).runState s).1 = .ok (some found) at h
        rw [h]
        nofun
  · rw [HeapInsertionBinderExits.body_arity _ _ _ _ _ _ (by rw [hi]; simp; omega)] at body
    cases body

/-- Exact remaining obligation for an exhausted original walk, for each insertion length and the full state. -/
theorem fuelStable_at_residual {rec : EvalRec} {a b k : Nat} {s t : EvalState}
    (h : residual? rec s.needs.size a s = some (b, t)) :
    FuelStable rec k a s ↔ (EvalBody.retainedCellSlice? rec k b).runState t = (.ok none, t) := by
  unfold FuelStable
  rw [run_at_residual rec _ _ _ _ _ h k, show (EvalBody.retainedCellSlice? rec s.needs.size a).runState s =
    (.ok none, t) from run_at_residual rec _ _ _ _ _ h 0]

/-- A distinguishing trace has exactly the entry heap's number of initial reference hops. Its remaining `k`
    inspections must then hit a collector, fail, or leave a different state. This criterion applies at every
    entry, including ones whose allocation history is unknown. -/
theorem distinguishes_iff (rec : EvalRec) (k a : Nat) (s : EvalState) :
    ¬ FuelStable rec k a s ↔ ∃ b t, residual? rec s.needs.size a s = some (b, t) ∧
      (EvalBody.retainedCellSlice? rec k b).runState t ≠ (.ok none, t) := by
  constructor
  · intro differs
    cases h : residual? rec s.needs.size a s with
    | none => exact False.elim (differs (fuelStable_of_settles (settles_of_no_residual rec _ _ _ h) (Nat.le_refl _) k))
    | some p =>
      obtain ⟨b, t⟩ := p
      exact ⟨b, t, rfl, fun same => differs ((fuelStable_at_residual h).2 same)⟩
  · rintro ⟨b, t, h, differs⟩ stable
    exact differs ((fuelStable_at_residual h).1 stable)

/-- If the exhausted walk enters a set of references whose hops stay in that set and leave the full state
    untouched, every longer walk returns the same miss in the same state. The original prefix may have effects. -/
theorem fuelStable_of_closed_misses {rec : EvalRec} {a b : Nat} {s t : EvalState} (C : Nat → Prop)
    (h : residual? rec s.needs.size a s = some (b, t)) (hb : C b)
    (closed : ∀ x, C x → ∃ c src caller values next, t.needs[x]? = some c ∧
      c.suspension = .expression src caller values ∧
      (EvalBody.transparentRetainedCell? rec src caller).runState t = (.ok (some next), t) ∧ C next)
    (k : Nat) : FuelStable rec k a s := by
  apply (fuelStable_at_residual h).2
  clear h
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    obtain ⟨c, src, caller, values, next, hc, hs, hr, hn⟩ := closed b hb
    rw [EvalBody.retainedCellSlice?, get_bind_run, hc]
    simp only [hs, EvalM.bind_runState, hr]
    exact ih hn

/-- E-26 breakpoint at a binder whose collection probe used every inspection without reaching a terminal. -/
def exhaustedBinder : EvaluatorDialogue.Stop
  | .bindSequenceBuiltinArguments b metadata args _ _, s =>
      match collectSequenceCallableCallItems args with
      | ci :: rest => rest.length == metadata.suffixArgs.length && b.readsRetainedCollector &&
          ci.need?.any (fun a => (residual? evalUnbounded s.needs.size a s).isSome)
      | [] => false
  | _, _ => false

private theorem all_quiet {stop : EvaluatorDialogue.Stop} : ∀ es : List EvaluatorDialogue.Entry,
    (EvaluatorDialogue.firstStop stop es).isSome = false → ∀ e ∈ es, stop e.call e.state = false
  | [], _, _, he => by cases he
  | e :: es, h, x, hx => by
    cases hs : stop e.call e.state with
    | true => simp [EvaluatorDialogue.firstStop, hs] at h
    | false =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · exact all_quiet es (by simpa [EvaluatorDialogue.firstStop, hs] using h) x hx

/-- The probe premise at an actual entry. A binder checks arity before probing. -/
def EntrySettles (entry : EvaluatorDialogue.Entry) : Prop :=
  ∀ b metadata args ctx env, entry.call = .bindSequenceBuiltinArguments b metadata args ctx env →
    (collectSequenceCallableCallItems args).length = 1 + metadata.suffixArgs.length →
    HeapInsertionBinderExits.ProbeSettles evalUnbounded b args entry.state

private theorem entrySettles_of_quiet {entry : EvaluatorDialogue.Entry}
    (quiet : exhaustedBinder entry.call entry.state = false) : EntrySettles entry := by
  intro b metadata args ctx env hc arity
  intro ci rest a hi hb ha
  rw [hc] at quiet
  have hlen : rest.length = metadata.suffixArgs.length := by simpa [hi, Nat.add_comm] using arity
  simp [exhaustedBinder, hi, hlen, hb, ha] at quiet
  exact ⟨_, Nat.le_refl _, settles_of_no_residual _ _ _ _ quiet⟩

section FuelHistory

open EvaluatorCore EvaluatorDialogue BreakpointReplay Lean.Order

private theorem quiet_at_completion {stop : Stop} {n : Nat} {c : EvalCall} {s : EvalState}
    (h : ((openBreakAt stop n c).runState s).1.isIncomplete = false) :
    ∀ e ∈ (history (fun _ _ => false) n c s).entries, stop e.call e.state = false := by
  have eq := congrArg Prod.snd (openBreakAt_ordered_prefix stop n c s)
  cases st : firstStop stop (history (fun _ _ => false) n c s).entries with
  | none => exact all_quiet _ (by rw [st]; rfl)
  | some es => simp only [st] at eq; rw [eq] at h; cases h

private theorem replay_mono (stop : Stop) : ∀ n, openBreakAt stop n ⊑ openBreakAt stop (n + 1)
  | 0 => fun _ => EvalM.incomplete_approx _
  | Nat.succ n => by
    intro c s
    cases hs : stop c s with
    | true => exact .inl (openBreakAt_entry _ _ _ _ hs)
    | false =>
      have h := normalize_mono (evalStep_monotone _ _ (replay_mono stop n) c) s
      simpa only [EvalM.IsIncompleteAt, openBreakAt_runState_of_quiet stop _ _ _ hs] using h

/-- A completed observation excludes its stop condition at every ordinary evaluator fuel.
    At lower fuel, an incomplete child can shorten the history. A completed child has the same
    full answer and state, including when its caller handles an ordinary error. -/
theorem allFuel_quiet (stop : Stop) (d : Nat) (c : EvalCall) (s : EvalState)
    (completed : ((openBreakAt stop d c).runState s).1.isIncomplete = false) :
    ∀ n, ∀ e ∈ (history (fun _ _ => false) n c s).entries, stop e.call e.state = false := by
  intro n
  rcases Nat.le_total d n with le | le
  · apply quiet_at_completion
    induction le with
    | refl => exact completed
    | step _ ih =>
      rcases replay_mono stop _ c s with inc | eq
      · unfold EvalM.IsIncompleteAt at inc
        rw [inc] at ih
        cases ih
      · exact eq ▸ ih
  · intro e he
    obtain ⟨fuel, hm⟩ := history_entry_of_le le c s e he
    exact quiet_at_completion completed { e with fuel := fuel } hm

/-- One completed inspection of a request certifies every arity-correct probing entry
    of that request over the entire family of ordinary evaluator histories. -/
theorem entrySettles_allFuel {d : Nat} {c : EvalCall} {s : EvalState}
    (h : ((openBreakAt exhaustedBinder d c).runState s).1.isIncomplete = false) :
    ∀ n, ∀ e ∈ (history (fun _ _ => false) n c s).entries, EntrySettles e :=
  fun n e he => entrySettles_of_quiet (allFuel_quiet _ _ _ _ h n e he)

/-- info: 'KatLang.HeapInsertionProbeSettles.entrySettles_allFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entrySettles_allFuel

end FuelHistory

/-- One completed public replay certifies every arity-correct binder at every evaluator fuel,
    including binders reached inside an argument or after a request outside the birth proof.
    Each probe settles within its own entry heap size. The public wrapper may finish with
    an ordinary error. -/
theorem public_entry_settles_allFuel (program : Expr) (rows : RootRowInputs) (d : Nat)
    (replay : ((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt exhaustedBinder d) program rows).runState
      EvalState.empty).1.isIncomplete = false) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ n, ∀ e ∈ (EvaluatorDialogue.history (fun _ _ => false) n root EvalState.empty).entries, EntrySettles e := by
  rcases public_entry_minted program rows MintWorld.empty with ⟨err, he⟩ | ⟨root, k, _, _, he⟩
  · exact .inl ⟨err, fun rec => he rec _⟩
  refine .inr ⟨root, k, fun rec => he rec _, entrySettles_allFuel (d := d) ?_⟩
  rw [he, EvalM.bind_runState] at replay
  rcases hr : (BreakpointReplay.openBreakAt exhaustedBinder d root).runState EvalState.empty with ⟨out, t⟩
  rw [hr] at replay
  change out.isIncomplete = false
  apply Bool.eq_false_iff.mpr
  intro hi
  rw [Except.isIncomplete_eq_true hi] at replay
  cases replay

/-- Settlement at the fuel used for the public replay. -/
theorem public_entry_settles (program : Expr) (rows : RootRowInputs) (n : Nat)
    (replay : ((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt exhaustedBinder n) program rows).runState
      EvalState.empty).1.isIncomplete = false) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ e ∈ (EvaluatorDialogue.history (fun _ _ => false) n root EvalState.empty).entries, EntrySettles e := by
  rcases public_entry_settles_allFuel program rows n replay with early | ⟨root, k, run, entries⟩
  · exact .inl early
  · exact .inr ⟨root, k, run, entries n⟩

end KatLang.HeapInsertionProbeSettles
