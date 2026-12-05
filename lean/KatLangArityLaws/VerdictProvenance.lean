import KatLangArityLaws.HeapAddressValidity
import KatLangArityLaws.EvaluatorMemoLinks
import KatLangArityLaws.LazyStepVerdicts
import KatLangArityLaws.DotFunnel
import KatLangArityLaws.RecursiveMapWholeRead

open KatLang KatLang.NeedControl.Allocation KatLang.HeapAddressValidity KatLang.EvaluatorCore

/-!
# The verdict invariant: E-5's whole-evaluator pass, with lazy-list verdict cells (ledger E-24 (viii))

THIS IS A COPY of the FG-H1-FU-01 address-invariant pass (`AddressInvariant*.lean`, ledger E-5), its names
moved to the namespace `KatLang.VerdictProvenance` and its tactic names to the `vt_` prefix (`vt_tac`, `vt_leaf`,
`vmono_atom`, `vsplit_ands`, …), STRENGTHENED in four places; each module's header lists the supporting lemmas it adds.
The proof uses E-5's evaluator bodies and omits its unused whole-cell writer, its size-order bridge,
the diagonal candidate lemma and the production corollaries for other subsystems.

1. **THE HEAP ORDER.** A triple ends in a heap that EXTENDS its entry heap (`HeapExt`: every cell is still present
   at its address with the same suspension, `CallPlan.HeapKeeps SuspKept`), where E-5's ends in a heap no smaller.
   Every production write keeps it: a push appends and every cell write keeps the suspension of the cell it
   rewrites. `HMono` / `PMono` and every `.mono` lemma use this order; the address bounds read `HeapExt.le`.
2. **PROVENANCE.** `RV h r` also requires every pending-list VERDICT address `r` carries, at any depth of sequence and
   list values (`VerdictMention`), to be a WELL-FORMED VERDICT CELL of `h` (`WFVerdict`), and `CandV` requires the
   same of every bound candidate. `WFVerdict` is the producer census of `LazyStepVerdictsGuards` as a heap predicate:
   a `keptBuiltin` application in the KNOWN form (`filterItems`), a `keptBuiltin` application in the PENDING form
   whose marker is the source candidate's own well-formed verdict cell (`filterCandidates`), or a `takenBuiltin`
   application whose own cell is the source candidate's well-formed verdict cell (`takeCandidates`). The three
   stage contracts prove the form of each fresh verdict cell (`VerdictProvenanceSpecs`); `mapCandidates` keeps its
   source verdicts. Every other contract is E-5's, re-checked by the copied procedure.
3. **THE VERDICT MEMO.** `CellV` also requires a VERDICT SUSPENSION's completed successful VALUE to be a Boolean at
   count one (`CellV.memo`, `VerdictValue`). `MemoOrigin` also records an entry state in which the same address held the suspended
   application, the successful builtin run from its marked state, and the extension from the builtin's exit heap
   to the current heap. `demandStep_spec` constructs this witness at the VALUE write.
4. **TWO RESULT CONTRACTS.** `CallPost` of `applyBuiltinCounted b` and of `evalSuppliedCallCounted` with callee
   `.builtin b` also state that a verdict step's result is a Boolean at count one (THE VERDICT LAW,
   `LazyStepVerdicts.kept_verdict` / `taken_verdict`, for every recursive answer); the route's dispatch contract
   carries it to the write point (`RouteSpec.dispatch`). For memo provenance, `RecSound.dispatch` identifies the
   recursive dispatch's successful run with production's run at the same state. `completedPart_sound` obtains this
   from the fuel-to-production theorem, and the omitted fuel runs cannot return a success.

`production_sound_all` (`VerdictProvenanceProduction`) is the whole-evaluator statement: every production operation,
from every state satisfying `Inv` and every call satisfying `CallPre`, ends in an `Inv` state extending its entry
heap, and a success satisfies `CallPost`. `LazyVerdictReachable` reads it off the states reachable from
`EvalState.empty` and the public run. E-5 itself is unchanged; this layer is a second, stronger instance of its
procedure, kept in step with it by hand.

The rest of E-5's account holds as written there: every address is a NEED-HEAP address; out of domain are
`PlanRoute`, CALLABLE outcomes, every `Algorithm` / `ScopeCtx` / `Expr` / `PropDef` / `Error`, lexical-activation
indices, binding contexts, declaration identities, cache keys and arity counts. No acyclicity, termination or
first-writer law is claimed, and the incomplete outcome is handled only through `Completes` / `completedPart` /
`production_incomplete_state`.
-/

/-- The validity lemmas of the `vt_tac` leaf solver (`vt_sbe`, a head-indexed backward prover). -/
register_label_attr vt_lemmas

/-- The forward lemmas of the `vt_tac` leaf solver (`vt_fwd`): each derives a fact from facts. -/
register_label_attr vt_fwd

/-- The registered operation contracts of `vt_tac`: `SoundI P (op …) Post` with every requirement
    an explicit premise; indexed by the head of `op`. -/
register_label_attr vt_spec

namespace KatLang.VerdictProvenance

open KatLang.CallPlan (HeapKeeps)

/-! ## Verdict cells and the heap order -/

/-- The two VERDICT STEPS: the `filter` verdict (`keptBuiltin`) and the `take` verdict (`takenBuiltin`). -/
def VerdictBuiltin (b : Builtin) : Prop := b = .keptBuiltin ∨ b = .takenBuiltin

/-- A callee that is one of the two verdict steps. -/
def VerdictCallee : Algorithm → Prop
  | .builtin b => VerdictBuiltin b
  | _ => False

/-- A VERDICT SUSPENSION: the deferred application of a verdict step, whatever its cells, context, values and
    name. -/
def VerdictSusp : NeedSuspension → Prop
  | .applied callee _ _ _ _ => VerdictCallee callee
  | _ => False

/-- A completed VERDICT: a Boolean at count one (`LazyStepVerdicts.Verdict`). -/
abbrev VerdictValue := LazyStepVerdicts.Verdict

theorem VerdictValue.bool (b : Bool) : VerdictValue (Result.bool b, 1) := LazyStepVerdicts.verdict_bool b

/-- `a` is a VERDICT CELL of `h`: the cell at `a` holds a verdict suspension. -/
def VerdictAt (h : Array NeedCell) (a : Nat) : Prop := ∃ c, h[a]? = some c ∧ VerdictSusp c.suspension

/-- The cell relation of the heap order: the suspension is kept. -/
def SuspKept (c c' : NeedCell) : Prop := c'.suspension = c.suspension

/-- **THE HEAP ORDER.** `h'` extends `h`: every cell of `h` is still present at its address in `h'`
    with the same suspension (`CallPlan.HeapKeeps SuspKept`). Every production write keeps it: a push
    appends, and every cell write keeps the suspension of the cell it rewrites. -/
def HeapExt (h h' : Array NeedCell) : Prop := HeapKeeps SuspKept h h'

theorem HeapExt.refl (h : Array NeedCell) : HeapExt h h := HeapKeeps.refl (R := SuspKept) (fun _ => rfl) h

theorem HeapExt.trans {h1 h2 h3 : Array NeedCell} (k1 : HeapExt h1 h2) (k2 : HeapExt h2 h3) :
    HeapExt h1 h3 :=
  HeapKeeps.trans (R := SuspKept) (fun {_ _ _} e1 e2 => Eq.trans e2 e1) k1 k2

theorem HeapExt.push (h : Array NeedCell) (c : NeedCell) : HeapExt h (h.push c) :=
  HeapKeeps.push (R := SuspKept) (fun _ => rfl) h c

theorem HeapExt.append (h l : Array NeedCell) : HeapExt h (h ++ l) := HeapKeeps.append (R := SuspKept) (fun _ => rfl) h l

/-- A write at `a` that keeps the suspension of the cell it rewrites. -/
theorem HeapExt.modify (h : Array NeedCell) (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ c, h[a]? = some c → (f c).suspension = c.suspension) : HeapExt h (h.modify a f) :=
  HeapKeeps.modify (R := SuspKept) (fun _ => rfl) h a f hf

theorem HeapExt.of_eq {h h' : Array NeedCell} (e : h' = h) : HeapExt h h' := e ▸ HeapExt.refl h

/-- The heap order does not shrink the heap. -/
theorem HeapExt.le {h h' : Array NeedCell} (k : HeapExt h h') : h.size ≤ h'.size := by
  rcases Nat.eq_zero_or_pos h.size with hz | hp
  · omega
  · have hl : h.size - 1 < h.size := by omega
    obtain ⟨c', hc', _⟩ := k (h.size - 1) h[h.size - 1] (Array.getElem?_eq_getElem hl)
    have := HeapKeeps.lt_of_get hc'
    omega

theorem VerdictAt.lt {h : Array NeedCell} {a : Nat} (v : VerdictAt h a) : a < h.size :=
  let ⟨_, hc, _⟩ := v
  HeapKeeps.lt_of_get hc

theorem VerdictAt.mono {h h' : Array NeedCell} (g : HeapExt h h') {a : Nat} (v : VerdictAt h a) :
    VerdictAt h' a :=
  let ⟨c, hc, hv⟩ := v
  let ⟨c', hc', e⟩ := g a c hc
  ⟨c', hc', e ▸ hv⟩

/-- The cell at `a` holds exactly `susp`. -/
def HoldsAt (h : Array NeedCell) (a : Nat) (susp : NeedSuspension) : Prop :=
  ∃ c, h[a]? = some c ∧ c.suspension = susp

theorem HoldsAt.mono {h h' : Array NeedCell} (g : HeapExt h h') {a : Nat} {susp : NeedSuspension}
    (v : HoldsAt h a susp) : HoldsAt h' a susp :=
  let ⟨c, hc, e⟩ := v
  let ⟨c', hc', e'⟩ := g a c hc
  ⟨c', hc', e'.trans e⟩

theorem HoldsAt.lt {h : Array NeedCell} {a : Nat} {susp : NeedSuspension} (v : HoldsAt h a susp) :
    a < h.size :=
  let ⟨_, hc, _⟩ := v
  HeapKeeps.lt_of_get hc

theorem VerdictAt.of_holds {h : Array NeedCell} {a : Nat} {susp : NeedSuspension} (v : HoldsAt h a susp)
    (hs : VerdictSusp susp) : VerdictAt h a :=
  let ⟨c, hc, e⟩ := v
  ⟨c, hc, e ▸ hs⟩

/-- **A WELL-FORMED VERDICT CELL** of `h`, in one of the three forms the stages allocate (the producer census of
    `LazyStepVerdictsGuards`, now a heap predicate):

    * `known` (`LazyList.filterItems`): a `keptBuiltin` application whose MARKER holds a Ready source index `i`,
      whose offset is the marker cell again, and whose source holds the Ready empty pending list;
    * `pendingKept` (`LazyList.filterCandidates`): a `keptBuiltin` application whose source holds a Ready pending list
      `cs`, whose offset holds a Ready index `i`, with `cs[i]? = some (item, marker)` — so the marker is the source
      candidate's own verdict cell — and that marker is again a well-formed verdict cell;
    * `taken` (`LazyList.takeCandidates`): a `takenBuiltin` application in the empty context whose limit holds a Ready
      positive count, whose source holds a Ready pending list `cs`, whose offset holds a Ready index `i`, with the verdict
      cell of `cs[i]?` its OWN cell — again a well-formed verdict cell. -/
inductive WFVerdict (h : Array NeedCell) : Nat → Prop
  | known {a : Nat} {predicate : Nat × Option Expr} {item marker source i : Nat} {caller : EvalCtx}
      {values : ValEnv} {name : String} :
      HoldsAt h a (.applied (.builtin .keptBuiltin)
        [predicate, (item, none), (marker, none), (source, none), (marker, none)] caller values name) →
      HoldsAt h marker (.ready (.atom (Int.ofNat i), 1)) →
      HoldsAt h source (.ready (.pendingList [], 1)) → WFVerdict h a
  | pendingKept {a : Nat} {predicate : Nat × Option Expr} {item marker source offset i : Nat}
      {cs : List (Nat × Nat)} {caller : EvalCtx} {values : ValEnv} {name : String} :
      HoldsAt h a (.applied (.builtin .keptBuiltin)
        [predicate, (item, none), (marker, none), (source, none), (offset, none)] caller values name) →
      HoldsAt h source (.ready (.pendingList cs, 1)) →
      HoldsAt h offset (.ready (.atom (Int.ofNat i), 1)) →
      cs[i]? = some (item, marker) → WFVerdict h marker → WFVerdict h a
  | taken {a limit own source offset i : Nat} {count : Int} {cs : List (Nat × Nat)} {item : Nat} :
      HoldsAt h a (.applied (.builtin .takenBuiltin)
        [(limit, none), (own, none), (source, none), (offset, none)] EvalCtx.empty [] "take") →
      HoldsAt h limit (.ready (.atom count, 1)) → 0 < count →
      HoldsAt h source (.ready (.pendingList cs, 1)) →
      HoldsAt h offset (.ready (.atom (Int.ofNat i), 1)) →
      cs[i]? = some (item, own) → WFVerdict h own → WFVerdict h a

theorem WFVerdict.mono {h h' : Array NeedCell} (g : HeapExt h h') {a : Nat} (v : WFVerdict h a) :
    WFVerdict h' a := by
  induction v with
  | known ha hm hs => exact .known (HoldsAt.mono g ha) (HoldsAt.mono g hm) (HoldsAt.mono g hs)
  | pendingKept ha hs ho hc _ ih => exact .pendingKept (HoldsAt.mono g ha) (HoldsAt.mono g hs) (HoldsAt.mono g ho) hc ih
  | taken ha hl hp hs ho hc _ ih =>
    exact .taken (HoldsAt.mono g ha) (HoldsAt.mono g hl) hp (HoldsAt.mono g hs) (HoldsAt.mono g ho) hc ih

/-- A well-formed verdict cell holds a verdict suspension. -/
theorem WFVerdict.verdictAt {h : Array NeedCell} {a : Nat} (v : WFVerdict h a) : VerdictAt h a := by
  cases v with
  | known ha _ _ => exact VerdictAt.of_holds ha (.inl rfl)
  | pendingKept ha _ _ _ _ => exact VerdictAt.of_holds ha (.inl rfl)
  | taken ha _ _ _ _ _ _ => exact VerdictAt.of_holds ha (.inr rfl)

theorem WFVerdict.lt {h : Array NeedCell} {a : Nat} (v : WFVerdict h a) : a < h.size := v.verdictAt.lt

/-! ## Addresses inside results -/

/-- `Mentions r a`: the result `r` carries the need address `a` (a call reference, an argument
    view, a deferred list item or a pending list's candidate cell, at any depth of sequence and
    list values). -/
inductive Mentions : Result → Nat → Prop
  | callRef (a : Nat) : Mentions (.callRef a) a
  | argView (a : Nat) : Mentions (.argView a) a
  | seq {xs : List Result} {x : Result} {a : Nat} : x ∈ xs → Mentions x a → Mentions (.sequenceValue xs) a
  | list {xs : List Result} {x : Result} {a : Nat} : x ∈ xs → Mentions x a → Mentions (.listValue xs) a
  -- Lazy collections (issue #204): a deferred list item carries its position cell, and a pending
  -- list the position cell and the verdict cell of every candidate.
  | deferred (a : Nat) : Mentions (.deferred a) a
  | pendingPosition {cs : List (Nat × Nat)} {c : Nat × Nat} : c ∈ cs → Mentions (.pendingList cs) c.1
  | pendingVerdict {cs : List (Nat × Nat)} {c : Nat × Nat} : c ∈ cs → Mentions (.pendingList cs) c.2

/-- `VerdictMention r a`: `a` is the VERDICT cell of a pending-list candidate inside `r`, at any depth of
    sequence and list values. -/
inductive VerdictMention : Result → Nat → Prop
  | seq {xs : List Result} {x : Result} {a : Nat} : x ∈ xs → VerdictMention x a →
      VerdictMention (.sequenceValue xs) a
  | list {xs : List Result} {x : Result} {a : Nat} : x ∈ xs → VerdictMention x a →
      VerdictMention (.listValue xs) a
  | pending {cs : List (Nat × Nat)} {c : Nat × Nat} : c ∈ cs → VerdictMention (.pendingList cs) c.2

/-- Every need address a result carries is inside `h`, and every pending-list verdict address it
    carries is a WELL-FORMED VERDICT CELL of `h`. -/
def RV (h : Array NeedCell) (r : Result) : Prop :=
  (∀ a, Mentions r a → a < h.size) ∧ (∀ a, VerdictMention r a → WFVerdict h a)

/-- A counted result: its value (the count is no address). -/
def CRV (h : Array NeedCell) (p : CountedResult) : Prop := RV h p.1

/-- A list of results. -/
def RLV (h : Array NeedCell) (xs : List Result) : Prop := ∀ x ∈ xs, RV h x

/-- A list of counted results. -/
def CRLV (h : Array NeedCell) (xs : List CountedResult) : Prop := ∀ x ∈ xs, CRV h x

/-- A value environment: every bound value (shadowed entries included). -/
def VEV (h : Array NeedCell) (env : ValEnv) : Prop := ∀ p ∈ env, RV h p.2

/-- An optional need address. -/
def OptAddr (h : Array NeedCell) (o : Option Nat) : Prop := ∀ a, o = some a → a < h.size

/-- A resolved builtin argument: its supplied cell. -/
def RAV (h : Array NeedCell) (arg : ResolvedArgumentAlgorithm) : Prop := OptAddr h arg.need?

def RALV (h : Array NeedCell) (args : List ResolvedArgumentAlgorithm) : Prop := ∀ x ∈ args, RAV h x

/-- A callee origin: a written callee's caller tier, a callee cell. -/
def OriginV (h : Array NeedCell) : CalleeOrigin → Prop
  | .written _ caller => ValidCtx h caller
  | .cell a => a < h.size
  | _ => True

/-- A collection-builtin call item: its supplied cell and its demanded value. -/
def ItemV (h : Array NeedCell) (item : CallableCallItem) : Prop :=
  OptAddr h item.need? ∧ ∀ v, item.value? = some v → RV h v

def ItemLV (h : Array NeedCell) (items : List CallableCallItem) : Prop := ∀ x ∈ items, ItemV h x

/-- A prepared control argument of a collection builtin. -/
def SuffixV (h : Array NeedCell) : PreparedSequenceBuiltinSuffixArg → Prop
  | .needAlgorithm a => a < h.size
  | .value r => RV h r
  | .deferred item => ItemV h item
  | _ => True

def SuffixLV (h : Array NeedCell) (xs : List PreparedSequenceBuiltinSuffixArg) : Prop :=
  ∀ x ∈ xs, SuffixV h x

/-- The candidates of a pending list (lazy collections, issue #204): the position cell of each inside
    the heap, and its verdict cell a WELL-FORMED VERDICT CELL of the heap. -/
def CandV (h : Array NeedCell) (cs : List (Nat × Nat)) : Prop := ∀ c ∈ cs, c.1 < h.size ∧ WFVerdict h c.2

/-- Bound collection-builtin arguments, alternative by alternative (ledger E-33): an ordinary binding's
    prepared items and controls (the fold's counted view is derived from the items,
    `PreparedSequenceBuiltinInput.iterationItems`, so it is valid with them: `BoundV.iteration`), an
    argument view's plan cell, a retained slice's cells and controls, and a pending list's candidate
    cells and controls. -/
def BoundV (h : Array NeedCell) : BoundSequenceBuiltinArguments → Prop
  | .ordinary input controls => RLV h input.items ∧ SuffixLV h controls
  | .argumentView a => a < h.size
  | .retainedSlice slice controls => ValidAddresses h slice ∧ SuffixLV h controls
  | .pendingCandidates candidates controls => CandV h candidates ∧ SuffixLV h controls

/-- A computed spread's supply contribution: Ready items' payloads, transported cells. -/
def SupplyV (h : Array NeedCell) : SpreadSupply → Prop
  | .items values => RLV h values
  | .cells cells => ValidSourced h cells

/-- A prepared algorithm output. -/
def PreparedV (h : Array NeedCell) (p : PreparedAlgorithmOutput) : Prop :=
  CRV h p.counted ∧ RLV h p.outputSlots

/-- An optional list of results (a `while` round's verdict). -/
def OptRLV (h : Array NeedCell) (o : Option (List Result)) : Prop :=
  ∀ xs, o = some xs → RLV h xs

/-! ## The heap invariant -/

/-- What a STORED suspension references, inside the heap. -/
def SuspV (h : Array NeedCell) : NeedSuspension → Prop
  | .expression _ caller values => ValidCtx h caller ∧ VEV h values
  | .collector slice => ValidAddresses h slice
  | .ready value => CRV h value
  | .applied _ cells caller values _ => ValidSourced h cells ∧ ValidCtx h caller ∧ VEV h values

/-- A completed VALUE outcome. -/
def StateV (h : Array NeedCell) : NeedState → Prop
  | .completed (.ok r) => CRV h r
  | _ => True

/-- A prepared plan supply. -/
def PlanV (h : Array NeedCell) : NeedPlanSupply → Prop
  | .prepared (.ok cells) => ValidSourced h cells
  | _ => True

/-- The step behind a successful VALUE memo. At the same address the original cell was
    suspended with this application. Running its builtin from the marked state returned the
    stored counted value. Later heap extensions preserve this witness. -/
def MemoOrigin (h : Array NeedCell) (a : Nat) (susp : NeedSuspension) (r : CountedResult) : Prop :=
  ∃ (before : EvalState) (old : NeedCell) (after : EvalState),
    before.needs[a]? = some old ∧ old.suspension = susp ∧ old.state = .suspended ∧
    (match susp with
     | .applied (.builtin b) cells ctx env _ =>
       (applyBuiltinCounted b (cells.map DotFunnel.sourcedArgument) ctx env).runState
         (RecursiveMapWholeRead.markEvaluating before a) = (.ok r, after)
     | _ => False) ∧ HeapExt after.needs h

theorem MemoOrigin.mono {h h' : Array NeedCell} (g : HeapExt h h') {a susp r}
    (v : MemoOrigin h a susp r) : MemoOrigin h' a susp r := by
  obtain ⟨s, c, t, hc, he, hs, run, ext⟩ := v
  exact ⟨s, c, t, hc, he, hs, run, ext.trans g⟩

/-- Every address a stored cell holds. Not constrained (out of domain): `callable` (no
    `Result`), `route` (no payload). -/
structure CellV (h : Array NeedCell) (a : Nat) (c : NeedCell) : Prop where
  susp : SuspV h c.suspension
  state : StateV h c.state
  plan : PlanV h c.plan
  callee : OptAddr h c.callee
  receiver : OptAddr h c.receiver
  /-- A completed verdict retains the Boolean, its count and the application that produced them. -/
  memo : VerdictSusp c.suspension → ∀ r, c.state = .completed (.ok r) →
    VerdictValue r ∧ MemoOrigin h a c.suspension r

/-- A saved parameter activation: its need tier and its values. -/
def ActV (h : Array NeedCell) (act : ParameterActivation) : Prop :=
  ValidNeedEnv h act.needs ∧ VEV h act.values

/-- **THE WHOLE-EVALUATOR INVARIANT.** Each clause is required by a write point:
    * `collectors` — collector allocation (`allocateNeed`, the binder's collecting source);
    * `cells` — every push (`allocateNeed`, every Ready site), `NeedDemand.step` (`.completed`),
      `NeedPlan.prepare` (`setSupply`), `calleeCell` (`setCallee`), `NeedLink.receiverCell`
      (`setReceiver`), and the field-preserving writers (`NeedProjection.step`, `routeOf`);
    * `activations` — `recordParameterActivation` (and `wireSelectedBranchBody` through it);
    * `cache` — property-cache publication (`evalZeroArgPropertyAccessCounted`);
    * `aliasCells` — `aliasBindingCellRecorded`. -/
structure Inv (s : EvalState) : Prop where
  collectors : ValidCollectorHeap s.needs
  cells : ∀ (a : Nat) (c : NeedCell), s.needs[a]? = some c → CellV s.needs a c
  activations : ∀ (i : Nat) (act : ParameterActivation), s.lexicalActivations[i]? = some act →
    ActV s.needs act
  cache : ∀ p ∈ s.zeroArgPropertyCache, CRV s.needs p.2
  aliasCells : ∀ p ∈ s.aliasCells, p.2 < s.needs.size

/-! ## Monotonicity -/

/-- A heap predicate preserved by the heap order. -/
def HMono (P : Array NeedCell → Prop) : Prop := ∀ (h h' : Array NeedCell), HeapExt h h' → P h → P h'

/-- A result predicate preserved by the heap order. -/
def PMono {α : Type} (Q : α → Array NeedCell → Prop) : Prop := ∀ x, HMono (Q x)

section Mono
variable {h h' : Array NeedCell} (g : HeapExt h h')
include g

theorem RV.mono {r : Result} (v : RV h r) : RV h' r :=
  ⟨fun a m => Nat.lt_of_lt_of_le (v.1 a m) g.le, fun a m => WFVerdict.mono g (v.2 a m)⟩
theorem CRV.mono {r : CountedResult} (v : CRV h r) : CRV h' r := RV.mono g v
theorem RLV.mono {xs : List Result} (v : RLV h xs) : RLV h' xs := fun x m => RV.mono g (v x m)
theorem CRLV.mono {xs : List CountedResult} (v : CRLV h xs) : CRLV h' xs := fun x m => CRV.mono g (v x m)
theorem VEV.mono {env : ValEnv} (v : VEV h env) : VEV h' env := fun p m => RV.mono g (v p m)
theorem OptAddr.mono {o : Option Nat} (v : OptAddr h o) : OptAddr h' o :=
  fun a e => Nat.lt_of_lt_of_le (v a e) g.le
theorem RAV.mono {x : ResolvedArgumentAlgorithm} (v : RAV h x) : RAV h' x := OptAddr.mono g v
theorem RALV.mono {xs : List ResolvedArgumentAlgorithm} (v : RALV h xs) : RALV h' xs :=
  fun x m => RAV.mono g (v x m)
theorem OriginV.mono {o : CalleeOrigin} (v : OriginV h o) : OriginV h' o := by
  cases o with
  | written _ c => exact ValidCtx.mono g.le v
  | cell a => exact Nat.lt_of_lt_of_le v g.le
  | none => trivial
  | bound _ _ => trivial
theorem ItemV.mono {x : CallableCallItem} (v : ItemV h x) : ItemV h' x :=
  ⟨OptAddr.mono g v.1, fun r e => RV.mono g (v.2 r e)⟩
theorem ItemLV.mono {xs : List CallableCallItem} (v : ItemLV h xs) : ItemLV h' xs :=
  fun x m => ItemV.mono g (v x m)
theorem SuffixV.mono {x : PreparedSequenceBuiltinSuffixArg} (v : SuffixV h x) : SuffixV h' x := by
  cases x with
  | needAlgorithm a => exact Nat.lt_of_lt_of_le v g.le
  | value r => exact RV.mono g v
  | deferred item => exact ItemV.mono g v
  | algorithm _ => trivial
  | wholeNumber _ => trivial
theorem SuffixLV.mono {xs : List PreparedSequenceBuiltinSuffixArg} (v : SuffixLV h xs) : SuffixLV h' xs :=
  fun x m => SuffixV.mono g (v x m)
theorem CandV.mono {cs : List (Nat × Nat)} (v : CandV h cs) : CandV h' cs :=
  fun c m => ⟨Nat.lt_of_lt_of_le (v c m).1 g.le, WFVerdict.mono g (v c m).2⟩
theorem BoundV.mono {b : BoundSequenceBuiltinArguments} (v : BoundV h b) : BoundV h' b := by
  cases b with
  | ordinary _ _ => exact ⟨RLV.mono g v.1, SuffixLV.mono g v.2⟩
  | argumentView _ => exact Nat.lt_of_lt_of_le v g.le
  | retainedSlice _ _ => exact ⟨ValidAddresses.mono g.le v.1, SuffixLV.mono g v.2⟩
  | pendingCandidates _ _ => exact ⟨CandV.mono g v.1, SuffixLV.mono g v.2⟩
theorem SupplyV.mono {x : SpreadSupply} (v : SupplyV h x) : SupplyV h' x := by
  cases x with
  | items _ => exact RLV.mono g v
  | cells _ => exact ValidSourced.mono g.le v
theorem PreparedV.mono {p : PreparedAlgorithmOutput} (v : PreparedV h p) : PreparedV h' p :=
  ⟨CRV.mono g v.1, RLV.mono g v.2⟩
theorem OptRLV.mono {o : Option (List Result)} (v : OptRLV h o) : OptRLV h' o :=
  fun xs e => RLV.mono g (v xs e)
theorem SuspV.mono {s : NeedSuspension} (v : SuspV h s) : SuspV h' s := by
  cases s with
  | expression _ c vals => exact ⟨ValidCtx.mono g.le v.1, VEV.mono g v.2⟩
  | collector _ => exact ValidAddresses.mono g.le v
  | ready _ => exact CRV.mono g v
  | applied _ cells c vals _ =>
    exact ⟨ValidSourced.mono g.le v.1, ValidCtx.mono g.le v.2.1, VEV.mono g v.2.2⟩
theorem StateV.mono {s : NeedState} (v : StateV h s) : StateV h' s := by
  cases s with
  | completed o => cases o with
    | ok r => exact CRV.mono g v
    | error _ => trivial
  | suspended => trivial
  | evaluating => trivial
theorem PlanV.mono {s : NeedPlanSupply} (v : PlanV h s) : PlanV h' s := by
  cases s with
  | prepared o => cases o with
    | ok cs => exact ValidSourced.mono g.le v
    | error _ => trivial
  | unprepared => trivial
  | preparing => trivial
theorem CellV.mono {a : Nat} {c : NeedCell} (v : CellV h a c) : CellV h' a c :=
  ⟨SuspV.mono g v.susp, StateV.mono g v.state, PlanV.mono g v.plan, OptAddr.mono g v.callee,
   OptAddr.mono g v.receiver, fun hv r hs => ⟨(v.memo hv r hs).1, (v.memo hv r hs).2.mono g⟩⟩
theorem ActV.mono {act : ParameterActivation} (v : ActV h act) : ActV h' act :=
  ⟨ValidNeedEnv.mono g.le v.1, VEV.mono g v.2⟩
end Mono

/-! ## Structure of result validity -/

section Structure
variable {h : Array NeedCell}

theorem RV.atom (n : Int) : RV h (.atom n) := ⟨fun _ m => by (cases m), fun _ m => by (cases m)⟩
theorem RV.str (s : String) : RV h (.str s) := ⟨fun _ m => by (cases m), fun _ m => by (cases m)⟩
theorem RV.bool (b : Bool) : RV h (.bool b) := ⟨fun _ m => by (cases m), fun _ m => by (cases m)⟩

theorem RV.seq_iff {xs : List Result} : RV h (.sequenceValue xs) ↔ RLV h xs := by
  constructor
  · intro v x mx
    exact ⟨fun a ma => v.1 a (.seq mx ma), fun a ma => v.2 a (.seq mx ma)⟩
  · intro v
    refine ⟨fun a m => ?_, fun a m => ?_⟩
    · cases m with
      | seq mx ma => exact (v _ mx).1 a ma
    · cases m with
      | seq mx ma => exact (v _ mx).2 a ma

theorem RV.list_iff {xs : List Result} : RV h (.listValue xs) ↔ RLV h xs := by
  constructor
  · intro v x mx
    exact ⟨fun a ma => v.1 a (.list mx ma), fun a ma => v.2 a (.list mx ma)⟩
  · intro v
    refine ⟨fun a m => ?_, fun a m => ?_⟩
    · cases m with
      | list mx ma => exact (v _ mx).1 a ma
    · cases m with
      | list mx ma => exact (v _ mx).2 a ma

theorem RV.callRef_iff {a : Nat} : RV h (.callRef a) ↔ a < h.size :=
  ⟨fun v => v.1 a (.callRef a), fun v => ⟨fun b m => by (cases m; exact v), fun _ m => by (cases m)⟩⟩

theorem RV.argView_iff {a : Nat} : RV h (.argView a) ↔ a < h.size :=
  ⟨fun v => v.1 a (.argView a), fun v => ⟨fun b m => by (cases m; exact v), fun _ m => by (cases m)⟩⟩

theorem RV.deferred_iff {a : Nat} : RV h (.deferred a) ↔ a < h.size :=
  ⟨fun v => v.1 a (.deferred a), fun v => ⟨fun b m => by (cases m; exact v), fun _ m => by (cases m)⟩⟩

/-- A pending list is valid exactly when the position cell of every candidate is inside the heap
    and its verdict cell is a VERDICT CELL of the heap. -/
theorem RV.pendingList_iff {cs : List (Nat × Nat)} :
    RV h (.pendingList cs) ↔ ∀ c ∈ cs, c.1 < h.size ∧ WFVerdict h c.2 := by
  constructor
  · intro v c mc; exact ⟨v.1 _ (.pendingPosition mc), v.2 _ (.pending mc)⟩
  · intro v
    refine ⟨fun a m => ?_, fun a m => ?_⟩
    · cases m with
      | pendingPosition mc => exact (v _ mc).1
      | pendingVerdict mc => exact (v _ mc).2.lt
    · cases m with
      | pending mc => exact (v _ mc).2

theorem RV.deferred {a : Nat} (v : a < h.size) : RV h (.deferred a) := RV.deferred_iff.2 v
theorem RV.pendingList {cs : List (Nat × Nat)} (v : ∀ c ∈ cs, c.1 < h.size ∧ WFVerdict h c.2) :
    RV h (.pendingList cs) := RV.pendingList_iff.2 v

theorem RV.seq {xs : List Result} (v : RLV h xs) : RV h (.sequenceValue xs) := RV.seq_iff.2 v
theorem RV.list {xs : List Result} (v : RLV h xs) : RV h (.listValue xs) := RV.list_iff.2 v
theorem RV.callRef {a : Nat} (v : a < h.size) : RV h (.callRef a) := RV.callRef_iff.2 v
theorem RV.argView {a : Nat} (v : a < h.size) : RV h (.argView a) := RV.argView_iff.2 v

theorem RLV.nil : RLV h [] := fun _ m => by cases m
theorem RLV.cons {x : Result} {xs : List Result} (v : RV h x) (vs : RLV h xs) : RLV h (x :: xs) := by
  intro y m
  rcases List.mem_cons.mp m with rfl | m
  · exact v
  · exact vs y m
theorem RLV.head {x : Result} {xs : List Result} (v : RLV h (x :: xs)) : RV h x := v x List.mem_cons_self
theorem RLV.tail {x : Result} {xs : List Result} (v : RLV h (x :: xs)) : RLV h xs :=
  fun y m => v y (List.mem_cons_of_mem _ m)
theorem RLV.append {xs ys : List Result} (v1 : RLV h xs) (v2 : RLV h ys) : RLV h (xs ++ ys) := by
  intro y m
  rcases List.mem_append.mp m with m | m
  · exact v1 y m
  · exact v2 y m
theorem RLV.sub {xs ys : List Result} (v : RLV h xs) (hs : ∀ y ∈ ys, y ∈ xs) : RLV h ys :=
  fun y m => v y (hs y m)
theorem RLV.reverse {xs : List Result} (v : RLV h xs) : RLV h xs.reverse :=
  v.sub (fun _ m => List.mem_reverse.mp m)
theorem RLV.take {xs : List Result} (v : RLV h xs) (n : Nat) : RLV h (xs.take n) :=
  v.sub (fun _ m => List.mem_of_mem_take m)
theorem RLV.drop {xs : List Result} (v : RLV h xs) (n : Nat) : RLV h (xs.drop n) :=
  v.sub (fun _ m => List.mem_of_mem_drop m)
theorem RLV.singleton {x : Result} (v : RV h x) : RLV h [x] := RLV.cons v RLV.nil
theorem RLV.getElem? {xs : List Result} (v : RLV h xs) {i : Nat} {x : Result} (e : xs[i]? = some x) :
    RV h x := v x (List.mem_of_getElem? e)
theorem RLV.head? {xs : List Result} (v : RLV h xs) {x : Result} (e : xs.head? = some x) : RV h x :=
  v x (List.mem_of_mem_head? e)
theorem RLV.getLast? {xs : List Result} (v : RLV h xs) {x : Result} (e : xs.getLast? = some x) : RV h x :=
  v x (List.mem_of_getLast? e)
theorem RLV.map_atom (ns : List Int) : RLV h (ns.map Result.atom) := by
  intro x m
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp m
  exact RV.atom n

theorem CRV.mk {r : Result} {n : Nat} (v : RV h r) : CRV h (r, n) := v
theorem CRLV.nil : CRLV h [] := fun _ m => by cases m
theorem CRLV.cons {x : CountedResult} {xs : List CountedResult} (v : CRV h x) (vs : CRLV h xs) :
    CRLV h (x :: xs) := by
  intro y m
  rcases List.mem_cons.mp m with rfl | m
  · exact v
  · exact vs y m
theorem CRLV.head {x : CountedResult} {xs : List CountedResult} (v : CRLV h (x :: xs)) : CRV h x :=
  v x List.mem_cons_self
theorem CRLV.tail {x : CountedResult} {xs : List CountedResult} (v : CRLV h (x :: xs)) : CRLV h xs :=
  fun y m => v y (List.mem_cons_of_mem _ m)
theorem CRLV.fst {xs : List CountedResult} (v : CRLV h xs) : RLV h (xs.map Prod.fst) := by
  intro x m
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m
  exact v p mp
theorem CRLV.ones {xs : List Result} (v : RLV h xs) : CRLV h (xs.map (fun x => (x, 1))) := by
  intro p m
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
  exact v x mx

theorem VEV.nil : VEV h [] := fun _ m => by cases m
theorem VEV.filter {env : ValEnv} (v : VEV h env) (f : Ident × Result → Bool) : VEV h (env.filter f) :=
  fun p m => v p (List.mem_filter.mp m).1
theorem VEV.shadow {env : ValEnv} (v : VEV h env) (names : List Ident) : VEV h (ValEnv.shadow env names) :=
  VEV.filter v _
theorem VEV.lookup {env : ValEnv} (v : VEV h env) {x : Ident} {r : Result}
    (e : lookupAssoc x env = some r) : RV h r := by
  obtain ⟨k, m⟩ := lookup_mem x env r e
  exact v (k, r) m

theorem OptAddr.nil : OptAddr h none := fun _ e => by cases e
theorem OptAddr.mk {a : Nat} (v : a < h.size) : OptAddr h (some a) := fun _ e => by cases e; exact v
theorem OptAddr.get {o : Option Nat} {a : Nat} (v : OptAddr h o) (e : o = some a) : a < h.size := v a e

theorem ValidAddresses.nil : ValidAddresses h [] := fun _ m => by cases m
theorem ValidAddresses.cons {a : Nat} {xs : List Nat} (v : a < h.size) (vs : ValidAddresses h xs) :
    ValidAddresses h (a :: xs) := by
  intro b m
  rcases List.mem_cons.mp m with rfl | m
  · exact v
  · exact vs b m
theorem ValidSourced.nil : ValidSourced h [] := fun _ m => by cases m
theorem ValidSourced.fst_iff {xs : List NeedSupply.Sourced} :
    ValidSourced h xs ↔ ValidAddresses h (xs.map Prod.fst) := by
  constructor
  · exact ValidSourced.addresses
  · intro v p m; exact v p.1 (List.mem_map_of_mem m)

end Structure

/-! ## The invariant at the empty state and its FG-H1 projection -/

theorem empty_inv : Inv EvalState.empty :=
  ⟨fun _ _ h => by simp [EvalState.empty] at h, fun _ _ h => by simp [EvalState.empty] at h,
   fun _ _ h => by simp [EvalState.empty] at h, fun _ m => by simp [EvalState.empty] at m,
   fun _ m => by simp [EvalState.empty] at m⟩

/-- `Inv` is stronger than FG-H1's `StateValid`. -/
theorem Inv.toStateValid {s : EvalState} (v : Inv s) : StateValid s := by
  refine ⟨v.collectors, ?_, fun i act e => (v.activations i act e).1⟩
  intro a cell hc source caller values hs
  have := (v.cells a cell hc).susp
  rw [hs] at this
  exact this.1

theorem lt_of_getElem? {h : Array NeedCell} {a : Nat} {c : NeedCell} (hc : h[a]? = some c) : a < h.size :=
  KatLang.CallPlan.HeapKeeps.lt_of_get hc

/-! ## The invariant-indexed run contract -/

/-- `SoundOver I pre m post`: FG-H1's `Sound` over an arbitrary state invariant `I`. -/
def SoundOver {α : Type} (I : EvalState → Prop) (pre : Array NeedCell → Prop) (m : EvalM α)
    (post : α → Array NeedCell → Prop) : Prop :=
  ∀ s, I s → pre s.needs →
    I (m.runState s).2 ∧ HeapExt s.needs (m.runState s).2.needs ∧
      ∀ x, (m.runState s).1 = .ok x → post x (m.runState s).2.needs

/-- **THE WORKING TRIPLE.** `SoundI P m Q`: for a monotone precondition `P`, `m` is sound over
    `Inv` (the monotonicity of `P` is what lets a continuation keep its facts across `m`). -/
def SoundI {α : Type} (P : Array NeedCell → Prop) (m : EvalM α) (Q : α → Array NeedCell → Prop) : Prop :=
  HMono P → SoundOver Inv P m Q

theorem SoundI.toSoundOver {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} (hm : SoundI P m Q) (hp : HMono P) : SoundOver Inv P m Q := hm hp

theorem HMono.and {P R : Array NeedCell → Prop} (hp : HMono P) (hr : HMono R) :
    HMono (fun h => P h ∧ R h) := fun _ _ g v => ⟨hp _ _ g v.1, hr _ _ g v.2⟩

theorem SoundI.bind {α β : Type} {P : Array NeedCell → Prop} {m : EvalM α} {f : α → EvalM β}
    {Q : α → Array NeedCell → Prop} {R : β → Array NeedCell → Prop}
    (hm : SoundI P m Q) (hq : PMono Q) (hf : ∀ a, SoundI (fun h => P h ∧ Q a h) (f a) R) :
    SoundI P (m >>= f) R := by
  intro hp s vs ps
  rw [EvalM.bind_runState]
  obtain ⟨vt, gt, rt⟩ := hm hp s vs ps
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at vt gt rt
    cases out with
    | error e => exact ⟨vt, gt, fun _ h => by cases h⟩
    | ok a =>
      obtain ⟨vu, gu, ru⟩ := hf a (HMono.and hp (hq a)) t vt ⟨hp _ _ gt ps, rt a rfl⟩
      exact ⟨vu, HeapExt.trans gt gu, ru⟩

theorem SoundI.pure {α : Type} {P : Array NeedCell → Prop} {Q : α → Array NeedCell → Prop}
    (x : α) (h : ∀ heap, P heap → Q x heap) : SoundI P (pure x : EvalM α) Q :=
  fun _ s vs ps => ⟨vs, HeapExt.refl _, fun y hy => by cases hy; exact h _ ps⟩

theorem SoundI.weaken {α : Type} {P P' : Array NeedCell → Prop} {m : EvalM α}
    {Q Q' : α → Array NeedCell → Prop} (hm : SoundI P m Q)
    (hpp : ∀ h, P' h → P h) (hP : HMono P) (hq : ∀ x h, Q x h → Q' x h) : SoundI P' m Q' :=
  fun _ s vs ps =>
    let ⟨v, g, r⟩ := hm hP s vs (hpp _ ps)
    ⟨v, g, fun x hx => hq _ _ (r x hx)⟩

/-- Weakening of the postcondition only (no monotonicity needed). -/
theorem SoundI.post {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q Q' : α → Array NeedCell → Prop} (hm : SoundI P m Q) (hq : ∀ x h, P h → Q x h → Q' x h)
    (hpm : HMono P) : SoundI P m Q' := by
  intro hp s vs ps
  obtain ⟨v, g, r⟩ := hm hp s vs ps
  exact ⟨v, g, fun x hx => hq _ _ (hpm _ _ g ps) (r x hx)⟩

theorem SoundI.throw {α : Type} {P : Array NeedCell → Prop} {Q : α → Array NeedCell → Prop}
    (e : Error) : SoundI P (throw e : EvalM α) Q :=
  fun _ _ vs _ => ⟨vs, HeapExt.refl _, fun _ h => by cases h⟩

theorem SoundI.error {α : Type} {P : Array NeedCell → Prop} {Q : α → Array NeedCell → Prop}
    (e : Error) : SoundI P (EvalM.error e : EvalM α) Q :=
  fun _ _ vs _ => ⟨vs, HeapExt.refl _, fun _ h => by cases h⟩

/-- A computation that reads the state and never writes it. -/
theorem SoundI.of_readonly {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop}
    (h : ∀ s, Inv s → P s.needs → (m.runState s).2 = s ∧
      ∀ x, (m.runState s).1 = .ok x → Q x s.needs) : SoundI P m Q := by
  intro _ s vs ps
  obtain ⟨hs, hr⟩ := h s vs ps
  rw [hs]
  exact ⟨vs, HeapExt.refl _, hr⟩

/-- A state that differs from an `Inv` state in its input records only (ledger R-1) is an `Inv`
    state: no address is stored there. -/
theorem Inv.of_inputsOnly {s t : EvalState} (vs : Inv s) (ht : t = { s with cellInputs := t.cellInputs }) :
    Inv t := by
  have hn : t.needs = s.needs := by rw [ht]
  have ha : t.lexicalActivations = s.lexicalActivations := by rw [ht]
  have hc : t.zeroArgPropertyCache = s.zeroArgPropertyCache := by rw [ht]
  have hl : t.aliasCells = s.aliasCells := by rw [ht]
  exact ⟨hn ▸ vs.collectors, hn ▸ vs.cells, hn ▸ ha ▸ vs.activations, hn ▸ hc ▸ vs.cache,
    hn ▸ hl ▸ vs.aliasCells⟩

/-- A computation that writes no state but the input records (ledger R-1). -/
theorem SoundI.of_inputsOnly {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop}
    (h : ∀ s, Inv s → P s.needs →
      (m.runState s).2 = { s with cellInputs := (m.runState s).2.cellInputs } ∧
      ∀ x, (m.runState s).1 = .ok x → Q x s.needs) : SoundI P m Q := by
  intro _ s vs ps
  obtain ⟨hs, hr⟩ := h s vs ps
  have hn : (m.runState s).2.needs = s.needs := by rw [hs]
  exact ⟨Inv.of_inputsOnly vs hs, hn ▸ HeapExt.refl _, fun x hx => hn ▸ hr x hx⟩

/-- A computation from a fixed entry state (the continuation of a `get`). -/
def SoundAt {α : Type} (st : EvalState) (m : EvalM α) (Q : α → Array NeedCell → Prop) : Prop :=
  Inv (m.runState st).2 ∧ HeapExt st.needs (m.runState st).2.needs ∧
    ∀ x, (m.runState st).1 = .ok x → Q x (m.runState st).2.needs

theorem SoundI.get_bind {β : Type} {P : Array NeedCell → Prop} {f : EvalState → EvalM β}
    {R : β → Array NeedCell → Prop}
    (h : HMono P → ∀ st, Inv st → P st.needs → SoundAt st (f st) R) : SoundI P (get >>= f) R := by
  intro hp s vs ps
  rw [EvalM.bind_runState]
  exact h hp s vs ps

theorem SoundAt.of_soundI {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} {st : EvalState} (hm : SoundI P m Q) (hp : HMono P)
    (vs : Inv st) (ps : P st.needs) : SoundAt st m Q := hm hp st vs ps

theorem SoundAt.bind {α β : Type} {st : EvalState} {m : EvalM α} {f : α → EvalM β}
    {Q : α → Array NeedCell → Prop} {R : β → Array NeedCell → Prop} {P : Array NeedCell → Prop}
    (hm : SoundAt st m Q) (hq : PMono Q) (hp : HMono P) (ps : P st.needs)
    (hf : ∀ a, SoundI (fun h => P h ∧ Q a h) (f a) R) : SoundAt st (m >>= f) R := by
  unfold SoundAt at *
  rw [EvalM.bind_runState]
  obtain ⟨vt, gt, rt⟩ := hm
  cases hr : m.runState st with
  | mk out t =>
    rw [hr] at vt gt rt
    cases out with
    | error e => exact ⟨vt, gt, fun _ h => by cases h⟩
    | ok a =>
      obtain ⟨vu, gu, ru⟩ := hf a (HMono.and hp (hq a)) t vt ⟨hp _ _ gt ps, rt a rfl⟩
      exact ⟨vu, HeapExt.trans gt gu, ru⟩

theorem SoundAt.setState {st t : EvalState} (vt : Inv t) (g : HeapExt st.needs t.needs) :
    SoundAt st (MonadState.set t : EvalM PUnit) (fun _ _ => True) := ⟨vt, g, fun _ _ => trivial⟩

theorem SoundAt.set_bind {β : Type} {st t : EvalState} {f : PUnit → EvalM β} {R : β → Array NeedCell → Prop}
    {P : Array NeedCell → Prop} (hp : HMono P) (pt : P t.needs) (vt : Inv t)
    (g : HeapExt st.needs t.needs) (hf : SoundI P (f ⟨⟩) R) : SoundAt st (MonadState.set t >>= f) R := by
  unfold SoundAt
  rw [EvalM.bind_runState]
  show Inv ((f ⟨⟩).runState t).2 ∧ _ ∧ _
  obtain ⟨vu, gu, ru⟩ := hf hp t vt pt
  exact ⟨vu, HeapExt.trans g gu, ru⟩

theorem SoundAt.pure {α : Type} {st : EvalState} {Q : α → Array NeedCell → Prop} (x : α)
    (vs : Inv st) (h : Q x st.needs) : SoundAt st (pure x : EvalM α) Q :=
  ⟨vs, HeapExt.refl _, fun y hy => by cases hy; exact h⟩

theorem SoundAt.throw {α : Type} {st : EvalState} {Q : α → Array NeedCell → Prop} (e : Error)
    (vs : Inv st) : SoundAt st (throw e : EvalM α) Q :=
  ⟨vs, HeapExt.refl _, fun _ h => by cases h⟩

/-- `mapM` composes, each element run from the state the previous one left. -/
theorem SoundI.mapM {α β : Type} {P : Array NeedCell → Prop} {f : α → EvalM β}
    {q : β → Array NeedCell → Prop} (hq : PMono q)
    (xs : List α) (hf : ∀ x ∈ xs, SoundI P (f x) q) :
    SoundI P (xs.mapM f) (fun ys h => ∀ y ∈ ys, q y h) := by
  intro hp s vs ps
  rw [KatLang.NeedControl.Schedule.mapM_schedule]
  induction xs generalizing s with
  | nil => exact ⟨vs, HeapExt.refl _, fun ys h => by cases h; simp⟩
  | cons x rest ih =>
    simp only [KatLang.NeedControl.Schedule.schedule]
    obtain ⟨vt, gt, rt⟩ := hf x List.mem_cons_self hp s vs ps
    cases hr : (f x).runState s with
    | mk out t =>
      rw [hr] at vt gt rt
      cases out with
      | error e => exact ⟨vt, gt, fun _ h => by cases h⟩
      | ok y =>
        dsimp only
        obtain ⟨vu, gu, ru⟩ := ih (fun z m => hf z (List.mem_cons_of_mem _ m)) t vt (hp _ _ gt ps)
        cases hs : KatLang.NeedControl.Schedule.schedule f rest t with
        | mk out2 u =>
          rw [hs] at vu gu ru
          cases out2 with
          | error e => exact ⟨vu, HeapExt.trans gt gu, fun _ h => by cases h⟩
          | ok ys =>
            refine ⟨vu, HeapExt.trans gt gu, fun zs hz => ?_⟩
            cases hz
            intro z mz
            rcases List.mem_cons.mp mz with rfl | mz
            · exact hq _ _ _ gu (rt _ rfl)
            · exact ru ys rfl z mz

/-- The postcondition of a captured outcome: a success satisfies `Q`. -/
def ExcV {α : Type} (Q : α → Array NeedCell → Prop) (r : Except Error α) (h : Array NeedCell) : Prop :=
  ∀ x, r = .ok x → Q x h

theorem ExcV.mono {α : Type} {Q : α → Array NeedCell → Prop} (hq : PMono Q) : PMono (ExcV Q) :=
  fun _ _ _ g v x e => hq x _ _ g (v x e)

theorem ExcV.ok {α : Type} {Q : α → Array NeedCell → Prop} {x : α} {h : Array NeedCell}
    (v : ExcV Q (.ok x) h) : Q x h := v x rfl

/-- An optional collector slice, valid when present. -/
def OptSliceV (h : Array NeedCell) (r : Option (List Nat)) : Prop :=
  ∀ slice, r = some slice → ValidAddresses h slice

/-- An optional saved activation, valid when present. -/
def OptActV (h : Array NeedCell) (r : Option ParameterActivation) : Prop :=
  ∀ act, r = some act → ActV h act

theorem OptSliceV.mono {h h' : Array NeedCell} (g : HeapExt h h') {r : Option (List Nat)}
    (v : OptSliceV h r) : OptSliceV h' r := fun s e => ValidAddresses.mono g.le (v s e)
theorem OptActV.mono {h h' : Array NeedCell} (g : HeapExt h h') {r : Option ParameterActivation}
    (v : OptActV h r) : OptActV h' r := fun s e => ActV.mono g (v s e)
theorem OptSliceV.get {h : Array NeedCell} {r : Option (List Nat)} {slice : List Nat}
    (v : OptSliceV h r) (e : r = some slice) : ValidAddresses h slice := v slice e
theorem OptSliceV.some {h : Array NeedCell} {slice : List Nat} (v : OptSliceV h (some slice)) :
    ValidAddresses h slice := v slice rfl
theorem OptActV.some {h : Array NeedCell} {act : ParameterActivation} (v : OptActV h (some act)) :
    ActV h act := v act rfl

/-- A SERVED evaluation (ledger R-1, `servingDetached`) keeps the evaluation's contract: the two writes
    around it change the input records only, where no address is stored. -/
theorem SoundI.servingDetached {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} (owners : List Nat) (hm : SoundI P m Q) :
    SoundI P (servingDetached owners m) Q := by
  intro hp s vs ps
  rw [servingDetached_runState]
  split
  · exact hm hp s vs ps
  · have vs' : Inv { s with cellInputs := { s.cellInputs with serving := owners ++ s.cellInputs.serving } } :=
      Inv.of_inputsOnly vs rfl
    obtain ⟨vt, gt, rt⟩ := hm hp _ vs' ps
    rcases hrun : m.runState { s with cellInputs := { s.cellInputs with serving := owners ++ s.cellInputs.serving } } with ⟨outcome, t⟩
    rw [hrun] at vt gt rt
    simp only []
    split
    · exact ⟨vt, gt, fun x hx => by cases hx⟩
    · exact ⟨Inv.of_inputsOnly vt rfl, gt, rt⟩

/-- `evalAttempt` turns every ordinary failure into a successful `.error` result, keeping the
    state it reached; the incomplete outcome passes unchanged. -/
theorem SoundI.attempt {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} (hm : SoundI P m Q) :
    SoundI P (evalAttempt m) (ExcV Q) := by
  intro hp s vs ps
  obtain ⟨vt, gt, rt⟩ := hm hp s vs ps
  have hrun : (evalAttempt m).runState s =
      (if (m.runState s).1.isIncomplete then (.error .fuelExhausted, (m.runState s).2)
       else (.ok (m.runState s).1, (m.runState s).2)) := rfl
  rw [hrun]
  revert vt gt rt
  rcases m.runState s with ⟨o, t⟩
  intro vt gt rt
  dsimp only at vt gt rt ⊢
  split
  · exact ⟨vt, gt, fun r hr => by cases hr⟩
  · refine ⟨vt, gt, fun r hr => ?_⟩
    cases hr
    intro y hy
    cases hy
    exact rt y rfl

theorem SoundI.withCtx {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} (c : String) (hm : SoundI P m Q) (hq : PMono Q) :
    SoundI P (withCtx c m) Q := by
  unfold KatLang.withCtx
  refine SoundI.bind (SoundI.attempt hm) (fun r _ _ g v x e => hq x _ _ g (v x e)) ?_
  intro r
  cases r with
  | ok x => exact SoundI.pure _ (fun _ h => h.2 x rfl)
  | error e => exact SoundI.error _

theorem SoundI.withMissingOutputCtx {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} (c : String) (hm : SoundI P m Q) (hq : PMono Q) :
    SoundI P (withMissingOutputCtx c m) Q := by
  unfold KatLang.withMissingOutputCtx
  refine SoundI.bind (SoundI.attempt hm) (fun r _ _ g v x e => hq x _ _ g (v x e)) ?_
  intro r
  cases r with
  | ok x => exact SoundI.pure _ (fun _ h => h.2 x rfl)
  | error e =>
    cases e
    -- The frame applies to an `own` missing output only, so that arm splits on its origin.
    all_goals first
      | exact SoundI.error _
      | exact SoundI.throw _
      | (rename_i origin; cases origin <;> first | exact SoundI.error _ | exact SoundI.throw _)

theorem SoundI.withNestedMissingOutput {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} (hm : SoundI P m Q) (hq : PMono Q) :
    SoundI P (withNestedMissingOutput m) Q := by
  unfold KatLang.withNestedMissingOutput
  refine SoundI.bind (SoundI.attempt hm) (fun r _ _ g v x e => hq x _ _ g (v x e)) ?_
  intro r
  cases r with
  | ok x => exact SoundI.pure _ (fun _ h => h.2 x rfl)
  | error e => exact SoundI.error _

theorem SoundI.withMissingOutputNesting {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {Q : α → Array NeedCell → Prop} (nested : Bool) (hm : SoundI P m Q) (hq : PMono Q) :
    SoundI P (withMissingOutputNesting nested m) Q := by
  unfold KatLang.withMissingOutputNesting
  refine SoundI.bind (SoundI.attempt hm) (fun r _ _ g v x e => hq x _ _ g (v x e)) ?_
  intro r
  cases r with
  | ok x => exact SoundI.pure _ (fun _ h => h.2 x rfl)
  | error e => exact SoundI.error _

theorem SoundI.map {α β : Type} {P : Array NeedCell → Prop} {m : EvalM α} (f : α → β)
    {Q : α → Array NeedCell → Prop} {R : β → Array NeedCell → Prop} (hm : SoundI P m Q)
    (hq : ∀ x h, Q x h → R (f x) h) : SoundI P (f <$> m) R := by
  intro hp s vs ps
  have hrun : (f <$> m).runState s = (match m.runState s with
      | (.ok a, next) => (.ok (f a), next)
      | (.error e, next) => (.error e, next)) := by
    show (m >>= (fun a => Pure.pure (f a))).runState s = _
    rw [EvalM.bind_runState]
    rcases m.runState s with ⟨o, t⟩
    cases o <;> rfl
  rw [hrun]
  obtain ⟨vt, gt, rt⟩ := hm hp s vs ps
  revert vt gt rt
  rcases m.runState s with ⟨o, t⟩
  intro vt gt rt
  cases o with
  | ok x => exact ⟨vt, gt, fun y hy => by cases hy; exact hq _ _ (rt x rfl)⟩
  | error e => exact ⟨vt, gt, fun _ h => by cases h⟩

/-- A rethrowing handler (`tryCatchThe`, `NeedBinder.captureMeta`) keeps soundness. -/
theorem SoundI.tryCatch {α : Type} {P : Array NeedCell → Prop} {m : EvalM α}
    {handler : Error → EvalM α} {Q : α → Array NeedCell → Prop}
    (hm : SoundI P m Q) (hh : ∀ e, SoundI P (handler e) Q) : SoundI P (tryCatchThe Error m handler) Q := by
  intro hp s vs ps
  obtain ⟨vt, gt, rt⟩ := hm hp s vs ps
  have hrun : (tryCatchThe Error m handler).runState s =
      (match m.runState s with
        | (.error err, next) =>
            if (Except.error err : Except Error Unit).isIncomplete then (.error err, next)
            else (handler err).runState next
        | (.ok a, next) => (.ok a, next)) := rfl
  rw [hrun]
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at vt gt rt
    cases out with
    | ok a => exact ⟨vt, gt, rt⟩
    | error err =>
      dsimp only
      split
      · exact ⟨vt, gt, fun _ h => by cases h⟩
      · obtain ⟨vu, gu, ru⟩ := hh err hp t vt (hp _ _ gt ps)
        exact ⟨vu, HeapExt.trans gt gu, ru⟩

/-- `monadLift` of a pure `Except`: its success is the lifted value. -/
theorem SoundI.lift {α : Type} {P : Array NeedCell → Prop} (e : Except Error α) :
    SoundI P (monadLift e : EvalM α) (fun x _ => e = .ok x) := by
  intro _ s vs _
  cases e with
  | ok x => exact ⟨vs, HeapExt.refl _, fun y hy => by cases hy; rfl⟩
  | error err => exact ⟨vs, HeapExt.refl _, fun _ hy => by cases hy⟩

/-! ## The call contracts

`CallPre c` constrains exactly the need addresses `c`'s inputs carry; `CallPost c` exactly those
of its result. Both are built from `ValidCtx`, `VEV`, `RV` (and their lifts) and the address
bounds of the arguments only — never from the evaluator, reachability or the evaluation's own
conclusion. -/

/-- The input contract of an evaluator call. An operation that only READS a cell at an address it
    is given (VALUE demand, CALLABLE projection, link channels, argument views) refuses an
    out-of-range address itself, so its contract places no bound on that address. -/
def CallPre : EvalCall → Array NeedCell → Prop
  | .whileLoop step ctx env _ cells => fun h => RAV h step ∧ ValidCtx h ctx ∧ VEV h env ∧ ValidSourced h cells
  | .aliasStepIsRuntime _ _ ctx _ => fun h => ValidCtx h ctx
  | .aliasValue _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .resolveAliasChase _ _ _ ctx _ _ => fun h => ValidCtx h ctx
  | .resolveAliasTarget _ ctx => fun h => ValidCtx h ctx
  | .resolveAliasStructure _ ctx => fun h => ValidCtx h ctx
  | .resolveAliasValueTarget _ ctx => fun h => ValidCtx h ctx
  | .aliasOriginBinding? _ ctx => fun h => ValidCtx h ctx
  | .lookupLexicalProperty _ _ ctx => fun h => ValidCtx h ctx
  | .lookupLexicalValueProperty _ _ ctx => fun h => ValidCtx h ctx
  | .needPlanNormalizeCallee _ ctx => fun h => ValidCtx h ctx
  | .resolveAlg _ ctx => fun h => ValidCtx h ctx
  | .projectNeedCallable _ => fun _ => True
  | .projectNeedWrittenAt _ _ caller => fun h => ValidCtx h caller
  | .linkCallable _ => fun _ => True
  | .projectParameterCallable _ ctx => fun h => ValidCtx h ctx
  | .projectNeedWritten _ caller => fun h => ValidCtx h caller
  | .projectNeedStructuralMember _ ctx => fun h => ValidCtx h ctx
  | .resolveCalleeAlg _ ctx => fun h => ValidCtx h ctx
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg _ _ args _ => fun h => SuffixLV h args
  | .resolveDotReceiver? _ ctx => fun h => ValidCtx h ctx
  | .resolveDotReceiver _ ctx => fun h => ValidCtx h ctx
  | .algorithmIntrinsicRoute _ ctx => fun h => ValidCtx h ctx
  | .demandNeedRecursive _ => fun _ => True
  | .evalSuppliedAt _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .linkValue _ => fun _ => True
  | .algorithmOfValue val _ ctx env => fun h => RV h val ∧ ValidCtx h ctx ∧ VEV h env
  | .capturedCallee _ => fun _ => True
  | .referenceReceiverValue _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .algorithmCalleeOf _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalSuppliedCallCounted origin _ cells ctx env _ => fun h =>
      OriginV h origin ∧ ValidSourced h cells ∧ ValidCtx h ctx ∧ VEV h env
  | .evalNeedUserSupply _ cells ctx env => fun h => ValidAddresses h cells ∧ ValidCtx h ctx ∧ VEV h env
  | .evalNeedFamilySupply _ cells ctx env _ => fun h => ValidAddresses h cells ∧ ValidCtx h ctx ∧ VEV h env
  | .invokeNeed arg => fun h => RAV h arg
  | .argumentNeed arg ctx env => fun h => RAV h arg ∧ ValidCtx h ctx ∧ VEV h env
  | .runNeedStepSlots _ ctx env cells _ => fun h => ValidCtx h ctx ∧ VEV h env ∧ ValidSourced h cells
  | .runNeedWhileRound _ ctx env cells _ => fun h => ValidCtx h ctx ∧ VEV h env ∧ ValidSourced h cells
  | .evalAlgOutputSlots _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .formOutputRow ctx env _ => fun h => ValidCtx h ctx ∧ VEV h env
  | .whileVerdictSlots _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalAlgOutputPreparedCore _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalOutputRowsPreparedCore _ rowCtx env => fun h => ValidCtx h rowCtx ∧ VEV h env
  | .evalAlgOutputCountedCore _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalZeroArgumentDemandOutputCounted _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalArgumentValueCounted arg ctx env => fun h => RAV h arg ∧ ValidCtx h ctx ∧ VEV h env
  | .evalZeroArgPropertyAccessCounted _ _ _ _ ctx env _ => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalConditionalCallbackCallCounted _ args ctx env _ => fun h => CRLV h args ∧ ValidCtx h ctx ∧ VEV h env
  | .evalUserCallbackCallCounted _ args ctx env => fun h => CRLV h args ∧ ValidCtx h ctx ∧ VEV h env
  | .evalResolvedCallbackCallCounted _ args ctx env _ => fun h => CRLV h args ∧ ValidCtx h ctx ∧ VEV h env
  | .demandSequenceBuiltinCallItemValue item ctx env => fun h => ItemV h item ∧ ValidCtx h ctx ∧ VEV h env
  | .bindSequenceBuiltinArguments _ _ args ctx env => fun h => RALV h args ∧ ValidCtx h ctx ∧ VEV h env
  | .evalReduceCounted collection _ start ctx env => fun h =>
      CRLV h collection ∧ start.1 < h.size ∧ ValidCtx h ctx ∧ VEV h env
  | .evalFilterCounted _ items _ ctx env => fun h => CRLV h items ∧ ValidCtx h ctx ∧ VEV h env
  | .evalMapCounted collection _ ctx env => fun h => CRLV h collection ∧ ValidCtx h ctx ∧ VEV h env
  | .applyBuiltinCountedSequence _ _ args ctx env => fun h => RALV h args ∧ ValidCtx h ctx ∧ VEV h env
  | .applyBuiltinCounted _ args ctx env => fun h => RALV h args ∧ ValidCtx h ctx ∧ VEV h env
  | .evalExplicitSequenceValueItems _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalExplicitSequenceValueRowSlots _ rowCtx env => fun h => ValidCtx h rowCtx ∧ VEV h env
  | .evalExplicitSequenceValueExprSlots _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalUserCallCounted _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalConditionalCallCounted _ _ ctx env _ => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalResolvedCallCounted _ _ ctx env _ origin => fun h => OriginV h origin ∧ ValidCtx h ctx ∧ VEV h env
  | .evalCallCountedExpr _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .callLexicalWithReceiverCounted _ _ _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .rejectDotStringIntrinsicArguments _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalDotStringReceiverValue _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalDotCallCounted _ _ _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .rejectInvokeIntrinsicArguments _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .invokeCallReferenceValue val => fun h => RV h val
  | .argumentViewCells _ => fun _ => True
  | .evalArgumentViewBuiltin _ _ => fun _ => True
  | .evalSequenceSpreadOperandValue _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalRunValue _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalSequenceSpreadCounted _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalSupplySpread _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalListLiteralCounted _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalSequenceConstructCounted _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalUnaryCounted _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalBinaryCounted _ _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalComparisonCounted _ _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env
  | .evalComparisonLinksCounted _ previous _ _ ctx env => fun h => RV h previous ∧ ValidCtx h ctx ∧ VEV h env
  | .evalCounted _ ctx env => fun h => ValidCtx h ctx ∧ VEV h env

/-- The result contract of an evaluator call. -/
def CallPost : (c : EvalCall) → c.Ret → Array NeedCell → Prop
  | .whileLoop .., cells, h => ValidSourced h cells
  | .aliasStepIsRuntime .., _, _ => True
  | .aliasValue .., r, h => CRV h r
  | .resolveAliasChase .., _, _ => True
  | .resolveAliasTarget .., _, _ => True
  | .resolveAliasStructure .., _, _ => True
  | .resolveAliasValueTarget .., _, _ => True
  | .aliasOriginBinding? .., _, _ => True
  | .lookupLexicalProperty .., _, _ => True
  | .lookupLexicalValueProperty .., _, _ => True
  | .needPlanNormalizeCallee .., _, _ => True
  | .resolveAlg .., _, _ => True
  | .projectNeedCallable .., _, _ => True
  | .projectNeedWrittenAt .., _, _ => True
  | .linkCallable .., _, _ => True
  | .projectParameterCallable .., _, _ => True
  | .projectNeedWritten .., _, _ => True
  | .projectNeedStructuralMember .., _, _ => True
  | .resolveCalleeAlg .., _, _ => True
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg .., _, _ => True
  | .resolveDotReceiver? .., _, _ => True
  | .resolveDotReceiver .., _, _ => True
  | .algorithmIntrinsicRoute .., _, _ => True
  | .demandNeedRecursive .., r, h => CRV h r
  | .evalSuppliedAt .., r, h => CRV h r
  | .linkValue .., r, h => CRV h r
  | .algorithmOfValue .., r, h => CRV h r
  | .capturedCallee .., _, _ => True
  | .referenceReceiverValue .., r, h => RV h r
  | .algorithmCalleeOf .., r, h => r.2.2 < h.size
  | .evalSuppliedCallCounted _ callee _ _ _ _, r, h => CRV h r ∧ (VerdictCallee callee → VerdictValue r)
  | .evalNeedUserSupply .., r, h => CRV h r
  | .evalNeedFamilySupply .., r, h => CRV h r
  | .invokeNeed .., _, _ => True
  | .argumentNeed .., a, h => a < h.size
  | .runNeedStepSlots .., rs, h => RLV h rs
  | .runNeedWhileRound .., o, h => OptRLV h o
  | .evalAlgOutputSlots .., rs, h => RLV h rs
  | .formOutputRow .., rs, h => RLV h rs
  | .whileVerdictSlots .., o, h => OptRLV h o
  | .evalAlgOutputPreparedCore .., p, h => PreparedV h p
  | .evalOutputRowsPreparedCore .., p, h => PreparedV h p
  | .evalAlgOutputCountedCore .., r, h => CRV h r
  | .evalZeroArgumentDemandOutputCounted .., r, h => CRV h r
  | .evalArgumentValueCounted .., r, h => CRV h r
  | .evalZeroArgPropertyAccessCounted .., r, h => CRV h r
  | .evalConditionalCallbackCallCounted .., r, h => CRV h r
  | .evalUserCallbackCallCounted .., r, h => CRV h r
  | .evalResolvedCallbackCallCounted .., r, h => CRV h r
  | .demandSequenceBuiltinCallItemValue .., item, h => ItemV h item
  | .bindSequenceBuiltinArguments .., b, h => BoundV h b
  | .evalReduceCounted .., r, h => CRV h r
  | .evalFilterCounted .., r, h => CRV h r
  | .evalMapCounted .., r, h => CRV h r
  | .applyBuiltinCountedSequence .., r, h => CRV h r
  | .applyBuiltinCounted b _ _ _, r, h => CRV h r ∧ (VerdictBuiltin b → VerdictValue r)
  | .evalExplicitSequenceValueItems .., rs, h => RLV h rs
  | .evalExplicitSequenceValueRowSlots .., rs, h => RLV h rs
  | .evalExplicitSequenceValueExprSlots .., rs, h => RLV h rs
  | .evalUserCallCounted .., r, h => CRV h r
  | .evalConditionalCallCounted .., r, h => CRV h r
  | .evalResolvedCallCounted .., r, h => CRV h r
  | .evalCallCountedExpr .., r, h => CRV h r
  | .callLexicalWithReceiverCounted .., r, h => CRV h r
  | .rejectDotStringIntrinsicArguments .., _, _ => True
  | .evalDotStringReceiverValue .., r, h => RV h r
  | .evalDotCallCounted .., r, h => CRV h r
  | .rejectInvokeIntrinsicArguments .., _, _ => True
  | .invokeCallReferenceValue .., r, h => CRV h r
  | .argumentViewCells .., cells, h => ValidSourced h cells
  | .evalArgumentViewBuiltin .., r, h => CRV h r
  | .evalSequenceSpreadOperandValue .., r, h => RV h r
  | .evalRunValue .., r, h => RV h r
  | .evalSequenceSpreadCounted .., r, h => CRV h r
  | .evalSupplySpread .., x, h => SupplyV h x
  | .evalListLiteralCounted .., r, h => CRV h r
  | .evalSequenceConstructCounted .., r, h => CRV h r
  | .evalUnaryCounted .., r, h => CRV h r
  | .evalBinaryCounted .., r, h => CRV h r
  | .evalComparisonCounted .., r, h => CRV h r
  | .evalComparisonLinksCounted .., r, h => CRV h r
  | .evalCounted .., r, h => CRV h r

open Lean Meta Elab Tactic in
/-- Destructs every conjunction hypothesis (recursively), clearing it. -/
elab "vsplit_ands" : tactic => do
  let rec loop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | Nat.succ fuel =>
      let goal ← getMainGoal
      let found ← goal.withContext do
        for d in (← getLCtx) do
          unless d.isImplementationDetail do
            let t ← whnfR (← instantiateMVars d.type)
            if t.isAppOfArity ``And 2 then return some d.fvarId
        return none
      match found with
      | none => pure ()
      | some fv =>
        let gs ← goal.cases fv
        replaceMainGoal (gs.toList.map (·.mvarId))
        loop fuel
  loop 200

/-- One atomic monotonicity step (the leaf of `mono_conj`). -/
macro "vmono_atom" g:term : tactic => `(tactic| with_reducible first
  | exact ValidCtx.mono (HeapExt.le $g) ‹_›
  | exact VEV.mono $g ‹_›
  | exact RV.mono $g ‹_›
  | exact CRV.mono $g ‹_›
  | exact RLV.mono $g ‹_›
  | exact CRLV.mono $g ‹_›
  | exact RAV.mono $g ‹_›
  | exact RALV.mono $g ‹_›
  | exact ItemV.mono $g ‹_›
  | exact ItemLV.mono $g ‹_›
  | exact OriginV.mono $g ‹_›
  | exact SuffixV.mono $g ‹_›
  | exact SuffixLV.mono $g ‹_›
  | exact BoundV.mono $g ‹_›
  | exact SupplyV.mono $g ‹_›
  | exact PreparedV.mono $g ‹_›
  | exact OptRLV.mono $g ‹_›
  | exact OptAddr.mono $g ‹_›
  | exact ValidSourced.mono (HeapExt.le $g) ‹_›
  | exact ValidAddresses.mono (HeapExt.le $g) ‹_›
  | exact ValidNeedEnv.mono (HeapExt.le $g) ‹_›
  | exact Nat.lt_of_lt_of_le ‹_› (HeapExt.le $g)
  | exact VerdictAt.mono $g ‹_›
  | exact WFVerdict.mono $g ‹_›
  | exact HoldsAt.mono $g ‹_›
  | exact CandV.mono $g ‹_›
  | exact OptSliceV.mono $g ‹_›
  | exact OptActV.mono $g ‹_›
  | exact ActV.mono $g ‹_›
  | exact CellV.mono $g ‹_›
  | exact True.intro)

theorem callPre_mono (c : EvalCall) : HMono (CallPre c) := by
  intro h h' g
  cases c <;> simp only [CallPre] <;> intro v
  all_goals vsplit_ands
  all_goals (repeat' (first | vmono_atom g | (refine ⟨?_, ?_⟩)))

theorem callPost_mono (c : EvalCall) : PMono (CallPost c) := by
  intro x h h' g
  cases c <;> simp only [CallPost] <;> intro v <;> first | vmono_atom g | exact ⟨CRV.mono g v.1, v.2⟩

/-! ## Hoare transfer through the fuel core and to production -/

/-- The contract every call of an answer `rec` keeps. -/
structure RecSound (rec : EvalRec) : Prop where
  calls : ∀ c, SoundI (CallPre c) (rec c) (CallPost c)
  /-- A successful recursive dispatch agrees with production in its actual entry state. -/
  dispatch : ∀ b cells ctx env name s r t,
    (rec (.evalSuppliedCallCounted .none (.builtin b) cells ctx env name)).runState s = (.ok r, t) →
    (evalSuppliedCallCounted .none (.builtin b) cells ctx env name).runState s = (.ok r, t)

/-- **THE PER-BODY OBLIGATION**: every evaluator body keeps the call contract whenever its
    recursive answer does. (`VerdictProvenanceBodies.evalStep_sound` proves it.) -/
def BodySound : Prop := ∀ rec : EvalRec, RecSound rec → ∀ c,
  SoundI (CallPre c) (evalStep rec c) (CallPost c)

/-- The completed part of fuel `n` keeps the contract: where `evalFuel n` completes, by the
    induction hypothesis; elsewhere it stops at once with the entry state and an error. -/
theorem completedPart_sound (n : Nat)
    (ih : ∀ c s, Completes (evalFuel n c) s → Inv s → CallPre c s.needs →
      Inv ((evalFuel n c).runState s).2 ∧ HeapExt s.needs ((evalFuel n c).runState s).2.needs ∧
        ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPost c x ((evalFuel n c).runState s).2.needs) :
    RecSound (completedPart n) := by
  constructor
  · intro c _ s vs ps
    by_cases hc : Completes (evalFuel n c) s
    · simp only [completedPart, ite_eq_left hc]
      exact ih c s hc vs ps
    · simp only [completedPart, ite_eq_right hc]
      exact ⟨vs, HeapExt.refl _, fun _ h => by cases h⟩
  · intro b cells ctx env name s r t run
    let c := EvalCall.evalSuppliedCallCounted .none (.builtin b) cells ctx env name
    change ((completedPart n) c).runState s = (.ok r, t) at run
    by_cases hc : Completes (evalFuel n c) s
    · simp only [completedPart, ite_eq_left hc] at run
      exact ((production_completes_iff c s _).2 ⟨n, run, hc⟩).1
    · simp only [completedPart, ite_eq_right hc] at run
      cases run

/-- **HOARE TRANSFER (completed fuel runs).** Under the per-body obligation, every completed
    run of the total core at every fuel, from an `Inv` state satisfying the call's input
    contract, ends in an `Inv` state extending its entry heap and a result satisfying the call's
    output contract. (An INCOMPLETE core run is not covered: its normalized state is
    `EvalState.empty`; see `incomplete_core_state`.) -/
theorem sound_transfer (hbody : BodySound) :
    ∀ n c s, Completes (evalFuel n c) s → Inv s → CallPre c s.needs →
      Inv ((evalFuel n c).runState s).2 ∧ HeapExt s.needs ((evalFuel n c).runState s).2.needs ∧
        ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPost c x ((evalFuel n c).runState s).2.needs := by
  intro n
  induction n with
  | zero => intro c s hc; exact absurd rfl hc
  | succ n ih =>
    intro c s hc vs ps
    have hpart := completedPart_sound n ih
    have hstep := evalStep_monotone _ _ (evalFuel_approx_completedPart n) c s
    have hne := (evalFuel_completes_iff (n + 1) c s).1 hc
    rw [evalFuel_succ] at hne ⊢
    by_cases hraw : ((evalStep (evalFuel n) c).runState s).1 = .error .fuelExhausted
    · rw [normalize_of_incomplete _ s hraw] at hne; exact absurd rfl hne
    · rw [normalize_of_complete _ s hraw]
      rcases hstep with hi | he
      · exfalso; apply hraw; unfold EvalM.IsIncompleteAt at hi; rw [hi]
      · rw [he]; exact hbody _ hpart c (callPre_mono c) s vs ps

/-- The incomplete outcome of the fuel core retains nothing: its state is `EvalState.empty`
    (which satisfies `Inv`, `empty_inv`), so the heap order and the validity of earlier addresses
    are NOT claimed for it. Stated through `Completes` only. -/
theorem incomplete_core_state (n : Nat) (c : EvalCall) (s : EvalState)
    (hc : ¬ Completes (evalFuel n c) s) :
    (evalFuel n c).runState s = (.error .fuelExhausted, {}) ∧ Inv ((evalFuel n c).runState s).2 := by
  have hi : (evalFuel n c).IsIncompleteAt s := Classical.not_not.mp hc
  unfold EvalM.IsIncompleteAt at hi
  rw [hi]
  exact ⟨rfl, empty_inv⟩

/-- **PRODUCTION (unconditional in the per-body obligation).** Every production operation
    `evalUnbounded c` keeps the contract on EVERY outcome: a completed run is a completed core
    run at some fuel (`production_completes_iff`); a non-completing one returns its entry state
    (`production_incomplete_state`). -/
theorem production_sound (hbody : BodySound) (c : EvalCall) :
    SoundOver Inv (CallPre c) (evalUnbounded c) (CallPost c) := by
  intro s vs ps
  by_cases hc : ProductionCompletes (evalUnbounded c) s
  · obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
    rw [← hr]
    exact sound_transfer hbody m c s hm vs ps
  · rw [production_incomplete_state c s hc]
    exact ⟨vs, HeapExt.refl _, fun _ h => by cases h⟩

/-- The production answer keeps the contract (the `RecSound` form). -/
theorem production_recSound (hbody : BodySound) : RecSound evalUnbounded :=
  ⟨fun c _ => production_sound hbody c, fun _ _ _ _ _ _ _ _ run => run⟩

/-- Raw fuel iterates, premised on completion. -/
theorem evalFuel_sound (hbody : BodySound) (n : Nat) (c : EvalCall) (s : EvalState)
    (hc : Completes (evalFuel n c) s) (vs : Inv s) (ps : CallPre c s.needs) :
    Inv ((evalFuel n c).runState s).2 ∧ HeapExt s.needs ((evalFuel n c).runState s).2.needs ∧
      ∀ x, ((evalFuel n c).runState s).1 = .ok x → CallPost c x ((evalFuel n c).runState s).2.needs :=
  sound_transfer hbody n c s hc vs ps

end KatLang.VerdictProvenance
