import KatLangArityLaws.HeapInsertionPendingCandidates
import KatLangArityLaws.RecursiveMapWholeRead

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# Private materialization paths under heap insertion (E-18.11)

`materializeVia` appends a source, a Ready numeric visiting list, and an application that
points to both. The owner decision of 2026-12-03 retains this evaluator representation.
`shiftResult_pathValue` shows why ordinary insertion loses a heap comparison: it shifts
typed addresses and preserves the numbers in a path. For `([[tick()]] == [[1]]).Algorithm(0)`
the only differing plan cell is 10, corresponding to production cell 8. Its suspension and
completed VALUE memo contain `[3]` on the plan side and `[1]` under ordinary insertion.

`embedPaths` and `InsertedPaths` give the structural comparison for an explicit list of
records. `PathCells` checks their current payloads. Allocation origin is a separate premise:
`PrivateInsertion` (§ 8) additionally requires a `PathHistory` for the specified entry and
helper steps. Only the lazy allocation introduces a record. Its address invariant and source
validity yield `matAlloc_private`, and the source of each later allocation must exclude earlier
private addresses. Entering the owning application and performing its production argument read
preserve the record. A pre-existing host cell cannot be registered (`PathHistory.entry_bounds`).

Sections 1–7 prove the underlying equations for arbitrary record lists satisfying their stated
premises. `materializeVia_lazy_run` locates allocation at the recursive application demand.
`pathRead_production` gives the translated reply at the demand and supplied-argument entry.
`contains_map_addr` transfers cycle membership. On a fresh position, `materializePosition_inserted`
assumes related position and nested application demands and records the extended visiting list.
All these helpers admit arbitrary visiting lists.

The finite witness in `HeapInsertionPrivatePathsGuards` checks the receiver-read and final heap
comparisons using specified addresses. `HeapInsertionPrivatePathsBody` relates the materializer's
whole body (its source and position reads, list traversal, pending discovery and nested
allocations) for uniform recursive answers. `HeapInsertionPrivatePathsAt.materialized_production_at`
requires the replies reached from one recorded path. `HeapInsertionPrivatePathsBridge` composes the
`.Algorithm` receiver and tail over `embedPaths` and preserves an explicitly supplied history prefix
with `tail_extends_history`. Deriving that history through the rest of production is open.
`HeapInsertionPrivatePathsRun` follows a born path through its uses along production (`production_born_run`,
`private_at_uses`) and discharges the materializer's own recursion to every finite depth
(`materializeVia_production_at`); the foreign replies of a whole run stay premises. The historical
conditional bridges conclude ordinary `Inserted` under their original contracts.
E-18.11 records the outstanding production contracts, the forged host-path counterexample,
and the additional predicate agreement required for transferring a full-state E-26 observation.
-/

namespace KatLang.HeapInsertionPrivatePaths

open KatLang.HeapInsertion KatLang.AddressInvariant KatLang.HeapAddressValidity
open KatLang.RecursiveMapWholeRead (pathValue matSusp matAlloc pushCell materializeVia_lazy_run
  materializationPath_pathValue markEvaluating markCompleted)

/-! ## 1. The path value, and the comparison the former relation loses -/

theorem pathValue_def (visiting : List Nat) :
    pathValue visiting = .listValue (visiting.map (fun cell => Result.atom (Int.ofNat cell))) := rfl

/-- **THE DISCREPANCY.** `shiftResult` shifts addresses by their TYPE, and a path holds its addresses as numbers:
    a path value is unshifted by every site. -/
theorem shiftResult_pathValue (σ : Site) (visiting : List Nat) :
    shiftResult σ (pathValue visiting) = pathValue visiting := by
  rw [pathValue_def, shiftResult, shiftResults_eq_map, List.map_map]
  rfl

theorem pathValue_injective {a b : List Nat} (h : pathValue a = pathValue b) : a = b := by
  have h' := congrArg materializationPath h
  rwa [materializationPath_pathValue, materializationPath_pathValue] at h'

theorem map_addr_eq_self_iff (σ : Site) (visiting : List Nat) :
    visiting.map σ.addr = visiting ↔ ∀ x ∈ visiting, σ.addr x = x := by
  induction visiting with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp, ih]

/-- **A site moves a path exactly when it inserts cells and the path names a cell at or above its base.** -/
theorem pathValue_map_eq_self_iff (σ : Site) (visiting : List Nat) :
    pathValue (visiting.map σ.addr) = pathValue visiting ↔ σ.count = 0 ∨ ∀ x ∈ visiting, x < σ.base := by
  constructor
  · intro h
    have hm := (map_addr_eq_self_iff σ visiting).1 (pathValue_injective h)
    by_cases hc : σ.count = 0
    · exact .inl hc
    · exact .inr fun x hx => ((KatLang.HeapInsertionPendingCandidates.Site.addr_eq_self_iff σ x).1 (hm x hx)).resolve_right hc
  · intro h
    congr 1
    refine (map_addr_eq_self_iff σ visiting).2 fun x hx => ?_
    rcases h with hc | hb
    · exact (KatLang.HeapInsertionPendingCandidates.Site.addr_eq_self_iff σ x).2 (.inr hc)
    · exact (KatLang.HeapInsertionPendingCandidates.Site.addr_eq_self_iff σ x).2 (.inl (hb x hx))

/-- **Which comparison the former relation loses.** When production's cell `p` holds the Ready path of `visiting`
    and the plan side's cell at the shifted address holds the path of the TRANSLATED list — what the plan side's own
    `materializeVia` stores (§ 3) — and the site moves the path, the two states are not in `HeapInsertion.Inserted`:
    `embed` keeps the numbers. -/
theorem not_inserted_of_moved_path (ι : Insertion) (sp so : EvalState) (p : Nat) (visiting : List Nat)
    (c cp : NeedCell) (hb : ι.base ≤ so.needs.size) (hc : so.needs[p]? = some c)
    (hcs : c.suspension = .ready (pathValue visiting, 1))
    (hcp : sp.needs[ι.site.addr p]? = some cp)
    (hcps : cp.suspension = .ready (pathValue (visiting.map ι.site.addr), 1))
    (hmoved : pathValue (visiting.map ι.site.addr) ≠ pathValue visiting) : ¬ Inserted ι sp so := by
  rintro ⟨-, rfl⟩
  have h := embedNeeds_shifted ι so.needs hb p
  have h' : (embedNeeds ι so.needs)[ι.site.addr p]? = some cp := hcp
  rw [h, hc] at h'
  simp only [Option.map_some, Option.some.injEq] at h'
  subst h'
  rw [KatLang.PlanAlgorithmBridge.embedCell_suspension, hcs] at hcps
  simp only [shiftSuspension, shiftCounted, shiftResult_pathValue, NeedSuspension.ready.injEq, Prod.mk.injEq,
    and_true] at hcps
  exact hmoved hcps.symm

/-! ## 2. The relation: a private path's numbers translated through the insertion map -/

/-- An address and visiting list for the structural comparison. A `PathHistory` supplies its origin. -/
structure PathCell where
  cell : Nat
  visiting : List Nat
  deriving Repr, DecidableEq

/-- The first record of an address. -/
def recordAt? (S : List PathCell) (i : Nat) : Option PathCell := S.find? (fun r => r.cell == i)

/-- A recorded path cell's VALUE state with its payload translated: a completed VALUE memo holds the translated path;
    an unread cell stays unread. -/
def retargetState (σ : Site) (visiting : List Nat) : NeedState → NeedState
  | .completed (.ok _) => .completed (.ok (pathValue (visiting.map σ.addr), 1))
  | st => st

/-- A recorded path cell with its numbers translated: its Ready payload and its VALUE memo. -/
def retargetCell (σ : Site) (visiting : List Nat) (c : NeedCell) : NeedCell :=
  { c with suspension := .ready (pathValue (visiting.map σ.addr), 1), state := retargetState σ visiting c.state }

/-- Cell `i` with its numbers translated when `i` is a recorded path cell, and unchanged otherwise. -/
def retargetAt (σ : Site) (S : List PathCell) (i : Nat) (c : NeedCell) : NeedCell :=
  match recordAt? S i with
  | some r => retargetCell σ r.visiting c
  | none => c

/-- The production state with its recorded path cells translated (no other component changes). -/
def retargetPaths (σ : Site) (S : List PathCell) (s : EvalState) : EvalState :=
  { s with needs := s.needs.mapIdx (retargetAt σ S) }

/-- **The plan-side state of a production-side state with the private paths `S`**: `HeapInsertion.embed` of the
    production state whose recorded path cells hold their translated numbers. Every other cell, the property cache,
    the activations and the alias cells are exactly `embed`'s. Numeric lists outside the supplied records keep their numbers. -/
def embedPaths (ι : Insertion) (S : List PathCell) (s : EvalState) : EvalState :=
  embed ι (retargetPaths ι.site S s)

/-- A recorded path cell of `s`: it holds the Ready path value of its record, unread or read (then its VALUE memo is
    that payload, as the Ready demand leaves it). -/
def PathCellAt (s : EvalState) (r : PathCell) : Prop :=
  ∃ c, s.needs[r.cell]? = some c ∧ c.suspension = .ready (pathValue r.visiting, 1) ∧
    (c.state = .suspended ∨ c.state = .completed (.ok (pathValue r.visiting, 1)))

def PathCells (S : List PathCell) (s : EvalState) : Prop := ∀ r ∈ S, PathCellAt s r

/-- Structural comparison for the supplied records. `PrivateInsertion` adds allocation provenance. -/
def InsertedPaths (ι : Insertion) (S : List PathCell) (sp so : EvalState) : Prop :=
  Frame ι.base ι.plan so ∧ PathCells S so ∧ sp = embedPaths ι S so

/-- A recorded path cell decided on a concrete state (by printed form). -/
def pathCellB (s : EvalState) (r : PathCell) : Bool :=
  match s.needs[r.cell]? with
  | some c =>
    reprStr c.suspension == reprStr (NeedSuspension.ready (pathValue r.visiting, 1)) &&
      (reprStr c.state == reprStr NeedState.suspended ||
        reprStr c.state == reprStr (NeedState.completed (.ok (pathValue r.visiting, 1))))
  | none => false

/-- Executable structural comparison, using printed state equality as in `insertedB`. -/
def insertedPathsB (ι : Insertion) (S : List PathCell) (sp so : EvalState) : Bool :=
  decide (Frame ι.base ι.plan so) && S.all (pathCellB so) && reprStr sp == reprStr (embedPaths ι S so)

theorem retargetPaths_needs (σ : Site) (S : List PathCell) (s : EvalState) :
    (retargetPaths σ S s).needs = s.needs.mapIdx (retargetAt σ S) := rfl

theorem retargetPaths_size (σ : Site) (S : List PathCell) (s : EvalState) :
    (retargetPaths σ S s).needs.size = s.needs.size := Array.size_mapIdx

theorem retargetPaths_getElem? (σ : Site) (S : List PathCell) (s : EvalState) (i : Nat) :
    (retargetPaths σ S s).needs[i]? = (s.needs[i]?).map (retargetAt σ S i) := Array.getElem?_mapIdx

/-- Without records nothing is translated. -/
theorem retargetPaths_nil (σ : Site) (s : EvalState) : retargetPaths σ [] s = s := by
  have h : s.needs.mapIdx (retargetAt σ []) = s.needs := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_mapIdx]
    cases s.needs[i]? <;> rfl
  unfold retargetPaths
  rw [h]

/-- **The relation generalizes the former one exactly**: with no record it IS `HeapInsertion.Inserted`. -/
theorem embedPaths_nil (ι : Insertion) (s : EvalState) : embedPaths ι [] s = embed ι s := by
  unfold embedPaths
  rw [retargetPaths_nil]

theorem insertedPaths_nil_iff (ι : Insertion) (sp so : EvalState) : InsertedPaths ι [] sp so ↔ Inserted ι sp so := by
  unfold InsertedPaths Inserted
  rw [embedPaths_nil]
  exact ⟨fun ⟨hf, _, he⟩ => ⟨hf, he⟩, fun ⟨hf, he⟩ => ⟨hf, fun _ h => (nomatch h), he⟩⟩

/-- `embedPaths` is `embed` on every component but the heap. -/
theorem embedPaths_eq (ι : Insertion) (S : List PathCell) (s : EvalState) :
    embedPaths ι S s = { embed ι s with needs := embedNeeds ι (s.needs.mapIdx (retargetAt ι.site S)) } := rfl

theorem embedPaths_size (ι : Insertion) (S : List PathCell) (s : EvalState) (hb : ι.base ≤ s.needs.size) :
    (embedPaths ι S s).needs.size = s.needs.size + ι.cells.length := by
  show (embedNeeds ι (retargetPaths ι.site S s).needs).size = _
  rw [embedNeeds_size ι _ (by rw [retargetPaths_size]; exact hb), retargetPaths_size]

/-- **Every production cell at its shifted address, on the plan side**: the cell embedded after its numbers are
    translated when it is a recorded path cell. -/
theorem embedPaths_shifted (ι : Insertion) (S : List PathCell) (s : EvalState) (hb : ι.base ≤ s.needs.size)
    (i : Nat) :
    (embedPaths ι S s).needs[ι.site.addr i]? = (s.needs[i]?).map (fun c => embedCell ι i (retargetAt ι.site S i c)) := by
  show (embedNeeds ι (retargetPaths ι.site S s).needs)[ι.site.addr i]? = _
  rw [embedNeeds_shifted ι _ (by rw [retargetPaths_size]; exact hb), retargetPaths_getElem?, Option.map_map]
  rfl

/-- The record of a recorded path cell holds the cell's own path: two records of one cell agree. -/
theorem recordAt?_of_mem {S : List PathCell} {s : EvalState} (hS : PathCells S s) {r : PathCell} (hr : r ∈ S) :
    ∃ r', recordAt? S r.cell = some r' ∧ r'.cell = r.cell ∧ r'.visiting = r.visiting := by
  cases h : recordAt? S r.cell with
  | none =>
    have := (List.find?_eq_none.1 h) r hr
    simp at this
  | some r' =>
    have hmem := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [beq_iff_eq] at hp
    obtain ⟨c, hc, hcs, -⟩ := hS r hr
    obtain ⟨c', hc', hcs', -⟩ := hS r' hmem
    rw [hp, hc] at hc'
    injection hc' with hc'
    subst hc'
    rw [hcs] at hcs'
    injection hcs' with hv
    injection hv with hv
    exact ⟨r', rfl, hp, (pathValue_injective hv).symm⟩

/-- A cell that is no recorded path cell is never translated. -/
theorem retargetAt_of_none {σ : Site} {S : List PathCell} {i : Nat} (h : recordAt? S i = none) (c : NeedCell) :
    retargetAt σ S i c = c := by
  unfold retargetAt
  rw [h]

/-- A recorded path cell is translated by its own record. -/
theorem retargetAt_of_mem {σ : Site} {S : List PathCell} {s : EvalState} (hS : PathCells S s) {r : PathCell}
    (hr : r ∈ S) (c : NeedCell) : retargetAt σ S r.cell c = retargetCell σ r.visiting c := by
  obtain ⟨r', h, -, hv⟩ := recordAt?_of_mem hS hr
  unfold retargetAt
  rw [h]
  show retargetCell σ r'.visiting c = _
  rw [hv]

/-- A record names a cell of the heap. -/
theorem PathCells.lt {S : List PathCell} {s : EvalState} (hS : PathCells S s) {r : PathCell} (hr : r ∈ S) :
    r.cell < s.needs.size := by
  obtain ⟨c, hc, -⟩ := hS r hr
  exact valid_of_get hc

/-- An address outside the heap is no recorded path cell. -/
theorem recordAt?_of_ge {S : List PathCell} {s : EvalState} (hS : PathCells S s) {i : Nat}
    (hi : s.needs.size ≤ i) : recordAt? S i = none := by
  rw [recordAt?, List.find?_eq_none]
  intro r hr
  have := hS.lt hr
  simp only [beq_iff_eq]
  omega

/-- A path cell whose numbers the site keeps is its own translation. -/
theorem retargetCell_of_fixed {σ : Site} {visiting : List Nat} {c : NeedCell} (hm : visiting.map σ.addr = visiting)
    (hcs : c.suspension = .ready (pathValue visiting, 1))
    (hst : c.state = .suspended ∨ c.state = .completed (.ok (pathValue visiting, 1))) :
    retargetCell σ visiting c = c := by
  cases c with
  | mk susp st callable plan route callee receiver invocation =>
    simp only at hcs hst
    subst hcs
    unfold retargetCell
    rcases hst with rfl | rfl <;> simp [retargetState, hm]

/-- **Where the two relations agree**: when no recorded path names a cell the site moves, translating changes
    nothing, so `embedPaths` IS `embed` (every outermost materialization's path is empty). -/
theorem embedPaths_eq_embed_of_unmoved (ι : Insertion) (S : List PathCell) (s : EvalState) (hS : PathCells S s)
    (hfix : ∀ r ∈ S, ∀ x ∈ r.visiting, ι.site.addr x = x) : embedPaths ι S s = embed ι s := by
  have h : s.needs.mapIdx (retargetAt ι.site S) = s.needs := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_mapIdx]
    cases hi : s.needs[i]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.some.injEq]
      cases hr : recordAt? S i with
      | none => exact retargetAt_of_none hr c
      | some r =>
        have hmem := List.mem_of_find?_eq_some hr
        have hp := List.find?_some hr
        simp only [beq_iff_eq] at hp
        subst hp
        obtain ⟨c', hc', hcs, hst⟩ := hS r hmem
        rw [hi] at hc'
        injection hc' with hc'
        subst hc'
        rw [retargetAt_of_mem hS hmem]
        exact retargetCell_of_fixed ((map_addr_eq_self_iff _ _).2 (hfix r hmem)) hcs hst
  rw [embedPaths_eq, h]
  rfl

/-! ## 3. Birth: the record is created where `materializeVia` allocates its path cell -/

theorem mapIdx_push {α β : Type} (f : Nat → α → β) (xs : Array α) (x : α) :
    (xs.push x).mapIdx f = (xs.mapIdx f).push (f xs.size x) := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_mapIdx, Array.getElem?_push, Array.size_mapIdx]
  split <;> simp_all

/-- Appending a production cell appends its embedding (at or above the insertion). -/
theorem embedNeeds_push (ι : Insertion) (h : Array NeedCell) (c : NeedCell) (hb : ι.base ≤ h.size) :
    embedNeeds ι (h.push c) = (embedNeeds ι h).push (embedCell ι h.size c) := by
  apply Array.ext_getElem?
  intro j
  have hb' : ι.base ≤ (h.push c).size := by rw [Array.size_push]; omega
  simp only [embedNeeds_getElem? ι _ hb', embedNeeds_getElem? ι h hb, Array.getElem?_push, embedNeeds_size ι h hb]
  by_cases h1 : j < ι.base
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
  · by_cases h2 : j < ι.base + ι.cells.length
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2]
    · by_cases h3 : j = h.size + ι.cells.length
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega), ite_eq_left h3]
        have : j - ι.cells.length = h.size := by omega
        rw [this]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]

/-- The records of a heap and one record past it: the new record is the only one at its address. -/
theorem recordAt?_append_lt {S : List PathCell} {r : PathCell} {i : Nat} (h : i ≠ r.cell) :
    recordAt? (S ++ [r]) i = recordAt? S i := by
  unfold recordAt?
  rw [List.find?_append]
  cases hs : S.find? (fun r => r.cell == i) with
  | some x => rfl
  | none =>
    simp only [Option.none_or, List.find?_cons, List.find?_nil]
    have : (r.cell == i) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => h e.symm
    rw [this]

theorem recordAt?_append_new {S : List PathCell} {r : PathCell} (h : recordAt? S r.cell = none) :
    recordAt? (S ++ [r]) r.cell = some r := by
  unfold recordAt? at *
  rw [List.find?_append, h]
  simp

/-- The production cells `materializeVia` allocates for a lazy value `v` on the path `visiting`, as
    `RecursiveMapWholeRead.matAlloc` builds them: the Ready source, the Ready PATH and the application. -/
theorem matAlloc_needs (s : EvalState) (v : Result) (visiting : List Nat) :
    (matAlloc s v visiting).needs =
      ((s.needs.push { suspension := .ready (v, Result.valueCount v) }).push
        { suspension := .ready (pathValue visiting, 1) }).push
        { suspension := matSusp s.needs.size (s.needs.size + 1) } := rfl

/-- **BIRTH.** From a production state and its plan-side state with the private paths `S`, the plan side's own
    `materializeVia` allocation — over the SHIFTED value and the TRANSLATED visiting list, which is what the plan side
    holds there — is the embedding of production's allocation with ONE new record: the fresh path cell, at production
    address `s.needs.size + 1`, holding `visiting`. Its source is the shifted source and its application names the
    shifted source and path cells. Any visiting list: no address validity is asked of it. -/
theorem matAlloc_inserted (ι : Insertion) (S : List PathCell) (s : EvalState) (v : Result) (visiting : List Nat)
    (hb : ι.base ≤ s.needs.size) (hplan : ι.plan < ι.base) (hS : PathCells S s) :
    matAlloc (embedPaths ι S s) (shiftResult ι.site v) (visiting.map ι.site.addr) =
      embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting) := by
  have hsize := embedPaths_size ι S s hb
  have haddr : ∀ k, ι.site.addr (s.needs.size + k) = s.needs.size + ι.cells.length + k := by
    intro k
    rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + k by omega)]
    show s.needs.size + k + ι.cells.length = _
    omega
  have hL : matAlloc (embedPaths ι S s) (shiftResult ι.site v) (visiting.map ι.site.addr) =
      { embed ι s with needs := (matAlloc (embedPaths ι S s) (shiftResult ι.site v) (visiting.map ι.site.addr)).needs } :=
    rfl
  have hR : embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting) =
      { embed ι s with needs := (embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting)).needs } :=
    rfl
  have hneeds : (matAlloc (embedPaths ι S s) (shiftResult ι.site v) (visiting.map ι.site.addr)).needs =
      (embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting)).needs := ?_
  · rw [hL, hR, hneeds]
  rw [matAlloc_needs (embedPaths ι S s), show (embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting)).needs =
      embedNeeds ι ((matAlloc s v visiting).needs.mapIdx (retargetAt ι.site (S ++ [⟨s.needs.size + 1, visiting⟩]))) from rfl]
  -- the records at the old cells and at the three fresh ones
  have hold : s.needs.mapIdx (retargetAt ι.site (S ++ [⟨s.needs.size + 1, visiting⟩])) =
      s.needs.mapIdx (retargetAt ι.site S) := by
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_mapIdx]
    cases hi : s.needs[i]? with
    | none => rfl
    | some c =>
      have hlt : i < s.needs.size := valid_of_get hi
      simp only [Option.map_some, Option.some.injEq]
      unfold retargetAt
      rw [recordAt?_append_lt (show i ≠ (⟨s.needs.size + 1, visiting⟩ : PathCell).cell by simp; omega)]
  have hn : recordAt? (S ++ [⟨s.needs.size + 1, visiting⟩]) s.needs.size = none := by
    rw [recordAt?_append_lt (show s.needs.size ≠ (⟨s.needs.size + 1, visiting⟩ : PathCell).cell by simp)]
    exact recordAt?_of_ge hS (Nat.le_refl _)
  have hn1 : recordAt? (S ++ [⟨s.needs.size + 1, visiting⟩]) (s.needs.size + 1) = some ⟨s.needs.size + 1, visiting⟩ :=
    recordAt?_append_new (recordAt?_of_ge hS (Nat.le_succ _))
  have hn2 : recordAt? (S ++ [⟨s.needs.size + 1, visiting⟩]) (s.needs.size + 1 + 1) = none := by
    rw [recordAt?_append_lt (show s.needs.size + 1 + 1 ≠ (⟨s.needs.size + 1, visiting⟩ : PathCell).cell by simp)]
    exact recordAt?_of_ge hS (by omega)
  rw [matAlloc_needs s, mapIdx_push, mapIdx_push, mapIdx_push, hold]
  simp only [Array.size_push]
  have hm0 : (s.needs.mapIdx (retargetAt ι.site S)).size = s.needs.size := Array.size_mapIdx
  have hb0 : ι.base ≤ (s.needs.mapIdx (retargetAt ι.site S)).size := by rw [hm0]; exact hb
  rw [embedNeeds_push ι _ _ (by simp only [Array.size_push, hm0]; omega),
    embedNeeds_push ι _ _ (by simp only [Array.size_push, hm0]; omega), embedNeeds_push ι _ _ hb0]
  simp only [Array.size_push, hm0]
  have hE : embedNeeds ι (s.needs.mapIdx (retargetAt ι.site S)) = (embedPaths ι S s).needs := rfl
  rw [hE, hsize]
  have hp0 : ¬ ι.plan = s.needs.size := by omega
  have hp1 : ¬ ι.plan = s.needs.size + 1 := by omega
  have hp2 : ¬ ι.plan = s.needs.size + 1 + 1 := by omega
  unfold retargetAt
  rw [hn, hn1, hn2]
  simp only [embedCell, hp0, hp1, hp2, ↓reduceIte]
  simp only [shiftCell, retargetCell, retargetState, shiftSuspension, shiftCounted, shiftResult_pathValue,
    shiftNeedState, shiftPlan, Option.map_none, valueCount_shift, matSusp, shiftSourced, List.map_cons, List.map_nil]
  rw [show ι.site.addr s.needs.size = s.needs.size + ι.cells.length from by simpa using haddr 0,
    show ι.site.addr (s.needs.size + 1) = s.needs.size + ι.cells.length + 1 from haddr 1]
  rfl

/-- The allocation keeps every cell it does not add. -/
theorem matAlloc_getElem?_lt (s : EvalState) (v : Result) (visiting : List Nat) {i : Nat} (hi : i < s.needs.size) :
    (matAlloc s v visiting).needs[i]? = s.needs[i]? := by
  rw [matAlloc_needs]
  simp only [Array.getElem?_push, Array.size_push]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The allocation's records: the former ones and the fresh path cell. -/
theorem pathCells_matAlloc {S : List PathCell} {s : EvalState} (v : Result) (visiting : List Nat)
    (hS : PathCells S s) : PathCells (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting) := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨c, hc, hcs, hst⟩ := hS r hr
    exact ⟨c, by rw [matAlloc_getElem?_lt s v visiting (hS.lt hr), hc], hcs, hst⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    refine ⟨{ suspension := .ready (pathValue visiting, 1) }, ?_, rfl, .inl rfl⟩
    rw [matAlloc_needs]
    simp only [Array.getElem?_push, Array.size_push]
    simp

theorem frame_matAlloc {base plan : Nat} {s : EvalState} (v : Result) (visiting : List Nat)
    (hf : Frame base plan s) : Frame base plan (matAlloc s v visiting) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1, ?_, ?_⟩
  · rw [matAlloc_needs]; simp only [Array.size_push]; omega
  · rw [matAlloc_getElem?_lt s v visiting (by omega)]; exact h3

/-- **The relation is kept by the allocation, with the fresh path cell recorded.** -/
theorem insertedPaths_matAlloc (ι : Insertion) (S : List PathCell) (sp so : EvalState) (v : Result)
    (visiting : List Nat) (h : InsertedPaths ι S sp so) :
    InsertedPaths ι (S ++ [⟨so.needs.size + 1, visiting⟩])
      (matAlloc sp (shiftResult ι.site v) (visiting.map ι.site.addr)) (matAlloc so v visiting) := by
  obtain ⟨hf, hS, rfl⟩ := h
  exact ⟨frame_matAlloc v visiting hf, pathCells_matAlloc v visiting hS,
    matAlloc_inserted ι S so v visiting hf.2.1 hf.1 hS⟩

/-- A path value names no need address. -/
theorem pathValue_mentions (visiting : List Nat) (a : Nat) : ¬ Mentions (pathValue visiting) a := by
  intro m
  cases m with
  | list hx m =>
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
    cases m

/-- **PRIVATE AT BIRTH.** After production's allocation, from a state satisfying the whole-evaluator address
    invariant and a value inside its heap: every cell but the application, every recorded activation, cached value and
    alias cell holds only addresses below the path cell (they are valid in the heap that ends with the source cell),
    so none of them names the path cell; the application names exactly the source and the path, two different cells;
    and the path cell itself names no address. The path cell is a FRESH address: nothing that existed before the
    allocation can hold it. -/
theorem matAlloc_private (s : EvalState) (v : Result) (visiting : List Nat) (hinv : Inv s) (hv : RV s.needs v) :
    (∀ i c, (matAlloc s v visiting).needs[i]? = some c → i ≠ s.needs.size + 2 →
        CellV (s.needs.push { suspension := .ready (v, Result.valueCount v) }) c) ∧
      (matAlloc s v visiting).needs[s.needs.size + 2]? =
        some { suspension := matSusp s.needs.size (s.needs.size + 1) } ∧
      (∀ a, ¬ Mentions (pathValue visiting) a) ∧
      (∀ (i : Nat) (act : ParameterActivation), (matAlloc s v visiting).lexicalActivations[i]? = some act →
        ActV (s.needs.push { suspension := .ready (v, Result.valueCount v) }) act) ∧
      (∀ p ∈ (matAlloc s v visiting).zeroArgPropertyCache,
        CRV (s.needs.push { suspension := .ready (v, Result.valueCount v) }) p.2) ∧
      (∀ p ∈ (matAlloc s v visiting).aliasCells, p.2 < s.needs.size + 1) := by
  have g : s.needs.size ≤ (s.needs.push ({ suspension := .ready (v, Result.valueCount v) } : NeedCell)).size := by
    rw [Array.size_push]; omega
  refine ⟨?_, ?_, pathValue_mentions visiting, ?_, ?_, ?_⟩
  · intro i c hc hne
    rw [matAlloc_needs] at hc
    simp only [Array.getElem?_push, Array.size_push] at hc
    by_cases h2 : i = s.needs.size + 1 + 1
    · exact absurd h2 (by omega)
    · rw [ite_eq_right h2] at hc
      by_cases h1 : i = s.needs.size + 1
      · rw [ite_eq_left h1] at hc
        injection hc with hc
        subst hc
        exact ⟨fun a m => absurd m (pathValue_mentions visiting a), trivial, trivial, fun _ e => (nomatch e),
          fun _ e => (nomatch e)⟩
      · rw [ite_eq_right h1] at hc
        by_cases h0 : i = s.needs.size
        · rw [ite_eq_left h0] at hc
          injection hc with hc
          subst hc
          exact ⟨RV.mono g hv, trivial, trivial, fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
        · rw [ite_eq_right h0] at hc
          exact CellV.mono g (hinv.cells i c hc)
  · rw [matAlloc_needs]
    simp only [Array.getElem?_push, Array.size_push]
    simp
  · intro i act ha
    exact ActV.mono g (hinv.activations i act ha)
  · intro p hp
    exact CRV.mono g (hinv.cache p hp)
  · intro p hp
    have := hinv.aliasCells p hp
    omega

/-! ### The whole `materializeVia`, forward -/

mutual
  /-- `shiftResult` keeps whether a value is lazy. -/
  theorem isLazy_shift (σ : Site) : ∀ r : Result, (shiftResult σ r).isLazy = r.isLazy
    | .callRef _ => rfl
    | .argView _ => rfl
    | .sequenceValue rs => by
      rw [shiftResult, Result.isLazy, Result.isLazy, anyIsLazy_shift σ rs]
    | .listValue rs => by
      rw [shiftResult, Result.isLazy, Result.isLazy, anyIsLazy_shift σ rs]
    | .deferred _ => rfl
    | .pendingList _ => rfl
    | .atom _ => rfl
    | .str _ => rfl
    | .bool _ => rfl

  theorem anyIsLazy_shift (σ : Site) : ∀ rs : List Result, Result.anyIsLazy (shiftResults σ rs) = Result.anyIsLazy rs
    | [] => rfl
    | r :: rs => by
      rw [shiftResults, Result.anyIsLazy, Result.anyIsLazy, isLazy_shift σ r, anyIsLazy_shift σ rs]
end

/-- **`materializeVia` across the insertion, forward.** From a production state with the private paths `S`
    (`Frame` and the records path cells), when production's VALUE demand of its application completes with `o` in
    `t`, and the plan side's demand of ITS application — at the shifted address, from the plan-side state of
    production's allocation with the fresh path cell recorded (`matAlloc_inserted`) — answers `o` shifted and ends in
    the plan-side state of `t` with private paths `S'`: production's `materializeVia` answers `o`'s value, and the
    plan side's, over the shifted value and the TRANSLATED visiting list, answers that value shifted and ends in the
    plan-side state of `t`. Any visiting list. -/
theorem materializeVia_inserted (ι : Insertion) (S S' : List PathCell) (s t : EvalState) (v : Result)
    (visiting : List Nat) (demandp demando : Nat → EvalM CountedResult) (o : Except Error CountedResult)
    (hf : Frame ι.base ι.plan s) (hS : PathCells S s) (hlazy : v.isLazy = true)
    (ho : (demando (s.needs.size + 2)).runState (matAlloc s v visiting) = (o, t))
    (hp : (demandp (ι.site.addr (s.needs.size + 2))).runState
        (embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting)) =
      (shiftExcept (shiftCounted ι.site) o, embedPaths ι S' t)) :
    (materializeVia demando v visiting).runState s = (o.map Prod.fst, t) ∧
      (materializeVia demandp (shiftResult ι.site v) (visiting.map ι.site.addr)).runState (embedPaths ι S s) =
        (shiftExcept (shiftResult ι.site) (o.map Prod.fst), embedPaths ι S' t) := by
  have hb := hf.2.1
  have hsize := embedPaths_size ι S s hb
  have haddr : ι.site.addr (s.needs.size + 2) = (embedPaths ι S s).needs.size + 2 := by
    rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + 2 by omega), hsize]
    show s.needs.size + 2 + ι.cells.length = _
    omega
  refine ⟨?_, ?_⟩
  · rw [materializeVia_lazy_run demando v visiting s hlazy, map_run, ho]
    cases o <;> rfl
  · rw [materializeVia_lazy_run demandp _ _ _ (by rw [isLazy_shift]; exact hlazy), map_run,
      matAlloc_inserted ι S s v visiting hb hf.1 hS, ← haddr, hp]
    cases o <;> rfl

/-- A CONCRETE value is materialized by neither side, and its shift is concrete. -/
theorem materializeVia_concrete_inserted (σ : Site) (s sp : EvalState) (v : Result) (visiting : List Nat)
    (demandp demando : Nat → EvalM CountedResult) (hlazy : v.isLazy = false) :
    (materializeVia demando v visiting).runState s = (.ok v, s) ∧
      (materializeVia demandp (shiftResult σ v) (visiting.map σ.addr)).runState sp = (.ok (shiftResult σ v), sp) := by
  rw [KatLang.LazyCollections.materializeVia_concrete _ _ _ hlazy,
    KatLang.LazyCollections.materializeVia_concrete _ _ _ (by rw [isLazy_shift]; exact hlazy)]
  exact ⟨rfl, rfl⟩

/-! ## 4. Use: the application reads its path cell, and the read consults no recursive answer -/

/-- Every plan-side cell, by its address: below the insertion and above it the production cell embedded after its
    numbers are translated, in between the inserted cells. -/
theorem embedPaths_getElem? (ι : Insertion) (S : List PathCell) (s : EvalState) (hb : ι.base ≤ s.needs.size)
    (j : Nat) :
    (embedPaths ι S s).needs[j]? =
      if j < ι.base then (s.needs[j]?).map (fun c => embedCell ι j (retargetAt ι.site S j c))
      else if j < ι.base + ι.cells.length then ι.cells[j - ι.base]?
      else (s.needs[j - ι.cells.length]?).map
        (fun c => embedCell ι (j - ι.cells.length) (retargetAt ι.site S (j - ι.cells.length) c)) := by
  show (embedNeeds ι (retargetPaths ι.site S s).needs)[j]? = _
  rw [embedNeeds_getElem? ι _ (by rw [retargetPaths_size]; exact hb), retargetPaths_getElem?, retargetPaths_getElem?,
    Option.map_map, Option.map_map]
  rfl

/-- **A production write at one cell is the plan-side write at its shifted address**, whenever the written cell's
    plan-side image is the image's write. -/
theorem embedPaths_modify (ι : Insertion) (S : List PathCell) (s : EvalState) (hb : ι.base ≤ s.needs.size)
    (p : Nat) (f g : NeedCell → NeedCell)
    (hfg : ∀ c, s.needs[p]? = some c →
      embedCell ι p (retargetAt ι.site S p (f c)) = g (embedCell ι p (retargetAt ι.site S p c))) :
    embedPaths ι S { s with needs := s.needs.modify p f } =
      { embedPaths ι S s with needs := (embedPaths ι S s).needs.modify (ι.site.addr p) g } := by
  have hb' : ι.base ≤ (s.needs.modify p f).size := by rw [Array.size_modify]; exact hb
  have hn : (embedPaths ι S { s with needs := s.needs.modify p f }).needs =
      (embedPaths ι S s).needs.modify (ι.site.addr p) g := by
    apply Array.ext_getElem?
    intro j
    have e1 := embedPaths_getElem? ι S { s with needs := s.needs.modify p f } hb' j
    simp only at e1
    have e2 := embedPaths_getElem? ι S s hb j
    rw [e1, Array.getElem?_modify (xs := (embedPaths ι S s).needs), e2]
    have haddr : ι.site.addr p = if p < ι.base then p else p + ι.cells.length := rfl
    rw [haddr]
    by_cases h1 : j < ι.base
    · simp only [h1, ↓reduceIte]
      rw [Array.getElem?_modify (xs := s.needs)]
      by_cases hp : p = j
      · subst hp
        simp only [h1, ↓reduceIte]
        cases hc : s.needs[p]? with
        | none => rfl
        | some c => simp only [Option.map_some, hfg c hc]
      · have : ¬ (if p < ι.base then p else p + ι.cells.length) = j := by split <;> omega
        simp only [hp, this, ↓reduceIte]
    · by_cases h2 : j < ι.base + ι.cells.length
      · have : ¬ (if p < ι.base then p else p + ι.cells.length) = j := by split <;> omega
        simp only [h1, h2, this, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        rw [Array.getElem?_modify (xs := s.needs)]
        by_cases hp : p = j - ι.cells.length
        · subst hp
          have hj : (if j - ι.cells.length < ι.base then j - ι.cells.length
              else j - ι.cells.length + ι.cells.length) = j := by
            rw [ite_eq_right (by omega)]; omega
          simp only [hj, ↓reduceIte]
          cases hc : s.needs[j - ι.cells.length]? with
          | none => rfl
          | some c => simp only [Option.map_some, hfg c hc]
        · have : ¬ (if p < ι.base then p else p + ι.cells.length) = j := by split <;> omega
          simp only [hp, this, ↓reduceIte]
  have hL : embedPaths ι S { s with needs := s.needs.modify p f } =
      { embed ι s with needs := (embedPaths ι S { s with needs := s.needs.modify p f }).needs } := rfl
  rw [hL, hn]
  rfl

/-- Completing a cell completed with the same outcome changes nothing. -/
theorem markCompleted_of_completed (s : EvalState) (p : Nat) (c : NeedCell) (o : Except Error CountedResult)
    (hc : s.needs[p]? = some c) (hst : c.state = .completed o) : markCompleted s p o = s := by
  have h : s.needs.modify p (fun c => { c with state := .completed o }) = s.needs := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_modify]
    by_cases h : p = i
    · subst h
      rw [ite_eq_left rfl, hc]
      cases c
      simp only at hst
      subst hst
      rfl
    · rw [ite_eq_right h]
  unfold markCompleted
  rw [h]

theorem markCompleted_markEvaluating (s : EvalState) (p : Nat) (o : Except Error CountedResult) :
    markCompleted (markEvaluating s p) p o = markCompleted s p o := by
  unfold markCompleted markEvaluating
  have h : (s.needs.modify p (fun c => { c with state := .evaluating })).modify p (fun c => { c with state := .completed o }) =
      s.needs.modify p (fun c => { c with state := .completed o }) := by
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_modify]
    by_cases h : p = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, Option.map_map]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
  simp only [h]

/-- **THE READ OF A PATH CELL CONSULTS NOTHING.** The VALUE demand shell over a cell holding a Ready path value,
    unread or read, answers that value and leaves the cell completed with it, whatever the expression evaluator, the
    route and the recursive demand. -/
theorem step_path (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (s : EvalState) (p : Nat) (c : NeedCell) (visiting : List Nat)
    (hc : s.needs[p]? = some c) (hcs : c.suspension = .ready (pathValue visiting, 1))
    (hst : c.state = .suspended ∨ c.state = .completed (.ok (pathValue visiting, 1))) :
    (NeedDemand.step ev route demand p).runState s =
      (.ok (pathValue visiting, 1), markCompleted s p (.ok (pathValue visiting, 1))) := by
  rcases hst with hst | hst
  · rw [← markCompleted_markEvaluating]
    simp [NeedDemand.step, hc, hst, hcs, NeedDemand.suspendedValue, KatLang.evalAttempt, markCompleted,
      markEvaluating, EvalM.bind_runState, pathValue]
    rfl
  · rw [markCompleted_of_completed s p c _ hc hst]
    simp [NeedDemand.step, hc, hst, EvalM.bind_runState]
    rfl

/-- **THE PRIVATE PATH READ ACROSS THE INSERTION.** With the private paths `S`, the VALUE demand of a recorded path
    cell answers production's numbers on the production side and the TRANSLATED numbers at the shifted address on the
    plan side, whatever either side's evaluator, route and recursive demand. Both cells are left completed with their
    own payloads, and the states stay related with the same records. -/
theorem step_path_inserted (ι : Insertion) (S : List PathCell) (s : EvalState) (r : PathCell)
    (hb : ι.base ≤ s.needs.size) (hS : PathCells S s) (hr : r ∈ S)
    (evo evp : Expr → EvalCtx → ValEnv → EvalM CountedResult) (routeo routep : NeedPlan.Route)
    (demando demandp : Nat → EvalM CountedResult) :
    (NeedDemand.step evo routeo demando r.cell).runState s =
        (.ok (pathValue r.visiting, 1), markCompleted s r.cell (.ok (pathValue r.visiting, 1))) ∧
      (NeedDemand.step evp routep demandp (ι.site.addr r.cell)).runState (embedPaths ι S s) =
        (.ok (pathValue (r.visiting.map ι.site.addr), 1),
          embedPaths ι S (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))) ∧
      PathCells S (markCompleted s r.cell (.ok (pathValue r.visiting, 1))) := by
  obtain ⟨c, hc, hcs, hst⟩ := hS r hr
  refine ⟨step_path evo routeo demando s r.cell c r.visiting hc hcs hst, ?_, ?_⟩
  · have hcell : (embedPaths ι S s).needs[ι.site.addr r.cell]? =
        some (embedCell ι r.cell (retargetCell ι.site r.visiting c)) := by
      rw [embedPaths_shifted ι S s hb, hc, Option.map_some, retargetAt_of_mem hS hr]
    have hsusp : (embedCell ι r.cell (retargetCell ι.site r.visiting c)).suspension =
        .ready (pathValue (r.visiting.map ι.site.addr), 1) := by
      rw [KatLang.PlanAlgorithmBridge.embedCell_suspension]
      simp only [retargetCell, shiftSuspension, shiftCounted, shiftResult_pathValue]
    have hstate : (embedCell ι r.cell (retargetCell ι.site r.visiting c)).state = .suspended ∨
        (embedCell ι r.cell (retargetCell ι.site r.visiting c)).state =
          .completed (.ok (pathValue (r.visiting.map ι.site.addr), 1)) := by
      rw [KatLang.PlanAlgorithmBridge.embedCell_state]
      rcases hst with hst | hst
      · left; simp only [retargetCell, hst, retargetState, shiftNeedState]
      · right; simp only [retargetCell, hst, retargetState, shiftNeedState, shiftExcept, shiftCounted,
          shiftResult_pathValue]
    rw [step_path evp routep demandp _ _ _ _ hcell hsusp hstate]
    congr 1
    unfold markCompleted
    rw [embedPaths_modify ι S s hb r.cell (fun c => { c with state := .completed (.ok (pathValue r.visiting, 1)) })
      (fun c => { c with state := .completed (.ok (pathValue (r.visiting.map ι.site.addr), 1)) })]
    · intro c' _
      rw [retargetAt_of_mem hS hr, retargetAt_of_mem hS hr]
      unfold embedCell
      split <;> simp [retargetCell, retargetState, shiftCell, shiftNeedState, shiftExcept, shiftCounted,
        shiftResult_pathValue]
  · intro r' hr'
    obtain ⟨c', hc', hcs', hst'⟩ := hS r' hr'
    by_cases he : r.cell = r'.cell
    · have hv : r.visiting = r'.visiting := by
        rw [he, hc'] at hc
        injection hc with hc
        subst hc
        rw [hcs] at hcs'
        injection hcs' with hcs'
        injection hcs' with hcs'
        exact pathValue_injective hcs'
      refine ⟨{ c' with state := .completed (.ok (pathValue r'.visiting, 1)) }, ?_, hcs', .inr rfl⟩
      unfold markCompleted
      rw [Array.getElem?_modify, ite_eq_left he, hc', hv]
      rfl
    · refine ⟨c', ?_, hcs', hst'⟩
      unfold markCompleted
      rw [Array.getElem?_modify, ite_eq_right he, hc']

/-- **THE APPLICATION HANDS THE PATH CELL TO THE MATERIALIZER AS ITS SECOND ARGUMENT.** Whatever the recursive answer,
    the dispatch of the application `materializeVia` allocated over the source `n` and the path `n + 1` applies the
    internal builtin to those two cells as supplied arguments, in that order; the plan side's dispatch is the shifted
    call, over the shifted cells. -/
theorem application_dispatch (rec : EvalRec) (σ : Site) (n : Nat) :
    evalStep rec (.evalSuppliedCallCounted .none (.builtin .materializedBuiltin) [(n, none), (n + 1, none)]
        EvalCtx.empty [] "materialized value") =
      rec.applyBuiltinCountedResolved .materializedBuiltin
        [KatLang.RecursiveMapWholeRead.suppliedArg n none, KatLang.RecursiveMapWholeRead.suppliedArg (n + 1) none]
        EvalCtx.empty [] ∧
    shiftCall σ (.evalSuppliedCallCounted .none (.builtin .materializedBuiltin) [(n, none), (n + 1, none)]
        EvalCtx.empty [] "materialized value") =
      .evalSuppliedCallCounted .none (.builtin .materializedBuiltin) [(σ.addr n, none), (σ.addr (n + 1), none)]
        EvalCtx.empty [] "materialized value" :=
  ⟨rfl, rfl⟩

/-- **THE ONLY READ OF THE PATH ARGUMENT.** The materializer's body reads its SECOND argument's VALUE once, decodes it
    (`materializationPath`) and hands the visiting list to the position materialization only; the path cell's address
    is never stored and never returned. -/
theorem materialized_arm (rec : EvalRec) (source path : Nat) :
    evalStep rec (.applyBuiltinCounted .materializedBuiltin
        [KatLang.RecursiveMapWholeRead.suppliedArg source none, KatLang.RecursiveMapWholeRead.suppliedArg path none]
        EvalCtx.empty []) =
      withNestedMissingOutput (do
        let visiting := materializationPath
          (← rec.evalArgumentValue (KatLang.RecursiveMapWholeRead.suppliedArg path none) EvalCtx.empty [])
        let position := materializePosition rec.demandNeedRecursive visiting
        match ← rec.evalArgumentValue (KatLang.RecursiveMapWholeRead.suppliedArg source none) EvalCtx.empty [] with
        | .listValue items => do
            pure (Result.listValue (← items.mapM position), 1)
        | .pendingList candidates => do
            let concrete <- LazyList.discover rec.demandNeedRecursive
              (fun cell => position (.deferred cell)) none candidates
            pure (Result.listValue concrete, 1)
        | .sequenceValue items => do
            let concrete := Result.sequenceValue (<- items.mapM position)
            pure (concrete, Result.valueCount concrete)
        | value => pure (value, Result.valueCount value)) :=
  rfl

/-- The evaluator body of a cell's VALUE demand is the demand shell. -/
theorem evalStep_demandNeedRecursive (rec : EvalRec) (a : Nat) :
    evalStep rec (.demandNeedRecursive a) = NeedDemand.step (rec.evalSuppliedAt a) rec.planRoute rec.demandNeedRecursive a :=
  rfl

/-- The evaluator body of a supplied argument's VALUE read is its cell's VALUE demand. -/
theorem evalStep_argumentValue (rec : EvalRec) (arg : ResolvedArgumentAlgorithm) (p : Nat) (harg : arg.need? = some p)
    (ctx : EvalCtx) (env : ValEnv) :
    evalStep rec (.evalArgumentValueCounted arg ctx env) = rec.demandNeedRecursive p := by
  cases arg with
  | mk need? algorithm source? =>
    simp only at harg
    subst harg
    show (do return ← rec.demandNeedRecursive p : EvalM CountedResult) = _
    simp

/-- **THE CALL-SPECIFIC REPLY.** For EVERY pair of recursive answers, the evaluator body of the VALUE demand of a
    recorded path cell, run on production's call from production's state and on its shifted call from the plan-side
    state, answers production's numbers and the TRANSLATED numbers, and the states stay related with the same records.
    The former per-body obligation (`PlanAlgorithmBridge.BodyInserted`) relates the two answers by `shiftRet`, which
    keeps every number: that is this reply exactly when the site moves none of the path's numbers. -/
theorem pathRead_body_inserted (ι : Insertion) (S : List PathCell) (s : EvalState) (r : PathCell)
    (hb : ι.base ≤ s.needs.size) (hS : PathCells S s) (hr : r ∈ S) (recp reco : EvalRec) :
    (evalStep reco (.demandNeedRecursive r.cell)).runState s =
        (.ok (pathValue r.visiting, 1), markCompleted s r.cell (.ok (pathValue r.visiting, 1))) ∧
      (evalStep recp (shiftCall ι.site (.demandNeedRecursive r.cell))).runState (embedPaths ι S s) =
        (.ok (pathValue (r.visiting.map ι.site.addr), 1),
          embedPaths ι S (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))) ∧
      PathCells S (markCompleted s r.cell (.ok (pathValue r.visiting, 1))) ∧
      (shiftRet ι.site (.demandNeedRecursive r.cell) (pathValue r.visiting, 1) =
          (pathValue (r.visiting.map ι.site.addr), 1) ↔
        pathValue (r.visiting.map ι.site.addr) = pathValue r.visiting) := by
  obtain ⟨ho, hp, hS'⟩ := step_path_inserted ι S s r hb hS hr (reco.evalSuppliedAt r.cell)
    (recp.evalSuppliedAt (ι.site.addr r.cell)) reco.planRoute recp.planRoute reco.demandNeedRecursive
    recp.demandNeedRecursive
  refine ⟨ho, hp, hS', ?_⟩
  show (shiftResult ι.site (pathValue r.visiting), 1) = _ ↔ _
  rw [shiftResult_pathValue]
  constructor
  · intro h; injection h with h; exact h.symm
  · intro h; rw [h]

/-- A completed run of the core at some fuel is the production run. -/
theorem production_of_fuel' {c : EvalCall} {s : EvalState} (m : Nat) {r : Except Error c.Ret × EvalState}
    (h : (evalFuel m c).runState s = r) (hr : r.1 ≠ .error .fuelExhausted) :
    (evalUnbounded c).runState s = r := by
  have hc : Completes (evalFuel m c) s := (evalFuel_completes_iff m c s).2 (by rw [h]; exact hr)
  exact ((production_completes_iff c s r).2 ⟨m, h, hc⟩).1

/-- **THE PRODUCTION EVALUATOR'S PATH READS.** The production VALUE demand of a recorded path cell, and the production
    VALUE read of a supplied argument holding it — the application's second argument — answer production's numbers from
    production's state and the TRANSLATED numbers at the shifted address from the plan-side state; the states stay
    related with the same records. These are the call-specific replies a per-body pass over the relation with private
    paths takes for the two calls. -/
theorem pathRead_production (ι : Insertion) (S : List PathCell) (s : EvalState) (r : PathCell)
    (hb : ι.base ≤ s.needs.size) (hS : PathCells S s) (hr : r ∈ S) (src? : Option Expr) (ctx : EvalCtx)
    (env : ValEnv) :
    (evalUnbounded (.demandNeedRecursive r.cell)).runState s =
        (.ok (pathValue r.visiting, 1), markCompleted s r.cell (.ok (pathValue r.visiting, 1))) ∧
      (evalUnbounded (shiftCall ι.site (.demandNeedRecursive r.cell))).runState (embedPaths ι S s) =
        (.ok (pathValue (r.visiting.map ι.site.addr), 1),
          embedPaths ι S (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))) ∧
      (evalUnbounded (.evalArgumentValueCounted (KatLang.RecursiveMapWholeRead.suppliedArg r.cell src?) ctx env)).runState s =
        (.ok (pathValue r.visiting, 1), markCompleted s r.cell (.ok (pathValue r.visiting, 1))) ∧
      (evalUnbounded (shiftCall ι.site
          (.evalArgumentValueCounted (KatLang.RecursiveMapWholeRead.suppliedArg r.cell src?) ctx env))).runState
          (embedPaths ι S s) =
        (.ok (pathValue (r.visiting.map ι.site.addr), 1),
          embedPaths ι S (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))) := by
  have h1 : ∀ k, (evalFuel (k + 1) (.demandNeedRecursive r.cell)).runState s =
      (.ok (pathValue r.visiting, 1), markCompleted s r.cell (.ok (pathValue r.visiting, 1))) := by
    intro k
    have hb' := (pathRead_body_inserted ι S s r hb hS hr (evalFuel k) (evalFuel k)).1
    rw [evalFuel_succ, normalize_of_complete _ s (by rw [hb']; nofun), hb']
  have h2 : ∀ k, (evalFuel (k + 1) (shiftCall ι.site (.demandNeedRecursive r.cell))).runState (embedPaths ι S s) =
      (.ok (pathValue (r.visiting.map ι.site.addr), 1),
        embedPaths ι S (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))) := by
    intro k
    have hb' := (pathRead_body_inserted ι S s r hb hS hr (evalFuel k) (evalFuel k)).2.1
    rw [evalFuel_succ, normalize_of_complete _ _ (by rw [hb']; nofun), hb']
  have harg : ∀ (q : Nat) (u : EvalState) (o : Except Error CountedResult × EvalState),
      (∀ k, (evalFuel (k + 1) (.demandNeedRecursive q)).runState u = o) → o.1 ≠ .error .fuelExhausted →
      ∀ k, (evalFuel (k + 2) (.evalArgumentValueCounted (KatLang.RecursiveMapWholeRead.suppliedArg q src?)
        (shiftCtx ι.site ctx) (shiftValEnv ι.site env))).runState u = o ∧
        (evalFuel (k + 2) (.evalArgumentValueCounted (KatLang.RecursiveMapWholeRead.suppliedArg q src?) ctx env)).runState u = o := by
    intro q u o hq ho k
    have e1 := evalStep_argumentValue (evalFuel (k + 1)) (KatLang.RecursiveMapWholeRead.suppliedArg q src?) q rfl
      (shiftCtx ι.site ctx) (shiftValEnv ι.site env)
    have e2 := evalStep_argumentValue (evalFuel (k + 1)) (KatLang.RecursiveMapWholeRead.suppliedArg q src?) q rfl ctx env
    have hd : ((evalFuel (k + 1)).demandNeedRecursive q).runState u = o := hq k
    refine ⟨?_, ?_⟩
    · rw [evalFuel_succ, e1, normalize_of_complete _ _ (by rw [hd]; exact ho), hd]
    · rw [evalFuel_succ, e2, normalize_of_complete _ _ (by rw [hd]; exact ho), hd]
  refine ⟨production_of_fuel' 1 (h1 0) nofun, production_of_fuel' 1 (h2 0) nofun, ?_, ?_⟩
  · exact production_of_fuel' 2 (harg r.cell s _ h1 nofun 0).2 nofun
  · show (evalUnbounded (.evalArgumentValueCounted
        (KatLang.RecursiveMapWholeRead.suppliedArg (ι.site.addr r.cell) src?) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))).runState (embedPaths ι S s) = _
    exact production_of_fuel' 2 (harg (ι.site.addr r.cell) (embedPaths ι S s) _ h2 nofun 0).1 nofun

/-! ## 5. The recursion: the cycle check and the nested path -/

/-- The insertion map is injective, so membership of a shifted cell in a translated path is membership of the cell. -/
theorem contains_map_addr (σ : Site) (visiting : List Nat) (c : Nat) :
    (visiting.map σ.addr).contains (σ.addr c) = visiting.contains c := by
  induction visiting with
  | nil => rfl
  | cons x xs ih =>
    have hbeq : (σ.addr c == σ.addr x) = (c == x) := by
      by_cases h : c = x
      · subst h; simp
      · have hne : σ.addr c ≠ σ.addr x := fun e => h (σ.addr_injective e)
        rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 hne]
    simp only [List.map_cons, List.contains_cons, ih, hbeq]

/-- **THE CYCLE CHECK AGREES ACROSS THE INSERTION.** A deferred position is on production's path exactly when its
    shifted cell is on the translated path, and then both sides report the value's own cycle and change nothing. -/
theorem materializePosition_cycle_inserted (σ : Site) (demandp demando : Nat → EvalM CountedResult)
    (visiting : List Nat) (c : Nat) (sp so : EvalState) (h : visiting.contains c = true) :
    (materializePosition demando visiting (.deferred c)).runState so = (.error .demandCycle, so) ∧
      (materializePosition demandp (visiting.map σ.addr) (shiftResult σ (.deferred c))).runState sp =
        (.error .demandCycle, sp) := by
  have hp : (visiting.map σ.addr).contains (σ.addr c) = true := by rw [contains_map_addr]; exact h
  simp only [materializePosition, shiftResult, h, hp, ↓reduceIte]
  exact ⟨rfl, rfl⟩

/-- **THE NESTED PATH.** On a position not on the path, both sides read the position and materialize its value on
    the path extended by the position; the plan side's extended path is the TRANSLATION of production's, so the
    nested allocation records the next private path (`matAlloc_inserted` over `c :: visiting`). -/
theorem materializePosition_fresh_inserted (σ : Site) (demandp demando : Nat → EvalM CountedResult)
    (visiting : List Nat) (c : Nat) (h : visiting.contains c = false) :
    materializePosition demando visiting (.deferred c) =
        (do materializeVia demando (← forcePosition demando (.deferred c)) (c :: visiting)) ∧
      materializePosition demandp (visiting.map σ.addr) (shiftResult σ (.deferred c)) =
        (do materializeVia demandp (← forcePosition demandp (.deferred (σ.addr c))) ((c :: visiting).map σ.addr)) := by
  have hp : (visiting.map σ.addr).contains (σ.addr c) = false := by rw [contains_map_addr]; exact h
  simp only [materializePosition, shiftResult, h, hp, List.map_cons]
  exact ⟨rfl, rfl⟩

/-- **ONE POSITION OF A MATERIALIZATION ACROSS THE INSERTION, forward.** From a production state with the private
    paths `S`: when the position `c` is not on the path, production reads it to a lazy value `w`, and the plan side's
    read of the shifted position answers `w` shifted in the related state (private paths `S₁`), the nested
    materialization runs on both sides as `materializeVia_inserted` states, with the NESTED path cell recorded over
    `c :: visiting`. -/
theorem materializePosition_inserted (ι : Insertion) (S S₁ S' : List PathCell) (s s₁ t : EvalState)
    (visiting : List Nat) (c : Nat) (w : Result) (demandp demando : Nat → EvalM CountedResult)
    (o : Except Error CountedResult) (hfresh : visiting.contains c = false)
    (hpos : (forcePosition demando (.deferred c)).runState s = (.ok w, s₁))
    (hposp : (forcePosition demandp (.deferred (ι.site.addr c))).runState (embedPaths ι S s) =
      (.ok (shiftResult ι.site w), embedPaths ι S₁ s₁))
    (hf₁ : Frame ι.base ι.plan s₁) (hS₁ : PathCells S₁ s₁) (hlazy : w.isLazy = true)
    (ho : (demando (s₁.needs.size + 2)).runState (matAlloc s₁ w (c :: visiting)) = (o, t))
    (hp : (demandp (ι.site.addr (s₁.needs.size + 2))).runState
        (embedPaths ι (S₁ ++ [⟨s₁.needs.size + 1, c :: visiting⟩]) (matAlloc s₁ w (c :: visiting))) =
      (shiftExcept (shiftCounted ι.site) o, embedPaths ι S' t)) :
    (materializePosition demando visiting (.deferred c)).runState s = (o.map Prod.fst, t) ∧
      (materializePosition demandp (visiting.map ι.site.addr) (shiftResult ι.site (.deferred c))).runState
          (embedPaths ι S s) =
        (shiftExcept (shiftResult ι.site) (o.map Prod.fst), embedPaths ι S' t) := by
  obtain ⟨eo, ep⟩ := materializePosition_fresh_inserted ι.site demandp demando visiting c hfresh
  obtain ⟨vo, vp⟩ := materializeVia_inserted ι S₁ S' s₁ t w (c :: visiting) demandp demando o hf₁ hS₁ hlazy ho hp
  rw [eo, ep, bind_run, bind_run, hpos, hposp]
  exact ⟨vo, vp⟩

/-! ## 6. The comparison the relation recovers -/

/-- **WHICH HEAP COMPARISON THE RELATION RECOVERS.** At a NESTED allocation — a materialization inside a position
    `c` that the site moves — the fresh path cell witnesses failure of the former relation.
    Earlier records can already differ under ordinary insertion. The allocation adds one record to the comparison. -/
theorem nested_allocation_recovered (ι : Insertion) (S : List PathCell) (s : EvalState) (v : Result) (c : Nat)
    (visiting : List Nat) (hf : Frame ι.base ι.plan s) (hS : PathCells S s) (hmove : ι.site.addr c ≠ c) :
    ¬ Inserted ι (matAlloc (embedPaths ι S s) (shiftResult ι.site v) ((c :: visiting).map ι.site.addr))
        (matAlloc s v (c :: visiting)) ∧
      InsertedPaths ι (S ++ [⟨s.needs.size + 1, c :: visiting⟩])
        (matAlloc (embedPaths ι S s) (shiftResult ι.site v) ((c :: visiting).map ι.site.addr))
        (matAlloc s v (c :: visiting)) := by
  refine ⟨?_, frame_matAlloc v _ hf, pathCells_matAlloc v _ hS, matAlloc_inserted ι S s v _ hf.2.1 hf.1 hS⟩
  have hb := hf.2.1
  have hsize := embedPaths_size ι S s hb
  have haddr : ι.site.addr (s.needs.size + 1) = (embedPaths ι S s).needs.size + 1 := by
    rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + 1 by omega), hsize]
    show s.needs.size + 1 + ι.cells.length = _
    omega
  refine not_inserted_of_moved_path ι _ _ (s.needs.size + 1) (c :: visiting)
    { suspension := .ready (pathValue (c :: visiting), 1) }
    { suspension := .ready (pathValue ((c :: visiting).map ι.site.addr), 1) }
    (by rw [matAlloc_needs]; simp only [Array.size_push]; omega) ?_ rfl ?_ rfl ?_
  · rw [matAlloc_needs]
    simp only [Array.getElem?_push, Array.size_push]
    simp
  · rw [haddr, matAlloc_needs]
    simp only [Array.getElem?_push, Array.size_push]
    simp
  · intro h
    have := pathValue_injective h
    simp only [List.map_cons, List.cons.injEq] at this
    exact hmove this.1

/-- In ONE allocation the plan side keeps the numbers of the SOURCE and translates those of the PATH: what decides is
    the cell's role at its allocation, never its content (`matAlloc_inserted`). -/
theorem source_kept_path_translated (ι : Insertion) (S : List PathCell) (s : EvalState) (v : Result)
    (visiting : List Nat) (hf : Frame ι.base ι.plan s) (hS : PathCells S s) :
    (embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting)).needs[ι.site.addr s.needs.size]? =
        some { suspension := .ready (shiftResult ι.site v, Result.valueCount v) } ∧
      (embedPaths ι (S ++ [⟨s.needs.size + 1, visiting⟩]) (matAlloc s v visiting)).needs[ι.site.addr (s.needs.size + 1)]? =
        some { suspension := .ready (pathValue (visiting.map ι.site.addr), 1) } := by
  have hb := hf.2.1
  have hsize := embedPaths_size ι S s hb
  rw [← matAlloc_inserted ι S s v visiting hb hf.1 hS]
  have h0 : ι.site.addr s.needs.size = (embedPaths ι S s).needs.size := by
    rw [ι.site.addr_ge (show ι.base ≤ s.needs.size by omega), hsize]; rfl
  have h1 : ι.site.addr (s.needs.size + 1) = (embedPaths ι S s).needs.size + 1 := by
    rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + 1 by omega), hsize]
    show s.needs.size + 1 + ι.cells.length = _
    omega
  rw [h0, h1, matAlloc_needs]
  refine ⟨?_, ?_⟩
  · simp only [Array.getElem?_push, Array.size_push,
      show ¬ (embedPaths ι S s).needs.size = (embedPaths ι S s).needs.size + 1 + 1 by omega,
      show ¬ (embedPaths ι S s).needs.size = (embedPaths ι S s).needs.size + 1 by omega, ↓reduceIte, valueCount_shift]
  · simp only [Array.getElem?_push, Array.size_push]
    simp

/-! ## 7. The conclusion with private paths -/

/-- The bridges' conclusion with private paths: the outcome equation, and the final states in the relation with the
    supplied records `S`. The history premise for private origin is separate. -/
def BridgedPaths (ι : Insertion) (S : List PathCell) (plan prod : Except Error CountedResult × EvalState) : Prop :=
  plan.1 = shiftExcept (shiftCounted ι.site) prod.1 ∧ InsertedPaths ι S plan.2 prod.2

/-- With no record it IS the former conclusion (`PlanAlgorithmBridge.Bridged`), so every existing bridge concludes it. -/
theorem bridgedPaths_nil_iff (ι : Insertion) (plan prod : Except Error CountedResult × EvalState) :
    BridgedPaths ι [] plan prod ↔ KatLang.PlanAlgorithmBridge.Bridged ι plan prod := by
  unfold BridgedPaths KatLang.PlanAlgorithmBridge.Bridged
  rw [insertedPaths_nil_iff]

/-- When no recorded path names a moved cell it gives back the former conclusion. -/
theorem BridgedPaths.bridged_of_unmoved {ι : Insertion} {S : List PathCell}
    {plan prod : Except Error CountedResult × EvalState} (h : BridgedPaths ι S plan prod)
    (hfix : ∀ r ∈ S, ∀ x ∈ r.visiting, ι.site.addr x = x) : KatLang.PlanAlgorithmBridge.Bridged ι plan prod := by
  obtain ⟨ho, hf, hS, hs⟩ := h
  exact ⟨ho, hf, by rw [hs, embedPaths_eq_embed_of_unmoved ι S prod.2 hS hfix]⟩

/-! ## 8. Allocation provenance on a materializer prefix

The structural equation above can also be evaluated on counterfactual records. For use as a
private-path relation, index it by the entry state and the actual helper steps being compared.
The history is in reverse execution order. Only a lazy allocation introduces a record. Entering
its application and reading its argument carry the same records forward.
-/

inductive PathEvent where
  | allocate (before : EvalState) (value : Result) (visiting : List Nat)
  | enterApplication (path : Nat)
  | readArgument (path : Nat)

/-- The source and path are the adjacent, distinct cells installed by this record's allocator. -/
def OwnApplication (s : EvalState) (r : PathCell) (st : NeedState) : Prop :=
  ∃ app, s.needs[r.cell + 1]? = some app ∧
    app.suspension = matSusp (r.cell - 1) r.cell ∧ app.state = st

inductive PathHistory (entry : EvalState) : List PathEvent → List PathCell → EvalState → Prop where
  | start : PathHistory entry [] [] entry
  | allocate {events S s} (past : PathHistory entry events S s) (v : Result) (visiting : List Nat)
      (lazyValue : v.isLazy = true) (inv : Inv s) (valid : RV s.needs v)
      (privateSource : ∀ r ∈ S, ¬ Mentions v r.cell) :
      PathHistory entry (.allocate s v visiting :: events) (S ++ [⟨s.needs.size + 1, visiting⟩])
        (matAlloc s v visiting)
  | enter {events S s r} (past : PathHistory entry events S s) (record : r ∈ S)
      (app : OwnApplication s r .suspended) :
      PathHistory entry (.enterApplication r.cell :: events) S (markEvaluating s (r.cell + 1))
  | read {events S s r} (past : PathHistory entry (.enterApplication r.cell :: events) S s) (record : r ∈ S)
      (app : OwnApplication s r .evaluating) :
      PathHistory entry (.readArgument r.cell :: .enterApplication r.cell :: events) S (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))

/-- Every translated address has its own private allocation in this very prefix. The allocation's
    validity premises are exactly those of `matAlloc_private`, also for arbitrary visiting lists. -/
theorem PathHistory.birth {entry events S s} (history : PathHistory entry events S s) {r} (member : r ∈ S) :
    ∃ before v, PathEvent.allocate before v r.visiting ∈ events ∧ r.cell = before.needs.size + 1 ∧
      v.isLazy = true ∧ Inv before ∧ RV before.needs v := by
  induction history with
  | start => simp at member
  | allocate past v visiting lazyValue inv valid _ ih =>
    rcases List.mem_append.1 member with old | fresh
    · obtain ⟨b, w, event, h⟩ := ih old
      exact ⟨b, w, List.mem_cons_of_mem _ event, h⟩
    · obtain rfl := List.mem_singleton.1 fresh
      exact ⟨_, v, List.mem_cons_self, rfl, lazyValue, inv, valid⟩
  | enter _ _ _ ih | read _ _ _ ih =>
    obtain ⟨b, w, event, h⟩ := ih member
    exact ⟨b, w, List.mem_cons_of_mem _ event, h⟩

/-- Heap insertion justified by the specified helper history from a fixed entry state. -/
def PrivateInsertion (ι : Insertion) (entry : EvalState) (events : List PathEvent)
    (S : List PathCell) (sp so : EvalState) : Prop :=
  PathHistory entry events S so ∧ InsertedPaths ι S sp so

/-- In particular, even a later allocation or read cannot register a pre-existing host data cell. -/
theorem PathHistory.entry_bounds {entry events S s} (history : PathHistory entry events S s) :
    entry.needs.size ≤ s.needs.size ∧ ∀ r ∈ S, entry.needs.size < r.cell := by
  induction history with
  | start => simp
  | allocate past v visiting _ _ _ _ ih =>
    refine ⟨by rw [matAlloc_needs]; simp only [Array.size_push]; omega, ?_⟩
    intro r hr
    rcases List.mem_append.1 hr with old | fresh
    · exact ih.2 r old
    · obtain rfl := List.mem_singleton.1 fresh
      exact Nat.lt_succ_of_le ih.1
  | enter _ _ _ ih => simpa [markEvaluating] using ih
  | read _ _ _ ih => simpa [markCompleted] using ih

theorem private_start (ι : Insertion) (s : EvalState) (frame : Frame ι.base ι.plan s) :
    PrivateInsertion ι s [] [] (embed ι s) s :=
  ⟨.start, (insertedPaths_nil_iff ..).2 ⟨frame, rfl⟩⟩

theorem PrivateInsertion.allocate {ι entry events S sp so} (h : PrivateInsertion ι entry events S sp so)
    (v : Result) (visiting : List Nat) (lazyValue : v.isLazy = true) (inv : Inv so) (valid : RV so.needs v)
    (privateSource : ∀ r ∈ S, ¬ Mentions v r.cell) :
    PrivateInsertion ι entry (.allocate so v visiting :: events) (S ++ [⟨so.needs.size + 1, visiting⟩])
      (matAlloc sp (shiftResult ι.site v) (visiting.map ι.site.addr)) (matAlloc so v visiting) :=
  ⟨h.1.allocate v visiting lazyValue inv valid privateSource, insertedPaths_matAlloc ι S sp so v visiting h.2⟩

/-- At a fresh deferred position, expose the *actual next recursive demand* on both routes.
    Its entry has the new allocation record before either oracle answers. The history at the
    end of the position read, and the relationship between the incoming visiting lists, are
    premises: the source of a host-provided numeric list does not supply either fact. -/
theorem PrivateInsertion.positionDemand {ι entry events S sp so} (h : PrivateInsertion ι entry events S sp so)
    (beforePlan beforeProd : EvalState) (demandPlan demandProd : Nat → EvalM CountedResult) (c : Nat) (visiting : List Nat)
    (v : Result) (fresh : visiting.contains c = false)
    (readProd : (forcePosition demandProd (.deferred c)).runState beforeProd = (.ok v, so))
    (readPlan : (forcePosition demandPlan (.deferred (ι.site.addr c))).runState beforePlan = (.ok (shiftResult ι.site v), sp))
    (lazyValue : v.isLazy = true) (inv : Inv so) (valid : RV so.needs v)
    (privateSource : ∀ r ∈ S, ¬ Mentions v r.cell) :
    let path := c :: visiting
    let prodEntry := matAlloc so v path
    let planEntry := matAlloc sp (shiftResult ι.site v) (path.map ι.site.addr)
    (materializePosition demandProd visiting (.deferred c)).runState beforeProd =
        (Prod.fst <$> demandProd (so.needs.size + 2)).runState prodEntry ∧
      (materializePosition demandPlan (visiting.map ι.site.addr) (.deferred (ι.site.addr c))).runState beforePlan =
        (Prod.fst <$> demandPlan (sp.needs.size + 2)).runState planEntry ∧
      PrivateInsertion ι entry (.allocate so v path :: events) (S ++ [⟨so.needs.size + 1, path⟩])
        planEntry prodEntry := by
  obtain ⟨eo, ep⟩ := materializePosition_fresh_inserted ι.site demandPlan demandProd visiting c fresh
  change materializePosition demandPlan _ (.deferred (ι.site.addr c)) = _ at ep
  dsimp only
  rw [eo, ep, bind_run, bind_run, readProd, readPlan]
  exact ⟨materializeVia_lazy_run _ _ _ _ lazyValue,
    materializeVia_lazy_run _ _ _ _ (by rw [isLazy_shift]; exact lazyValue),
    h.allocate v _ lazyValue inv valid privateSource⟩

private theorem frame_write_state {base plan s} (frame : Frame base plan s) (a : Nat) (st : NeedState) :
    Frame base plan { s with needs := s.needs.modify a (fun c => { c with state := st }) } := by
  refine ⟨frame.1, by simpa using frame.2.1, ?_⟩
  simp only [Array.getElem?_modify]
  split
  · cases h : s.needs[plan]? with
    | none => rfl
    | some c => simpa [h] using frame.2.2
  · exact frame.2.2

/-- The application's demand marks its own cell evaluating before dispatch. The write keeps the
    path record throughout the dispatch and the entry to the builtin's argument read. -/
theorem PrivateInsertion.enter {ι entry events S sp so r} (h : PrivateInsertion ι entry events S sp so)
    (member : r ∈ S) (app : OwnApplication so r .suspended) :
    PrivateInsertion ι entry (.enterApplication r.cell :: events) S
      (markEvaluating sp (ι.site.addr (r.cell + 1))) (markEvaluating so (r.cell + 1)) := by
  obtain ⟨history, frame, cells, rfl⟩ := h
  have entered := history.enter member app
  obtain ⟨a, ha, hsusp, -⟩ := app
  have different : ∀ q ∈ S, r.cell + 1 ≠ q.cell := by
    intro q hq eq
    obtain ⟨c, hc, hcs, -⟩ := cells q hq
    rw [← eq, ha] at hc
    cases Option.some.inj hc
    rw [hsusp] at hcs
    contradiction
  have noRecord : recordAt? S (r.cell + 1) = none := by
    apply List.find?_eq_none.2
    intro q hq
    simp [Ne.symm (different q hq)]
  refine ⟨entered, frame_write_state frame _ _, ?_, ?_⟩
  · intro q hq
    obtain ⟨c, hc, tail⟩ := cells q hq
    exact ⟨c, by simp [markEvaluating, Array.getElem?_modify, different q hq, hc], tail⟩
  · symm
    apply embedPaths_modify ι S so frame.2.1
    intro c _
    rw [retargetAt_of_none noRecord, retargetAt_of_none noRecord]
    unfold embedCell
    split <;> rfl

/-- Actual production supplied-argument reads immediately after entering their owner.
    Both return their own numeric payload and preserve the record's allocation history. -/
theorem PrivateInsertion.readArgument {ι entry events S sp so r}
    (h : PrivateInsertion ι entry (.enterApplication r.cell :: events) S sp so)
    (member : r ∈ S) (app : OwnApplication so r .evaluating) :
    let c := EvalCall.evalArgumentValueCounted (KatLang.RecursiveMapWholeRead.suppliedArg r.cell none) EvalCtx.empty []
    let o := (evalUnbounded c).runState so
    let p := (evalUnbounded (shiftCall ι.site c)).runState sp
    o.1 = .ok (pathValue r.visiting, 1) ∧ p.1 = .ok (pathValue (r.visiting.map ι.site.addr), 1) ∧
      PrivateInsertion ι entry (.readArgument r.cell :: .enterApplication r.cell :: events) S p.2 o.2 := by
  obtain ⟨history, frame, cells, rfl⟩ := h
  obtain ⟨-, -, ho, hp⟩ := pathRead_production ι S so r frame.2.1 cells member none EvalCtx.empty []
  dsimp only
  rw [ho, hp]
  exact ⟨rfl, rfl, history.read member app, frame_write_state frame _ _,
    (pathRead_body_inserted ι S so r frame.2.1 cells member evalUnbounded evalUnbounded).2.2.1, rfl⟩

end KatLang.HeapInsertionPrivatePaths
