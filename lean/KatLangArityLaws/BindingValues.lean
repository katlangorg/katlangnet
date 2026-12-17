import KatLangArityLaws.CallbackEvaluation
import KatLangArityLaws.CanonicalValues

open KatLang KatLang.EvaluatorCore
open KatLang.RepeatedSpread (settled settled_run production_is_settled)
open KatLang.CallbackEvaluation (counted readyCell withReady ready_allocation)

/-!
# Paper values in production cells (Q-66 item 1, December 2026)

The arity algebra (`CoreArityAlgebra`) binds names to VALUES. The production binder binds them to the ADDRESSES of
need cells. This module relates the two. It says which production value a paper value is, when a cell holds it,
and what the production VALUE demand of such a cell returns and changes. `BindingResults.lean` uses it to compare
the two binders. Ledger row E-9.

* § 1, VALUES. `result` embeds a paper value into `Result`, constructor by constructor. It is injective
  (`result_injective`), so no boundary is confused with another: `[v]` is never `v`, and `()` is never `[]`. It
  commutes with normalization (`normalize_result`), with collection (`result_collect`), with ordinary capture
  (`result_capture`) and with the one-level item view (`items_result`). It keeps the emitted count
  (`valueCount_result`).
  THE CANONICAL DOMAIN. A paper value is canonical when `CoreArityAlgebra.normalize` leaves it unchanged, and
  that is exactly when its production value is canonical (`canon_result_iff`). Every value of a run is canonical
  (ledger row E-25). A noncanonical paper value such as `seq [atom 5]` still has an image, the raw
  `sequenceValue [atom 5]`. That image is not `5`, and no run yields it. The laws
  below need no canonicality premise, so they hold for such a raw value too, but then they describe a heap that
  only a hand-made state has.
* § 2, CELLS. `Denotes heap a v`: the cell at `a` holds the paper value `v`. It is a Ready cell over that value, or
  a collector cell over earlier cells that hold the items of a list. Either may have been read before. This is
  the heap invariant of the correspondence. § 4 discharges it for the cells `readyNeed` allocates
  (`ready_denotes`).
* § 3, READING. `demand_denotes`: the production demand of such a cell returns the value with its count, and
  changes only which cells are completed. `Reads` is that relation between the states, and it is all that
  reading can do: no allocation, no other field, and no cell the read value does not reach.
  `demand_again` is the reuse: a second demand returns the memo and changes nothing.

Not represented: strings, Booleans, call references, argument views and lazy list positions, which the paper
has no constructor for, and suspended computations, which are no values. Nothing here concerns C#.
-/

namespace KatLang.BindingResults

open CoreArityAlgebra (Val Pat Supply)

/-! ## 1. A paper value as a production value -/

mutual
/-- The production value a paper value is. -/
def result : Val → Result
  | .atom n => .atom n
  | .seq xs => .sequenceValue (results xs)
  | .list xs => .listValue (results xs)

def results : List Val → List Result
  | [] => []
  | x :: xs => result x :: results xs
end

theorem results_eq : ∀ xs : List Val, results xs = xs.map result
  | [] => rfl
  | x :: xs => by rw [results, results_eq xs]; rfl

theorem result_seq (xs : List Val) : result (.seq xs) = .sequenceValue (xs.map result) := by
  rw [result, results_eq]
theorem result_list (xs : List Val) : result (.list xs) = .listValue (xs.map result) := by
  rw [result, results_eq]

mutual
/-- **The embedding is faithful**: different paper values are different production values. -/
theorem result_injective : ∀ {v w : Val}, result v = result w → v = w
  | .atom _, .atom _, h => by cases h; rfl
  | .seq xs, .seq ys, h => by rw [results_injective (Result.sequenceValue.inj h)]
  | .list xs, .list ys, h => by rw [results_injective (Result.listValue.inj h)]
  | .atom _, .seq _, h => by cases h
  | .atom _, .list _, h => by cases h
  | .seq _, .atom _, h => by cases h
  | .seq _, .list _, h => by cases h
  | .list _, .atom _, h => by cases h
  | .list _, .seq _, h => by cases h

theorem results_injective : ∀ {xs ys : List Val}, results xs = results ys → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [results, results] at h
    rw [result_injective (List.cons.inj h).1, results_injective (List.cons.inj h).2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
end

/-- The emitted count of a paper value at a value boundary: `()` emits nothing and every other value is one. -/
def emitted : Val → Nat
  | .seq [] => 0
  | _ => 1

theorem valueCount_result (v : Val) : Result.valueCount (result v) = emitted v := by
  cases v with
  | atom n => rfl
  | seq xs => cases xs <;> rfl
  | list xs => cases xs <;> rfl

/-- The paper's item view is production's one-level view, which spread, selection and the collection builtins
    share. -/
theorem items_result (v : Val) : (result v).projectionItems = (CoreArityAlgebra.items v).map result := by
  cases v with
  | atom n => rfl
  | seq xs => rw [result_seq]; rfl
  | list xs => rw [result_list]; rfl

/-- A collected supply is the exact production list of its items, whatever their number. -/
theorem result_collect (xs : Supply) :
    result (CoreArityAlgebra.collect xs) = collectSegment (xs.map result) := result_list xs

mutual
theorem normalize_result : ∀ v : Val, (result v).normalize = result (CoreArityAlgebra.normalize v)
  | .atom n => by simp [result, Result.normalize, CoreArityAlgebra.normalize]
  | .list xs => by
    simp only [result, Result.normalize, CoreArityAlgebra.normalize]
    rw [normalize_results xs]
  | .seq xs => by
    simp only [result, Result.normalize, CoreArityAlgebra.normalize]
    rw [normalize_results xs]
    rcases CoreArityAlgebra.normalizeList xs with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> rfl

theorem normalize_results : ∀ xs : List Val,
    (results xs).map Result.normalize = results (CoreArityAlgebra.normalizeList xs)
  | [] => rfl
  | x :: xs => by
    simp only [results, List.map_cons, CoreArityAlgebra.normalizeList]
    rw [normalize_result x, normalize_results xs]
end

/-- The paper's ordinary capture is production's. -/
theorem result_capture (xs : Supply) :
    result (CoreArityAlgebra.capture xs) = (Result.sequenceValue (xs.map result)).normalize := by
  rw [CoreArityAlgebra.capture, ← normalize_result, result_seq]

/-- **THE CANONICAL DOMAIN**: a paper value is canonical exactly when its production value is. By ledger row E-25
    every value a run computes from canonical inputs is canonical, so the others have no reachable counterpart. -/
theorem canon_result_iff (v : Val) :
    CanonicalValues.Canon (result v) ↔ CoreArityAlgebra.normalize v = v := by
  unfold CanonicalValues.Canon
  rw [normalize_result]
  exact ⟨fun h => result_injective h, fun h => congrArg result h⟩

/-- The production value of a paper value, with its emitted count: what its Ready cell is supplied with. -/
def value (v : Val) : CountedResult := counted (result v)

theorem value_injective {v w : Val} (h : value v = value w) : v = w := result_injective (congrArg Prod.fst h)

theorem value_collect (xs : Supply) :
    value (CoreArityAlgebra.collect xs) = makeCollectionListResult (xs.map result) := by
  show counted (result (.list xs)) = _
  rw [result_list]; cases xs <;> rfl

/-! ## 2. A cell that holds a paper value -/

/-- The cell is unread, or a completed read of it gave `v`. -/
def Open (cell : NeedCell) (v : Val) : Prop :=
  cell.state = .suspended ∨ cell.state = .completed (.ok (value v))

/-- **THE CELL AT `a` HOLDS THE PAPER VALUE `v`**, read or unread. It is a Ready cell over that value, or a
    collector cell whose slice lists cells allocated before it that hold the items of the list `v`. One address
    may occur in many slices and many times in one slice. -/
inductive Denotes (heap : Array NeedCell) : Nat → Val → Prop
  | ready {a : Nat} {v : Val} {cell : NeedCell} (present : heap[a]? = some cell)
      (holds : cell.suspension = .ready (value v)) (isOpen : Open cell v) : Denotes heap a v
  | collector {a : Nat} {cell : NeedCell} (items : List (Nat × Val)) (present : heap[a]? = some cell)
      (slice : cell.suspension = .collector (items.map Prod.fst))
      (isOpen : Open cell (CoreArityAlgebra.collect (items.map Prod.snd)))
      (earlier : ∀ p ∈ items, p.1 < a) (hold : ∀ p ∈ items, Denotes heap p.1 p.2) :
      Denotes heap a (CoreArityAlgebra.collect (items.map Prod.snd))

namespace Denotes

theorem cell {heap : Array NeedCell} {a : Nat} {v : Val} (h : Denotes heap a v) :
    ∃ cell, heap[a]? = some cell ∧ Open cell v := by
  cases h with
  | ready hc _ ho => exact ⟨_, hc, ho⟩
  | collector _ hc _ ho => exact ⟨_, hc, ho⟩

theorem valid {heap : Array NeedCell} {a : Nat} {v : Val} (h : Denotes heap a v) : a < heap.size := by
  obtain ⟨cell, hc, _⟩ := h.cell
  exact (Array.getElem?_eq_some_iff.mp hc).1

/-- The relation looks at no cell after `a`, and only at the suspension and the completion of each cell. -/
theorem congr {heap heap' : Array NeedCell} {a : Nat} {v : Val} (h : Denotes heap a v)
    (hsame : ∀ b ≤ a, ∀ cell w, heap[b]? = some cell → Open cell w → Denotes heap b w →
      ∃ cell', heap'[b]? = some cell' ∧ cell'.suspension = cell.suspension ∧ Open cell' w) :
    Denotes heap' a v := by
  induction h with
  | @ready a v cell hc hs ho =>
    obtain ⟨cell', hc', hs', ho'⟩ := hsame a (Nat.le_refl _) cell v hc ho (.ready hc hs ho)
    exact .ready hc' (hs'.trans hs) ho'
  | @collector a cell items hc hs ho hlt hall ih =>
    obtain ⟨cell', hc', hs', ho'⟩ := hsame a (Nat.le_refl _) cell _ hc ho (.collector items hc hs ho hlt hall)
    exact .collector items hc' (hs'.trans hs) ho' hlt fun p hp =>
      ih p hp fun b hb => hsame b (Nat.le_trans hb (Nat.le_of_lt (hlt p hp)))

/-- Allocating further cells changes nothing. -/
theorem push {heap : Array NeedCell} {a : Nat} {v : Val} (h : Denotes heap a v) (cells : Array NeedCell) :
    Denotes (heap ++ cells) a v :=
  h.congr fun b hb cell w hc ho _ =>
    ⟨cell, by rw [Array.getElem?_append_left (Nat.lt_of_le_of_lt hb h.valid)]; exact hc, rfl, ho⟩

private theorem pairs_eq : ∀ {xs ys : List (Nat × Val)}, xs.map Prod.fst = ys.map Prod.fst →
    (∀ p ∈ xs, ∀ q ∈ ys, p.1 = q.1 → p.2 = q.2) → xs.map Prod.snd = ys.map Prod.snd
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, hall => by
    simp only [List.map_cons] at h ⊢
    rw [hall x List.mem_cons_self y List.mem_cons_self (List.cons.inj h).1,
      pairs_eq (List.cons.inj h).2 fun p hp q hq => hall p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)]

/-- A cell holds at most one paper value. -/
theorem unique {heap : Array NeedCell} {a : Nat} {v w : Val} (h : Denotes heap a v) (k : Denotes heap a w) :
    v = w := by
  induction h generalizing w with
  | ready hc hs _ =>
    cases k with
    | ready hc' hs' _ =>
      cases hc.symm.trans hc'
      exact value_injective (NeedSuspension.ready.inj (hs.symm.trans hs'))
    | collector _ hc' hs' _ _ _ =>
      cases hc.symm.trans hc'
      cases hs.symm.trans hs'
  | collector items hc hs _ _ _ ih =>
    cases k with
    | ready hc' hs' _ =>
      cases hc.symm.trans hc'
      cases hs.symm.trans hs'
    | collector items' hc' hs' _ _ hall' =>
      cases hc.symm.trans hc'
      exact congrArg CoreArityAlgebra.collect (pairs_eq (NeedSuspension.collector.inj (hs.symm.trans hs'))
        fun p hp q hq he => ih p hp (he ▸ hall' q hq))

end Denotes

/-- The cell at `a` is completed with the paper value `v`. -/
def Done (heap : Array NeedCell) (a : Nat) (v : Val) : Prop :=
  ∃ cell, heap[a]? = some cell ∧ cell.state = .completed (.ok (value v))

/-- The cells a read of `a` can reach: `a` itself and, through a collector's slice, the cells it collected. -/
inductive Reaches (heap : Array NeedCell) : Nat → Nat → Prop
  | self (a : Nat) : Reaches heap a a
  | item {a b c : Nat} {cell : NeedCell} {slice : List Nat} (present : heap[a]? = some cell)
      (collects : cell.suspension = .collector slice) (member : b ∈ slice) (further : Reaches heap b c) :
      Reaches heap a c

/-! ## 3. Reading a cell through the production demand -/

/-- The cell after its completed read gave `v`. -/
def completed (cell : NeedCell) (v : Val) : NeedCell := { cell with state := .completed (.ok (value v)) }

/-- What reading cells can do to a heap: an unread cell that held `v` may now be completed with `v`. Nothing is
    allocated, and every other cell is the same cell. -/
def HeapReads (heap heap' : Array NeedCell) : Prop :=
  heap'.size = heap.size ∧ ∀ b : Nat, heap'[b]? = heap[b]? ∨
    ∃ cell v, heap[b]? = some cell ∧ cell.state = .suspended ∧ Denotes heap b v ∧
      heap'[b]? = some (completed cell v)

/-- **What reading cells can do to a state**: `HeapReads` on its cells, and nothing to any other field. -/
def Reads (s t : EvalState) : Prop := t = { s with needs := t.needs } ∧ HeapReads s.needs t.needs

theorem open_of_completed (cell : NeedCell) (v : Val) : Open (completed cell v) v := .inr rfl

namespace HeapReads

theorem refl (heap : Array NeedCell) : HeapReads heap heap := ⟨rfl, fun _ => .inl rfl⟩

/-- Reading keeps what every cell holds. -/
theorem denotes {heap heap' : Array NeedCell} (h : HeapReads heap heap') {a : Nat} {v : Val}
    (hv : Denotes heap a v) : Denotes heap' a v := by
  refine hv.congr fun b _ cell w hc ho hw => ?_
  rcases h.2 b with he | ⟨cell', w', hc', _, hw', he⟩
  · exact ⟨cell, he.trans hc, rfl, ho⟩
  · cases hc.symm.trans hc'
    cases hw.unique hw'
    exact ⟨_, he, rfl, open_of_completed _ _⟩

/-- ... and adds nothing: what a cell holds afterwards it held before. -/
theorem denotes_before {heap heap' : Array NeedCell} (h : HeapReads heap heap') {a : Nat} {v : Val}
    (hv : Denotes heap' a v) : Denotes heap a v := by
  have back : ∀ {b : Nat} {cell' : NeedCell} {w : Val}, heap'[b]? = some cell' → Open cell' w →
      ∃ cell, heap[b]? = some cell ∧ cell.suspension = cell'.suspension ∧ Open cell w := by
    intro b cell' w hc' ho
    rcases h.2 b with he | ⟨cell, w', hc, hs, _, he⟩
    · exact ⟨cell', he ▸ hc', rfl, ho⟩
    · cases hc'.symm.trans he
      exact ⟨cell, hc, rfl, .inl hs⟩
  induction hv with
  | ready hc hs ho =>
    obtain ⟨cell, hc', hs', ho'⟩ := back hc ho
    exact .ready hc' (hs'.trans hs) ho'
  | collector items hc hs ho hlt _ ih =>
    obtain ⟨cell, hc', hs', ho'⟩ := back hc ho
    exact .collector items hc' (hs'.trans hs) ho' hlt ih

theorem done {heap heap' : Array NeedCell} (h : HeapReads heap heap') {a : Nat} {v : Val}
    (hv : Done heap a v) : Done heap' a v := by
  obtain ⟨cell, hc, hs⟩ := hv
  rcases h.2 a with he | ⟨cell', _, hc', hs', _, _⟩
  · exact ⟨cell, he.trans hc, hs⟩
  · cases hc.symm.trans hc'
    cases hs.symm.trans hs'

theorem suspension {heap heap' : Array NeedCell} (h : HeapReads heap heap') (b : Nat) :
    (heap'[b]?).map NeedCell.suspension = (heap[b]?).map NeedCell.suspension := by
  rcases h.2 b with he | ⟨cell, v, hc, _, _, he⟩
  · rw [he]
  · rw [he, hc]; rfl

theorem trans {heap heap' heap'' : Array NeedCell} (h : HeapReads heap heap') (k : HeapReads heap' heap'') :
    HeapReads heap heap'' := by
  refine ⟨k.1.trans h.1, fun b => ?_⟩
  rcases h.2 b with he | ⟨cell, v, hc, hs, hv, he⟩
  · rcases k.2 b with ke | ⟨cell, v, hc, hs, hv, ke⟩
    · exact .inl (ke.trans he)
    · exact .inr ⟨cell, v, he ▸ hc, hs, h.denotes_before hv, ke⟩
  · rcases k.2 b with ke | ⟨cell', _, hc', hs', _, _⟩
    · exact .inr ⟨cell, v, hc, hs, hv, ke.trans he⟩
    · cases hc'.symm.trans he
      cases hs'

end HeapReads

namespace Reads

theorem refl (s : EvalState) : Reads s s := ⟨rfl, .refl _⟩

theorem trans {s t u : EvalState} (h : Reads s t) (k : Reads t u) : Reads s u :=
  ⟨by rw [k.1, h.1], h.2.trans k.2⟩

theorem denotes {s t : EvalState} (h : Reads s t) {a : Nat} {v : Val} (hv : Denotes s.needs a v) :
    Denotes t.needs a v := h.2.denotes hv

end Reads

theorem Reaches.congr {heap heap' : Array NeedCell}
    (h : ∀ b : Nat, (heap'[b]?).map NeedCell.suspension = (heap[b]?).map NeedCell.suspension) {a c : Nat}
    (hr : Reaches heap' a c) : Reaches heap a c := by
  induction hr with
  | self a => exact .self a
  | @item a b c cell slice hc hs hb _ ih =>
    have he := h a
    rw [hc] at he
    cases hc' : heap[a]? with
    | none => rw [hc'] at he; cases he
    | some cell' =>
      rw [hc'] at he
      exact .item hc' ((Option.some.inj he).symm.trans hs) hb ih

theorem Reaches.trans {heap : Array NeedCell} {a b c : Nat} (h : Reaches heap a b) (k : Reaches heap b c) :
    Reaches heap a c := by
  induction h with
  | self a => exact k
  | item hc hs hb _ ih => exact .item hc hs hb (ih k)

/-- From the address `n` on, a completed collector has only completed items. Reading keeps this (`ReadOf.settled`),
    and a heap whose cells from `n` on are unread has it (`settled_of_unread`). -/
def Settled (n : Nat) (heap : Array NeedCell) : Prop :=
  ∀ (a : Nat) (cell : NeedCell) (slice : List Nat) (outcome : Except Error CountedResult), n ≤ a →
    heap[a]? = some cell → cell.state = .completed outcome → cell.suspension = .collector slice →
    ∀ b ∈ slice, ∃ w, Done heap b w

theorem settled_of_unread {n : Nat} {heap : Array NeedCell}
    (h : ∀ (a : Nat) (cell : NeedCell), n ≤ a → heap[a]? = some cell → cell.state = .suspended) :
    Settled n heap := by
  intro a cell slice outcome hn hc hs
  rw [h a cell hn hc] at hs
  cases hs

/-- What one production read of a cell that holds `v` establishes. -/
structure ReadOf (a : Nat) (v : Val) (s t : EvalState) : Prop where
  /-- Only completions, of cells that held the value they are completed with. -/
  reads : Reads s t
  /-- The read cell is completed with its value. -/
  done : Done t.needs a v
  /-- A collector's read completes the cells it collected too. -/
  items : ∀ cell slice, s.needs[a]? = some cell → cell.state = .suspended → cell.suspension = .collector slice →
    ∀ b ∈ slice, ∃ w, Done t.needs b w
  /-- Nothing the read value does not reach is touched. -/
  untouched : ∀ b : Nat, ¬ Reaches s.needs a b → t.needs[b]? = s.needs[b]?
  /-- A completed collector still has only completed items. -/
  settled : ∀ n, Settled n s.needs → Settled n t.needs

/-- `s` while the cell `a` is being computed. -/
def mark (a : Nat) (s : EvalState) : EvalState :=
  { s with needs := s.needs.modify a fun c => { c with state := .evaluating } }

/-- `t` after the cell `a` is completed with `v`. -/
def publish (a : Nat) (v : Val) (t : EvalState) : EvalState :=
  { t with needs := t.needs.modify a fun c => { c with state := .completed (.ok (value v)) } }

private theorem mark_other {a b : Nat} (s : EvalState) (h : b ≠ a) : (mark a s).needs[b]? = s.needs[b]? := by
  simp [mark, Array.getElem?_modify, Ne.symm h]

private theorem mark_self {a : Nat} {s : EvalState} {cell : NeedCell} (h : s.needs[a]? = some cell) :
    (mark a s).needs[a]? = some { cell with state := .evaluating } := by
  simp [mark, Array.getElem?_modify, h]

private theorem publish_other {a b : Nat} (v : Val) (t : EvalState) (h : b ≠ a) :
    (publish a v t).needs[b]? = t.needs[b]? := by
  simp [publish, Array.getElem?_modify, Ne.symm h]

private theorem publish_self {a : Nat} {t : EvalState} {cell : NeedCell} (v : Val) (h : t.needs[a]? = some cell) :
    (publish a v t).needs[a]? = some (completed cell v) := by
  simp [publish, completed, Array.getElem?_modify, h]

private theorem mark_suspension (a : Nat) (s : EvalState) (b : Nat) :
    ((mark a s).needs[b]?).map NeedCell.suspension = (s.needs[b]?).map NeedCell.suspension := by
  by_cases h : b = a
  · subst h
    cases hc : s.needs[b]? with
    | none => simp [mark, Array.getElem?_modify, hc]
    | some cell => rw [mark_self hc]; rfl
  · rw [mark_other s h]

/-- Marking a cell hides nothing a read of an earlier cell looks at. -/
private theorem mark_denotes {a b : Nat} {s : EvalState} {v : Val} (h : Denotes s.needs b v) (hb : b < a) :
    Denotes (mark a s).needs b v :=
  h.congr fun _ hc cell _ hcell ho _ =>
    ⟨cell, (mark_other s (Nat.ne_of_lt (Nat.lt_of_le_of_lt hc hb))).trans hcell, rfl, ho⟩

private theorem mark_denotes_before {a b : Nat} {s : EvalState} {v : Val} (h : Denotes (mark a s).needs b v) :
    Denotes s.needs b v :=
  h.congr fun c _ cell w hcell ho _ => by
    by_cases hca : c = a
    · subst hca
      cases hc : s.needs[c]? with
      | none => simp [mark, Array.getElem?_modify, hc] at hcell
      | some cell' =>
        cases hcell.symm.trans (mark_self hc)
        rcases ho with ho | ho <;> cases ho
    · exact ⟨cell, (mark_other s hca).symm.trans hcell, rfl, ho⟩

/-- Computing a marked cell and then completing it is one read of the unmarked state. -/
private theorem read_of_marked {a : Nat} {v : Val} {s t : EvalState} {cell : NeedCell}
    (hv : Denotes s.needs a v) (hc : s.needs[a]? = some cell) (hs : cell.state = .suspended)
    (hr : Reads (mark a s) t) : Reads s (publish a v t) ∧ Done (publish a v t).needs a v := by
  have hself : t.needs[a]? = some { cell with state := .evaluating } := by
    rcases hr.2.2 a with he | ⟨cell', _, hc', hs', _, _⟩
    · exact he.trans (mark_self hc)
    · cases hc'.symm.trans (mark_self hc)
      cases hs'
  refine ⟨⟨?_, ?_, fun b => ?_⟩, ⟨_, publish_self v hself, rfl⟩⟩
  · show ({ t with needs := _ } : EvalState) = _
    rw [hr.1]; rfl
  · have := hr.2.1
    simpa [publish, mark] using this
  · by_cases hb : b = a
    · subst hb
      exact .inr ⟨cell, v, hc, hs, hv, (publish_self v hself).trans rfl⟩
    · rw [publish_other v t hb]
      rcases hr.2.2 b with he | ⟨cell', w, hc', hs', hw, he⟩
      · exact .inl (he.trans (mark_other s hb))
      · exact .inr ⟨cell', w, (mark_other s hb).symm.trans hc', hs', mark_denotes_before hw, he⟩

private theorem mark_settled {a n : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) (h : Settled n s.needs) : Settled n (mark a s).needs := by
  intro c cell' slice outcome hn hc' hs' hslice b hb
  have hca : c ≠ a := by
    rintro rfl
    cases hc'.symm.trans (mark_self hc)
    cases hs'
  rw [mark_other s hca] at hc'
  obtain ⟨w, cellb, hcb, hsb⟩ := h c cell' slice outcome hn hc' hs' hslice b hb
  have hba : b ≠ a := by
    rintro rfl
    cases hcb.symm.trans hc
    cases hsb.symm.trans hs
  exact ⟨w, cellb, (mark_other s hba).trans hcb, hsb⟩

private theorem read_settled {a n : Nat} {v : Val} {t : EvalState} (hdone : Done (publish a v t).needs a v)
    (hitems : ∀ slice, t.needs[a]?.map NeedCell.suspension = some (.collector slice) →
      ∀ b ∈ slice, b < a ∧ ∃ w, Done t.needs b w)
    (h : Settled n t.needs) : Settled n (publish a v t).needs := by
  have keep : ∀ b w, Done t.needs b w → ∃ w, Done (publish a v t).needs b w := by
    intro b w hw
    by_cases hb : b = a
    · exact ⟨v, hb ▸ hdone⟩
    · obtain ⟨cellb, hcb, hsb⟩ := hw
      exact ⟨w, cellb, (publish_other v t hb).trans hcb, hsb⟩
  intro c cell' slice outcome hn hc' hs' hslice b hb
  by_cases hca : c = a
  · subst hca
    cases ht : t.needs[c]? with
    | none => simp [publish, Array.getElem?_modify, ht] at hc'
    | some cellt =>
      cases hc'.symm.trans (publish_self v ht)
      obtain ⟨_, w, hw⟩ := hitems slice (by rw [ht]; exact congrArg some hslice) b hb
      exact keep b w hw
  · rw [publish_other v t hca] at hc'
    obtain ⟨w, hw⟩ := h c cell' slice outcome hn hc' hs' hslice b hb
    exact keep b w hw

/-- A production read of `a` in `s`, with everything it establishes. -/
def ReadsAs (demand : Nat → EvalM CountedResult) (a : Nat) (v : Val) (s : EvalState) : Prop :=
  ∃ t, (demand a).runState s = (.ok (value v), t) ∧ ReadOf a v s t

/-- Reading a list of cells in order, from any state in which each holds its value. A cell may occur more than
    once: the later reads find it completed. -/
theorem schedule_reads {demand : Nat → EvalM CountedResult} : ∀ (items : List (Nat × Val)) (s : EvalState),
    (∀ p ∈ items, ∀ u : EvalState, Denotes u.needs p.1 p.2 → ReadsAs demand p.1 p.2 u) →
    (∀ p ∈ items, Denotes s.needs p.1 p.2) →
    ∃ t, NeedControl.Schedule.schedule demand (items.map Prod.fst) s = (.ok (items.map fun p => value p.2), t) ∧
      Reads s t ∧ (∀ p ∈ items, Done t.needs p.1 p.2) ∧
      (∀ b : Nat, (∀ p ∈ items, ¬ Reaches s.needs p.1 b) → t.needs[b]? = s.needs[b]?) ∧
      ∀ n, Settled n s.needs → Settled n t.needs
  | [], s, _, _ => ⟨s, rfl, .refl s, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, fun _ h => h⟩
  | p :: rest, s, hall, hd => by
    obtain ⟨t, hrun, hread⟩ := hall p List.mem_cons_self s (hd p List.mem_cons_self)
    obtain ⟨u, hrest, hreads, hdone, hun, hset⟩ := schedule_reads rest t
      (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      (fun q hq => hread.reads.denotes (hd q (List.mem_cons_of_mem _ hq)))
    refine ⟨u, ?_, hread.reads.trans hreads, ?_, ?_, fun n h => hset n (hread.settled n h)⟩
    · simp only [List.map_cons, NeedControl.Schedule.schedule, hrun, hrest]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hreads.2.done hread.done
      · exact hdone q hq
    · intro b hb
      rw [hun b fun q hq hr => hb q (List.mem_cons_of_mem _ hq) (hr.congr hread.reads.2.suspension),
        hread.untouched b (hb p List.mem_cons_self)]

private theorem schedule_fst {demand : Nat → EvalM CountedResult} : ∀ (cells : List Nat) (s : EvalState)
    (values : List CountedResult) (t : EvalState),
    NeedControl.Schedule.schedule demand cells s = (.ok values, t) →
    NeedControl.Schedule.schedule (fun a => Prod.fst <$> demand a) cells s = (.ok (values.map Prod.fst), t)
  | [], s, values, t, h => by cases h; rfl
  | a :: rest, s, values, t, h => by
    simp only [NeedControl.Schedule.schedule] at h ⊢
    rw [NeedControl.Collector.map_run]
    rcases hr : (demand a).runState s with ⟨_ | v | _, u⟩ <;> rw [hr] at h <;> dsimp only at h ⊢
    · cases h
    · rcases hk : NeedControl.Schedule.schedule demand rest u with ⟨_ | vs | _, w⟩ <;> rw [hk] at h <;>
        dsimp only at h ⊢
      · cases h
      · cases h
        rw [schedule_fst rest u vs _ hk]; rfl
      · cases h
    · cases h

/-- ONE unfolding of the demand, over any recursive demand that reads the earlier cells. The expression evaluator
    and the plan route are never asked. -/
theorem step_reads (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    {demand : Nat → EvalM CountedResult} {a : Nat}
    (earlier : ∀ b < a, ∀ (w : Val) (u : EvalState), Denotes u.needs b w → ReadsAs demand b w u)
    (v : Val) (s : EvalState) (hv : Denotes s.needs a v) :
    ∃ t, (NeedDemand.step ev route demand a).runState s = (.ok (value v), t) ∧ ReadOf a v s t := by
  obtain ⟨cell, hc, ho⟩ := hv.cell
  rcases ho with hs | hs
  · -- unread: mark, compute, publish
    have finish : ∀ t : EvalState,
        (NeedDemand.suspendedValue ev route demand a cell.suspension).runState (mark a s) = (.ok (value v), t) →
        Reads (mark a s) t →
        (∀ slice, cell.suspension = .collector slice → ∀ b ∈ slice, b < a ∧ ∃ w, Done t.needs b w) →
        (∀ b : Nat, ¬ Reaches s.needs a b → t.needs[b]? = (mark a s).needs[b]?) →
        (∀ n, Settled n (mark a s).needs → Settled n t.needs) →
        ∃ t, (NeedDemand.step ev route demand a).runState s = (.ok (value v), t) ∧ ReadOf a v s t := by
      intro t hrun hreads hitems hun hset
      have hstep := NeedControl.Memo.suspended_retains_state ev route demand a s t cell (.ok (value v)) hc hs hrun
      obtain ⟨hreads', hdone⟩ := read_of_marked hv hc hs hreads
      have hsus : ∀ slice, t.needs[a]?.map NeedCell.suspension = some (.collector slice) →
          cell.suspension = .collector slice := by
        intro slice h
        rw [hreads.2.suspension a, mark_self hc] at h
        exact Option.some.inj h
      refine ⟨publish a v t, hstep, hreads', hdone, ?_, ?_, fun n hn =>
        read_settled hdone (fun slice h => hitems slice (hsus slice h)) (hset n ?_)⟩
      · intro cell' slice hc' _ hslice b hb
        cases hc.symm.trans hc'
        obtain ⟨hlt, w, cellb, hcb, hsb⟩ := hitems slice hslice b hb
        exact ⟨w, cellb, (publish_other v t (Nat.ne_of_lt hlt)).trans hcb, hsb⟩
      · intro b hb
        have hne : b ≠ a := fun h => hb (by rw [h]; exact .self a)
        rw [publish_other v t hne, hun b hb, mark_other s hne]
      · exact mark_settled hc hs hn
    cases hv with
    | @ready _ _ cell' hc' hsus _ =>
      cases hc.symm.trans hc'
      refine finish (mark a s) ?_ (.refl _) ?_ (fun _ _ => rfl) fun _ h => h
      · rw [hsus]
        cases v <;> rfl
      · intro slice hslice
        cases hsus.symm.trans hslice
    | @collector _ cell' items hc' hsus _ hlt hall =>
      cases hc.symm.trans hc'
      obtain ⟨t, hsched, hreads, hdone, hun, hset⟩ := schedule_reads (demand := demand) items (mark a s)
        (fun p hp u hu => earlier p.1 (hlt p hp) p.2 u hu) (fun p hp => mark_denotes (hall p hp) (hlt p hp))
      refine finish t ?_ hreads ?_ ?_ hset
      · have hmat := NeedControl.Production.collector_success demand _ _ _ _ (schedule_fst _ _ _ _ hsched)
        rw [hsus]
        show (withNestedMissingOutput (NeedDemand.materialize demand (items.map Prod.fst))).runState _ = _
        unfold withNestedMissingOutput
        rw [EvalM.bind_runState, evalAttempt_runState_of_complete _ _ _ (.ok _) hmat, value_collect]
        simp only [List.map_map]
        rfl
      · intro slice hslice b hb
        cases hsus.symm.trans hslice
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
        exact ⟨hlt p hp, p.2, hdone p hp⟩
      · intro b hb
        exact hun b fun p hp hr =>
          hb (.item hc hsus (List.mem_map_of_mem hp) (hr.congr (mark_suspension a s)))
  · -- read before: the memo
    refine ⟨s, NeedControl.Memo.completed_sticky ev route demand a s cell _ hc hs, .refl s, ⟨cell, hc, hs⟩, ?_,
      fun _ _ => rfl, fun _ h => h⟩
    intro cell' _ hc' hs'
    cases hc.symm.trans hc'
    cases hs.symm.trans hs'

/-- **READING A CELL THAT HOLDS `v`**, through the demand production uses inside the evaluator: it completes with
    exactly the value of `v` and its count, and `ReadOf` is everything it does to the state. No fuel bound, no
    completion premise: the read terminates because a slice lists earlier cells. -/
theorem demand_denotes : ∀ (a : Nat) (v : Val) (s : EvalState), Denotes s.needs a v →
    ReadsAs demandNeedRecursive a v s := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro v s hv
    obtain ⟨t, hrun, hread⟩ := step_reads (evalSuppliedAt a) productionPlanRoute ih v s hv
    refine ⟨t, ?_, hread⟩
    show (evalUnbounded (.demandNeedRecursive a)).runState s = _
    rw [production_is_settled]
    show (settled (NeedDemand.step (evalSuppliedAt a) productionPlanRoute demandNeedRecursive a)).runState s = _
    rw [settled_run, hrun]

/-- The same for the public demand entry, which is also the VALUE channel every production binder call site
    passes. -/
theorem public_demand_denotes (a : Nat) (v : Val) (s : EvalState) (hv : Denotes s.needs a v) :
    ReadsAs demandNeed a v s :=
  step_reads (evalSuppliedAt a) productionPlanRoute (fun b _ => demand_denotes b) v s hv

theorem channel_demand_denotes (a : Nat) (v : Val) (s : EvalState) (hv : Denotes s.needs a v) :
    ReadsAs bindingChannels.value a v s := public_demand_denotes a v s hv

/-- **REUSE.** Once a cell is completed, demanding it again returns the same value and leaves the state exactly
    as it is. -/
theorem demand_again {a : Nat} {v : Val} {s : EvalState} (hv : Done s.needs a v) :
    (demandNeedRecursive a).runState s = (.ok (value v), s) := by
  obtain ⟨cell, hc, hs⟩ := hv
  show (evalUnbounded (.demandNeedRecursive a)).runState s = _
  rw [production_is_settled]
  show (settled (NeedDemand.step (evalSuppliedAt a) productionPlanRoute demandNeedRecursive a)).runState s = _
  rw [settled_run, NeedControl.Memo.completed_sticky _ _ _ a s cell _ hc hs]
  rfl

/-! ## 4. The heap invariant, discharged

The cells an already formed supply of values has: `readyNeed` allocates one Ready cell for each, after whatever
the state held. -/

private theorem withReady_at (xs : Supply) (s : EvalState) (i : Nat) :
    (withReady (xs.map value) s).needs[s.needs.size + i]? = (xs[i]?).map fun v => readyCell (value v) := by
  simp [withReady, Array.getElem?_append_right, Function.comp_def]

/-- Every Ready cell of a supply built from paper values holds its value, from every starting state. -/
theorem ready_denotes (xs : Supply) (s : EvalState) {i : Nat} {v : Val} (h : xs[i]? = some v) :
    Denotes (withReady (xs.map value) s).needs (s.needs.size + i) v :=
  .ready (by rw [withReady_at, h]; rfl) rfl (.inl rfl)

end KatLang.BindingResults
