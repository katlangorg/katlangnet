import KatLangArityLaws.RetainedCellReuse
import KatLangArityLaws.AddressInvariantSpecs
import KatLangArityLaws.AliasBindingCellKeyCorrespondence

open KatLang

/-!
# The input record keeps its reads only: the former least read, erased (ledger E-31, December 2026)

Until December 2026 (HEAD `7dab236c`) the input record of a retained binding cell (ledger R-1,
`CellInputs`) kept, beside its ordered reads, the LEAST of them (`least`), updated by every note in
parallel with the reads, and the watermark observer `CellInputs.dependsBelow` read that field. Since the
reuse judgment asks about every read (RETURNED CALLABLES ACROSS DETACHED READS, `CellInputs.dependsFor`),
the field served that observer alone. The note read the previous minimum to update it, admission
copied it, and the derived `Repr` displayed it. Removing the field changes the low-level Lean
constructor and its printed record. The observer now asks the reads
(`CellInputs.dependsBelow r w = r.reads.any (· < w)`). This module relates the two representations.

1. THE FORMER ALGEBRA, frozen verbatim (§ 1, and its steps in § 6): the record with its least read
   (`LegacyCellInputs`), the run's records (`LegacyCellRecords`) and every operation over them — the note
   and its forwarding, the late refusal, the record steps, the judgment and the admission of a reader, the
   observer and its refusal. The copies differ from HEAD's text only in their names (a `legacy`/`Legacy`
   prefix), their doc comments, the omitted `Repr` instances, and the successor pattern of a recursive
   definition, spelled `Nat.succ fuel` (KatLang's `+` notation for expressions captures `fuel + 1` in a
   pattern outside the model). `legacyOpened` and `legacyTraceRecord` are the record HEAD's
   `recordCellInputs` opened and HEAD's `RetainedCellReuse.traceRecord`, over the former record.
2. THE TRANSLATION (§ 2): ERASURE forgets the least read (`LegacyCellInputs.erase`); DERIVATION restores
   it as the least of the reads (`withLeast`), a right inverse of erasure (`erase_withLeast`).
3. THE CONSISTENCY INVARIANT (§ 3): `LegacyCellInputs.Consistent r := r.least = r.reads.min?`. The
   consistent former records are exactly the derived ones (`consistent_iff_derived`), so erasure is a
   bijection between them and the current records. A freshly opened record is consistent
   (`opened_consistent`) and every former writer keeps every record consistent (`note_consistent`, …,
   `admit_consistent`), so every record a run builds is.
4. THE OBSERVER (§ 4): the former observer and the one asked of the reads agree at every watermark
   EXACTLY on the consistent domain (`dependsBelow_agree_iff_consistent`,
   `refusalFor_agree_iff_consistent`), so the former trace laws are recovered (`legacy_trace_dependsBelow`,
   `legacy_trace_refusalFor`). On a synthetic inconsistent record the equivalence is false in both
   directions (`synthetic_least_without_reads`, `synthetic_reads_without_least`); the HEAD laws that
   accepted ARBITRARY records and mention the observer therefore keep their original statements over the
   frozen representation (`legacy_dependsBelow_default`, `legacy_refusalFor_default`,
   `legacy_dependsBelow_note`, `legacy_answers_foldl`), and their current counterparts hold for every current record
   (`RetainedCellReuse.dependsBelow_default`, `refusalFor_default`, `dependsBelow_note`).
5. EVERY OTHER OPERATION COMMUTES WITH ERASURE (§ 5) on every former record, consistent or not: the note
   and every forwarded note, the lookup by cell address, the late refusal, the record steps (the same
   success with the erased records, or the same refusal), the judgment and the admission of a reader.
6. STATES AND STEPS (§ 6): the former state (`LegacyEvalState`, HEAD's `EvalState` over the former
   records) and computations (`LegacyEvalM`, HEAD's instances verbatim). A former computation
   CORRESPONDS to a current one (`Corresponds`) when, from every former state, the current one run from
   its erasure has the same outcome — success with the same value or failure with the same error — and
   ends in the erasure of the former final state. Correspondence is closed under `pure`, bind, `throw`,
   `evalAttempt` and `forM`, and every input-record step corresponds: the note (`noteCellInput`, the
   local-only read, the member access, the `open`-target steps and the consumed `open` selection), the
   opening of a record, the judgment of a reuse, serving and THE REUSE OF A RETAINED CELL, for every pair
   of corresponding channels. RECURSIVE REQUEST ORDER: the record steps ask no recursive question, and a
   reuse, for every channel in either representation, either refuses with the same refusal in the state it
   started from, running no channel, or runs its channel exactly once, from corresponding entry states,
   and maps the channel's answer by corresponding maps (`reuseRetainedCell_enters_channel`,
   `serveEntry_erase`, `serveExit_erase`); so a reuse's recursive requests are its channel's, in the
   channel's order. From a derived state a consistency-keeping former step ends in the derived state of the
   current step's (`Corresponds.derived`; every former step above keeps consistency, `noteCellInput_keeps`,
   …, `reuseRetainedCell_keeps`). Every contract of a current computation transfers to the corresponding
   former one through erasure (`Corresponds.contract`, `Corresponds.transfer`). ADDRESS VALIDITY in
   particular (`Corresponds.soundI`, `reuseRetainedCell_soundI`): the address invariant
   (`AddressInvariant.Inv`) reads the heap, the activations, the cache and the addresses of the alias
   cells, which erasure keeps (`erase_needs`, …, `erase_aliasCells`), and the records keep their cell
   addresses (`erase_cellAddresses`).
7. OBSERVATIONS (§ 7): a former state observation — a breakpoint predicate of the replay
   (`BreakpointReplay.openBreakAt`, `EvalCall → EvalState → Bool`) in particular — is translated to the
   current states through derivation (`translateStop`); on consistent former states, which are all the
   states a run reaches, the translated observation is the former one (`translateStop_agrees`), and the
   former watermark observer of a record is the current one (`dependsBelowAt_translates`).
   `CellInputsErasureReplay.lean` applies this translation to each recursive request of the
   shared production dialogue and proves agreement of ordered histories and replay answers.

What is NOT proved: that the evaluator bodies outside these steps are one computation over both
representations; the former evaluator is not elaborated here. Mechanical evidence at the change (ledger
E-31, Source): of the 7,121 constants of the model, only the record's own structure machinery, its `Repr`
instance, `CellInputs.note`, `CellInputs.dependsBelow`, `CellInputs.admit` and `recordCellInputs` changed
their kernel terms (type and value hashes, matchers normalized), and `least` with its default was removed;
every evaluator body is the same term over the record type. Every model definition that reads or writes
the run's records is frozen and related here (with `EvalState.lateRefusedFor` and `EvalState.noteInput`,
the run lemmas' helpers); every other one mentions them only to carry them through an update of another
field, or starts from the empty state (`EvalM.incomplete`), which erases to the empty state (`erase_empty`).
-/

namespace KatLang.CellInputsErasure

/-! ## 1. The former input-record algebra, frozen verbatim (HEAD `7dab236c`) -/

/-- The former `CellInputs`: the least read (`least`) beside the reads. -/
structure LegacyCellInputs where
  watermark : Nat
  refusal : Error
  least : Option Nat := none
  readers : List Nat := []
  forwards : List Nat := []
  reads : List Nat := []

/-- The former `CellRecords`, over the former record. -/
structure LegacyCellRecords where
  records : List (Nat × LegacyCellInputs) := []
  serving : List Nat := []

/-- The former `CellInputs.note`: the least read updated in parallel with the reads. -/
def LegacyCellInputs.note (record : LegacyCellInputs) (activation : Nat) : LegacyCellInputs :=
  if activation < record.watermark then
    { record with
      least := some (match record.least with
        | some least => min least activation
        | none => activation)
      reads := if record.reads.contains activation then record.reads else record.reads ++ [activation] }
  else record

/-- The former watermark observer `CellInputs.dependsBelow`: it read the least read. -/
def LegacyCellInputs.dependsBelow (record : LegacyCellInputs) (detachedBefore : Nat) : Bool :=
  match record.least with
  | some least => decide (least < detachedBefore)
  | none => false

def LegacyCellInputs.dependsFor (record : LegacyCellInputs) (detachedBefore : Nat) (owners : List Nat) : Bool :=
  record.reads.any (fun read => decide (read < detachedBefore) && owners.contains read)

def LegacyCellInputs.refusalFor (record : LegacyCellInputs) (detachedBefore : Nat) : Option Error :=
  if record.dependsBelow detachedBefore then some record.refusal else none

def legacyCellInputsAt? (address : Nat) : List (Nat × LegacyCellInputs) → Option LegacyCellInputs
  | [] => none
  | (cell, record) :: rest => if cell = address then some record else legacyCellInputsAt? address rest

def legacyNoteCellInputsAtOne (address activation : Nat) :
    List (Nat × LegacyCellInputs) → List (Nat × LegacyCellInputs)
  | [] => []
  | (cell, record) :: rest =>
      if cell = address then (cell, record.note activation) :: rest
      else (cell, record) :: legacyNoteCellInputsAtOne address activation rest

def legacyNoteForwarded : Nat → Nat → Nat → List (Nat × LegacyCellInputs) → List (Nat × LegacyCellInputs)
  | 0, _, _, records => records
  | Nat.succ fuel, address, activation, records =>
      match legacyCellInputsAt? address records with
      | none => records
      | some record =>
          if activation < record.watermark then
            record.forwards.foldl
              (fun noted forward => legacyNoteForwarded fuel forward activation noted)
              (legacyNoteCellInputsAtOne address activation records)
          else records

def legacyNoteCellInputsAt (address activation : Nat) (records : List (Nat × LegacyCellInputs)) :
    List (Nat × LegacyCellInputs) :=
  legacyNoteForwarded (records.length + 1) address activation records

def legacyLateRefusedFrom : Nat → Nat → Nat → List (Nat × LegacyCellInputs) → Bool
  | 0, _, _, _ => false
  | Nat.succ fuel, address, activation, records =>
      match legacyCellInputsAt? address records with
      | none => false
      | some record =>
          decide (activation < record.watermark) &&
            (record.readers.contains activation ||
              record.forwards.any (fun forward => legacyLateRefusedFrom fuel forward activation records))

def LegacyCellRecords.lateRefused (inputs : LegacyCellRecords) (address activation : Nat) : Bool :=
  inputs.serving.contains activation &&
    legacyLateRefusedFrom (inputs.records.length + 1) address activation inputs.records

def LegacyCellRecords.note (inputs : LegacyCellRecords) (cell activation : Nat) (refusal : Error) :
    Except Error (Unit × LegacyCellRecords) :=
  if inputs.lateRefused cell activation then .error refusal
  else .ok ((), { inputs with records := legacyNoteCellInputsAt cell activation inputs.records })

def LegacyCellRecords.noteReads (inputs : LegacyCellRecords) (cell : Nat) (reads : List Nat) (refusal : Error) :
    Except Error (Unit × LegacyCellRecords) :=
  if reads.any (inputs.lateRefused cell) then .error refusal
  else .ok ((), { inputs with records := reads.foldl (fun records id => legacyNoteCellInputsAt cell id records) inputs.records })

def LegacyCellInputs.admit (record : LegacyCellInputs) (address : Nat) (owners : List Nat) (reader : Option Nat) : LegacyCellInputs :=
  { record with
    readers := owners.filter (fun id => !record.readers.contains id) ++ record.readers
    forwards := match reader with
      | some r => if r = address || record.forwards.contains r then record.forwards else record.forwards ++ [r]
      | none => record.forwards }

def legacyAdmitReaderAt (address : Nat) (owners : List Nat) (reader : Option Nat) :
    List (Nat × LegacyCellInputs) → List (Nat × LegacyCellInputs)
  | [] => []
  | (cell, record) :: rest =>
      if cell = address then (cell, record.admit address owners reader) :: rest
      else (cell, record) :: legacyAdmitReaderAt address owners reader rest

def LegacyCellRecords.admit (inputs : LegacyCellRecords) (cell detachedBefore : Nat) (owners : List Nat) (reader : Option Nat) :
    Except Error (Unit × LegacyCellRecords) :=
  match legacyCellInputsAt? cell inputs.records with
  | none => .ok ((), inputs)
  | some record =>
      if record.dependsFor detachedBefore owners then .error record.refusal
      else
        match reader with
        | some own =>
            -- Every recorded read becomes the reader's own record's read (each an input there as far as
            -- it is one): the reader's later readers are judged against all of them, not only the least.
            do
              let (_, noted) ← inputs.noteReads own record.reads record.refusal
              return ((), { noted with records := legacyAdmitReaderAt cell (owners.filter (· < detachedBefore)) reader noted.records })
        | none => .ok ((), { inputs with records := legacyAdmitReaderAt cell (owners.filter (· < detachedBefore)) reader inputs.records })

/-- The record the former `recordCellInputs` opened: no read yet. -/
def legacyOpened (watermark : Nat) (refusal : Error) : LegacyCellInputs :=
  { watermark := watermark, refusal := refusal }

/-- The record a trace of input reads builds from a freshly opened record under the watermark `wm`
    (the former `RetainedCellReuse.traceRecord`). -/
def legacyTraceRecord (wm : Nat) (refusal : Error) (trace : List Nat) : LegacyCellInputs :=
  trace.foldl (fun r a => r.note a) { watermark := wm, refusal := refusal }

/-! ## 2. The translation: erasure and derivation -/

/-- ERASURE: the former record without its least read. -/
def LegacyCellInputs.erase (r : LegacyCellInputs) : CellInputs :=
  { watermark := r.watermark, refusal := r.refusal, readers := r.readers, forwards := r.forwards, reads := r.reads }

/-- DERIVATION: the former record a current record stands for, its least read derived from its reads. -/
def withLeast (r : CellInputs) : LegacyCellInputs :=
  { watermark := r.watermark, refusal := r.refusal, least := r.reads.min?, readers := r.readers,
    forwards := r.forwards, reads := r.reads }

@[simp] theorem erase_watermark (r : LegacyCellInputs) : r.erase.watermark = r.watermark := rfl
@[simp] theorem erase_refusal (r : LegacyCellInputs) : r.erase.refusal = r.refusal := rfl
@[simp] theorem erase_readers (r : LegacyCellInputs) : r.erase.readers = r.readers := rfl
@[simp] theorem erase_forwards (r : LegacyCellInputs) : r.erase.forwards = r.forwards := rfl
@[simp] theorem erase_reads (r : LegacyCellInputs) : r.erase.reads = r.reads := rfl

/-- Derivation is a right inverse of erasure: nothing of a current record is lost. -/
theorem erase_withLeast (r : CellInputs) : (withLeast r).erase = r := by
  cases r
  rfl

/-- The run's records, erased record by record: every cell address is kept, in order. -/
def eraseRecords (records : List (Nat × LegacyCellInputs)) : List (Nat × CellInputs) :=
  records.map (fun p => (p.1, p.2.erase))

def LegacyCellRecords.erase (inputs : LegacyCellRecords) : CellRecords :=
  { records := eraseRecords inputs.records, serving := inputs.serving }

def withLeastRecords (records : List (Nat × CellInputs)) : List (Nat × LegacyCellInputs) :=
  records.map (fun p => (p.1, withLeast p.2))

def withLeastInputs (inputs : CellRecords) : LegacyCellRecords :=
  { records := withLeastRecords inputs.records, serving := inputs.serving }

@[simp] theorem eraseRecords_nil : eraseRecords [] = [] := rfl
@[simp] theorem eraseRecords_cons (cell : Nat) (r : LegacyCellInputs) (rest : List (Nat × LegacyCellInputs)) :
    eraseRecords ((cell, r) :: rest) = (cell, r.erase) :: eraseRecords rest := rfl
@[simp] theorem eraseRecords_length (records : List (Nat × LegacyCellInputs)) :
    (eraseRecords records).length = records.length := by
  simp [eraseRecords]

@[simp] theorem LegacyCellRecords.erase_records (inputs : LegacyCellRecords) :
    inputs.erase.records = eraseRecords inputs.records := rfl
@[simp] theorem LegacyCellRecords.erase_serving (inputs : LegacyCellRecords) :
    inputs.erase.serving = inputs.serving := rfl

/-- RECORD ADDRESSES are kept: the erased records hold the same cells in the same order. -/
theorem erase_cellAddresses (records : List (Nat × LegacyCellInputs)) :
    (eraseRecords records).map Prod.fst = records.map Prod.fst := by
  simp [eraseRecords]

theorem eraseRecords_withLeastRecords (records : List (Nat × CellInputs)) :
    eraseRecords (withLeastRecords records) = records := by
  induction records with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, r⟩ := p
    show (c, (withLeast r).erase) :: eraseRecords (withLeastRecords rest) = (c, r) :: rest
    rw [erase_withLeast, ih]

theorem erase_withLeastInputs (inputs : CellRecords) : (withLeastInputs inputs).erase = inputs := by
  cases inputs
  simp only [withLeastInputs, LegacyCellRecords.erase, eraseRecords_withLeastRecords]

/-! ## 3. The consistency invariant -/

/-- THE CONSISTENCY INVARIANT of the former representation: the least read is the least of the reads —
    none exactly while there is none. -/
def LegacyCellInputs.Consistent (r : LegacyCellInputs) : Prop :=
  r.least = r.reads.min?

/-- Every record of a run's records is consistent. -/
def AllConsistent (records : List (Nat × LegacyCellInputs)) : Prop :=
  ∀ p ∈ records, p.2.Consistent

def LegacyCellRecords.Consistent (inputs : LegacyCellRecords) : Prop :=
  AllConsistent inputs.records

/-- A derived record is consistent. -/
theorem withLeast_consistent (r : CellInputs) : (withLeast r).Consistent := rfl

/-- **THE CONSISTENT RECORDS ARE THE DERIVED ONES.** A former record is consistent exactly when it is the
    derivation of its erasure: erasure is a bijection between the consistent former records and the
    current records, with derivation its inverse. -/
theorem consistent_iff_derived (r : LegacyCellInputs) : r.Consistent ↔ withLeast r.erase = r := by
  constructor
  · intro h
    cases r
    simp only [LegacyCellInputs.Consistent] at h
    simp only [withLeast, LegacyCellInputs.erase, h]
  · intro h
    rw [← h]
    exact withLeast_consistent _

theorem consistent_withLeastRecords (records : List (Nat × CellInputs)) :
    AllConsistent (withLeastRecords records) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact withLeast_consistent _

/-- The derived records of the erasure of consistent records are those records. -/
theorem withLeastRecords_eraseRecords (records : List (Nat × LegacyCellInputs)) (h : AllConsistent records) :
    withLeastRecords (eraseRecords records) = records := by
  induction records with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, r⟩ := p
    show (c, withLeast r.erase) :: withLeastRecords (eraseRecords rest) = (c, r) :: rest
    rw [(consistent_iff_derived r).mp (h (c, r) List.mem_cons_self),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- A freshly opened record is consistent: no read, no least read. -/
theorem opened_consistent (watermark : Nat) (refusal : Error) : (legacyOpened watermark refusal).Consistent :=
  rfl

/-- A note keeps a record consistent: a new read below the watermark lowers the least read exactly as it
    lowers the least of the reads, and a repeated read changes neither. -/
theorem note_consistent (r : LegacyCellInputs) (a : Nat) (h : r.Consistent) : (r.note a).Consistent := by
  unfold LegacyCellInputs.note
  by_cases ha : a < r.watermark
  · simp only [ha, ↓reduceIte]
    unfold LegacyCellInputs.Consistent at h ⊢
    simp only
    by_cases hc : r.reads.contains a = true
    · simp only [hc, ↓reduceIte]
      have hmem : a ∈ r.reads := by simpa using hc
      cases hm : r.reads.min? with
      | none => rw [List.min?_eq_none_iff.mp hm] at hmem; cases hmem
      | some m =>
        rw [h, hm]
        have hle : m ≤ a := (List.min?_eq_some_iff.mp hm).2 a hmem
        simp [Nat.min_eq_left hle]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases hm : r.reads.min? with
      | none =>
        rw [h, hm, List.min?_eq_none_iff.mp hm]
        rfl
      | some m =>
        rw [h, hm]
        show some (min m a) = (r.reads ++ [a]).min?
        obtain ⟨hmem, hle⟩ := List.min?_eq_some_iff.mp hm
        symm
        apply List.min?_eq_some_iff.mpr
        constructor
        · rcases Nat.le_total m a with hma | ham
          · rw [Nat.min_eq_left hma]
            exact List.mem_append_left _ hmem
          · rw [Nat.min_eq_right ham]
            exact List.mem_append_right _ (List.mem_singleton_self a)
        · intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact Nat.le_trans (Nat.min_le_left m a) (hle b hb)
          · rw [List.mem_singleton.mp hb]
            exact Nat.min_le_right m a
  · simp only [ha, ↓reduceIte]
    exact h

/-- The admission of a reader keeps a record consistent: it changes neither the reads nor the least read. -/
theorem admit_record_consistent (r : LegacyCellInputs) (address : Nat) (owners : List Nat) (reader : Option Nat)
    (h : r.Consistent) : (r.admit address owners reader).Consistent :=
  h

/-- The trace record is consistent. -/
theorem legacyTraceRecord_consistent (wm : Nat) (refusal : Error) (trace : List Nat) :
    (legacyTraceRecord wm refusal trace).Consistent := by
  unfold legacyTraceRecord
  suffices ∀ (r : LegacyCellInputs), r.Consistent → (trace.foldl (fun r a => r.note a) r).Consistent from
    this _ (opened_consistent wm refusal)
  induction trace with
  | nil => intro r h; exact h
  | cons x rest ih => intro r h; exact ih _ (note_consistent r x h)

theorem AllConsistent.tail {p : Nat × LegacyCellInputs} {rest : List (Nat × LegacyCellInputs)}
    (h : AllConsistent (p :: rest)) : AllConsistent rest :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem noteCellInputsAtOne_consistent (address activation : Nat) :
    ∀ (records : List (Nat × LegacyCellInputs)), AllConsistent records →
      AllConsistent (legacyNoteCellInputsAtOne address activation records)
  | [], h => h
  | (cell, record) :: rest, h => by
    unfold legacyNoteCellInputsAtOne
    split
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact note_consistent record activation (h (cell, record) List.mem_cons_self)
      · exact h q (List.mem_cons_of_mem _ hq)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h (cell, record) List.mem_cons_self
      · exact noteCellInputsAtOne_consistent address activation rest h.tail q hq

theorem foldl_consistent {β : Type} (step : List (Nat × LegacyCellInputs) → β → List (Nat × LegacyCellInputs))
    (hstep : ∀ records b, AllConsistent records → AllConsistent (step records b)) :
    ∀ (l : List β) (records : List (Nat × LegacyCellInputs)), AllConsistent records →
      AllConsistent (l.foldl step records)
  | [], _, h => h
  | b :: l, records, h => foldl_consistent step hstep l (step records b) (hstep records b h)

theorem noteForwarded_consistent : ∀ (fuel address activation : Nat) (records : List (Nat × LegacyCellInputs)),
    AllConsistent records → AllConsistent (legacyNoteForwarded fuel address activation records)
  | 0, _, _, _, h => h
  | Nat.succ fuel, address, activation, records, h => by
    unfold legacyNoteForwarded
    split
    · exact h
    · split
      · exact foldl_consistent _ (fun noted forward hn => noteForwarded_consistent fuel forward activation noted hn)
          _ _ (noteCellInputsAtOne_consistent address activation records h)
      · exact h

theorem noteCellInputsAt_consistent (address activation : Nat) (records : List (Nat × LegacyCellInputs))
    (h : AllConsistent records) : AllConsistent (legacyNoteCellInputsAt address activation records) :=
  noteForwarded_consistent _ address activation records h

theorem admitReaderAt_consistent (address : Nat) (owners : List Nat) (reader : Option Nat) :
    ∀ (records : List (Nat × LegacyCellInputs)), AllConsistent records →
      AllConsistent (legacyAdmitReaderAt address owners reader records)
  | [], h => h
  | (cell, record) :: rest, h => by
    unfold legacyAdmitReaderAt
    split
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact admit_record_consistent record address owners reader (h (cell, record) List.mem_cons_self)
      · exact h q (List.mem_cons_of_mem _ hq)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h (cell, record) List.mem_cons_self
      · exact admitReaderAt_consistent address owners reader rest h.tail q hq

/-- A note on the run's records keeps them consistent. -/
theorem note_records_consistent (inputs : LegacyCellRecords) (cell activation : Nat) (refusal : Error)
    (h : inputs.Consistent) (v : Unit) (out : LegacyCellRecords)
    (hr : inputs.note cell activation refusal = .ok (v, out)) : out.Consistent := by
  unfold LegacyCellRecords.note at hr
  split at hr
  · cases hr
  · cases hr
    exact noteCellInputsAt_consistent cell activation _ h

theorem noteReads_consistent (inputs : LegacyCellRecords) (cell : Nat) (reads : List Nat) (refusal : Error)
    (h : inputs.Consistent) (v : Unit) (out : LegacyCellRecords)
    (hr : inputs.noteReads cell reads refusal = .ok (v, out)) : out.Consistent := by
  unfold LegacyCellRecords.noteReads at hr
  split at hr
  · cases hr
  · cases hr
    exact foldl_consistent _ (fun records id hc => noteCellInputsAt_consistent cell id records hc) _ _ h

/-- The judgment of a reuse keeps the run's records consistent. -/
theorem admit_consistent (inputs : LegacyCellRecords) (cell detachedBefore : Nat) (owners : List Nat)
    (reader : Option Nat) (h : inputs.Consistent) (v : Unit) (out : LegacyCellRecords)
    (hr : inputs.admit cell detachedBefore owners reader = .ok (v, out)) : out.Consistent := by
  unfold LegacyCellRecords.admit at hr
  cases hfind : legacyCellInputsAt? cell inputs.records with
  | none =>
    rw [hfind] at hr
    cases hr
    exact h
  | some record =>
    rw [hfind] at hr
    by_cases hd : record.dependsFor detachedBefore owners = true
    · simp only [hd, ↓reduceIte] at hr
      cases hr
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hr
      cases reader with
      | none =>
        cases hr
        exact admitReaderAt_consistent _ _ _ _ h
      | some own =>
        dsimp only at hr
        cases hn : inputs.noteReads own record.reads record.refusal with
        | error e =>
          rw [hn] at hr
          cases hr
        | ok res =>
          obtain ⟨u, noted⟩ := res
          rw [hn] at hr
          cases hr
          exact admitReaderAt_consistent _ _ _ _ (noteReads_consistent inputs own record.reads record.refusal h u noted hn)

/-! ## 4. The watermark observer -/

/-- On a consistent record the former observer is the one asked of the reads. -/
theorem dependsBelow_agree (r : LegacyCellInputs) (h : r.Consistent) (w : Nat) :
    r.dependsBelow w = r.erase.dependsBelow w := by
  unfold LegacyCellInputs.dependsBelow CellInputs.dependsBelow
  unfold LegacyCellInputs.Consistent at h
  simp only [erase_reads]
  rw [h]
  cases hm : r.reads.min? with
  | none => simp [List.min?_eq_none_iff.mp hm]
  | some m =>
    obtain ⟨hmem, hle⟩ := List.min?_eq_some_iff.mp hm
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.any_eq_true]
    constructor
    · intro hw
      exact ⟨m, hmem, hw⟩
    · rintro ⟨x, hx, hw⟩
      exact Nat.lt_of_le_of_lt (hle x hx) hw

/-- **THE OBSERVER IS RECOVERED EXACTLY ON THE CONSISTENT DOMAIN.** The former observer and the one asked of
    the reads agree at every watermark exactly when the record is consistent: agreement everywhere pins
    the least read down to the least of the reads. -/
theorem dependsBelow_agree_iff_consistent (r : LegacyCellInputs) :
    (∀ w, r.dependsBelow w = r.erase.dependsBelow w) ↔ r.Consistent := by
  refine ⟨fun h => ?_, fun h w => dependsBelow_agree r h w⟩
  unfold LegacyCellInputs.Consistent
  have hiff : ∀ w, r.dependsBelow w = true ↔ ∃ x ∈ r.reads, x < w := by
    intro w
    rw [h w]
    simp [CellInputs.dependsBelow, List.any_eq_true]
  cases hl : r.least with
  | none =>
    symm
    apply List.min?_eq_none_iff.mpr
    cases hr : r.reads with
    | nil => rfl
    | cons x rest =>
      have := (hiff (x + 1)).mpr ⟨x, by rw [hr]; exact List.mem_cons_self, Nat.lt_succ_self x⟩
      simp [LegacyCellInputs.dependsBelow, hl] at this
  | some l =>
    symm
    apply List.min?_eq_some_iff.mpr
    have hbelow : ∀ w, l < w ↔ ∃ x ∈ r.reads, x < w := by
      intro w
      rw [← hiff w]
      simp [LegacyCellInputs.dependsBelow, hl]
    obtain ⟨x, hx, hxl⟩ := (hbelow (l + 1)).mp (Nat.lt_succ_self l)
    have hge : ∀ b ∈ r.reads, l ≤ b := by
      intro b hb
      apply Nat.le_of_not_lt
      intro hbl
      have := (hbelow l).mpr ⟨b, hb, hbl⟩
      exact Nat.lt_irrefl l this
    have hxeq : x = l := Nat.le_antisymm (Nat.le_of_lt_succ hxl) (hge x hx)
    exact ⟨hxeq ▸ hx, hge⟩

/-- The observer's refusal: the same equivalence, on the same domain. -/
theorem refusalFor_agree_iff_consistent (r : LegacyCellInputs) :
    (∀ w, r.refusalFor w = r.erase.refusalFor w) ↔ r.Consistent := by
  rw [← dependsBelow_agree_iff_consistent]
  constructor
  · intro h w
    have := h w
    unfold LegacyCellInputs.refusalFor CellInputs.refusalFor at this
    cases h1 : r.dependsBelow w <;> cases h2 : r.erase.dependsBelow w <;> simp_all
  · intro h w
    unfold LegacyCellInputs.refusalFor CellInputs.refusalFor
    rw [h w]
    rfl

/-- The former record of a trace erases to the current one: the note commutes with erasure (§ 5). -/
theorem erase_note (r : LegacyCellInputs) (a : Nat) : (r.note a).erase = r.erase.note a := by
  unfold LegacyCellInputs.note CellInputs.note
  by_cases ha : a < r.watermark
  · simp only [ha, ↓reduceIte, erase_watermark]
    rfl
  · simp only [ha, ↓reduceIte, erase_watermark]

theorem erase_legacyTraceRecord (wm : Nat) (refusal : Error) (trace : List Nat) :
    (legacyTraceRecord wm refusal trace).erase = RetainedCellReuse.traceRecord wm refusal trace := by
  unfold legacyTraceRecord RetainedCellReuse.traceRecord
  suffices ∀ (r : LegacyCellInputs), (trace.foldl (fun r a => r.note a) r).erase =
      trace.foldl (fun r a => r.note a) r.erase from this _
  induction trace with
  | nil => intro r; rfl
  | cons x rest ih => intro r; rw [List.foldl_cons, List.foldl_cons, ih, erase_note]

/-- **THE FORMER TRACE LAW, RECOVERED.** HEAD's `trace_dependsBelow`, over the former representation: the
    former record of a trace answers every watermark as the current one does. -/
theorem legacy_trace_dependsBelow (wm : Nat) (refusal : Error) (w : Nat) (trace : List Nat) :
    (legacyTraceRecord wm refusal trace).dependsBelow w =
      trace.any (fun a => decide (a < wm) && decide (a < w)) := by
  rw [dependsBelow_agree _ (legacyTraceRecord_consistent wm refusal trace), erase_legacyTraceRecord,
    RetainedCellReuse.trace_dependsBelow]

/-- HEAD's `trace_refusalFor`, over the former representation. -/
theorem legacy_trace_refusalFor (wm : Nat) (refusal : Error) (w : Nat) (trace : List Nat) :
    (legacyTraceRecord wm refusal trace).refusalFor w =
      if trace.any (fun a => decide (a < wm) && decide (a < w)) then some refusal else none := by
  have h := (refusalFor_agree_iff_consistent _).mpr (legacyTraceRecord_consistent wm refusal trace) w
  rw [h, erase_legacyTraceRecord, RetainedCellReuse.trace_refusalFor]

/-- **OFF THE DOMAIN, THE LEAST READ CONTRADICTS THE READS.** A synthetic former record with a least read
    and no read: the former observer reports a dependency the reads do not have. -/
theorem synthetic_least_without_reads :
    let r : LegacyCellInputs := { watermark := 1, refusal := .divByZero, least := some 0 }
    ¬ r.Consistent ∧ r.dependsBelow 1 = true ∧ r.erase.dependsBelow 1 = false := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  cases h

/-- A synthetic former record with a read and no least read: the former observer misses the dependency the
    reads record. -/
theorem synthetic_reads_without_least :
    let r : LegacyCellInputs := { watermark := 4, refusal := .divByZero, reads := [3] }
    ¬ r.Consistent ∧ r.dependsBelow 4 = false ∧ r.erase.dependsBelow 4 = true := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  cases h

/-! ### The HEAD laws that accepted arbitrary records, kept over the former representation

HEAD's `dependsBelow_default`, `refusalFor_default` and `dependsBelow_note` were stated for EVERY record,
consistent or not. Their statements are kept here verbatim over the frozen record, with HEAD's proofs;
their current counterparts hold for every current record (`RetainedCellReuse`). -/

theorem legacy_dependsBelow_default (r : LegacyCellInputs) : r.dependsBelow 0 = false := by
  unfold LegacyCellInputs.dependsBelow
  split <;> simp

theorem legacy_refusalFor_default (r : LegacyCellInputs) : r.refusalFor 0 = none := by
  unfold LegacyCellInputs.refusalFor
  rw [legacy_dependsBelow_default]
  rfl

theorem legacy_dependsBelow_note (r : LegacyCellInputs) (a w : Nat) :
    (r.note a).dependsBelow w = (r.dependsBelow w || (decide (a < r.watermark) && decide (a < w))) := by
  unfold LegacyCellInputs.note LegacyCellInputs.dependsBelow
  by_cases ha : a < r.watermark
  · simp only [ha, ↓reduceIte]
    cases hl : r.least with
    | none => simp
    | some l =>
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, true_and]
      omega
  · simp [ha]

/-- The former `answers_foldl` allowed an arbitrary initial record that answered like a prefix,
    even when its stored reads contradicted that prefix. This stronger equation keeps its
    initial answer explicitly. Substituting the prefix answer and `List.any_append` gives
    the former conclusion at every watermark. -/
theorem legacy_fold_observer (r : LegacyCellInputs) (trace : List Nat) (w : Nat) :
    let out := trace.foldl LegacyCellInputs.note r
    out.watermark = r.watermark ∧ out.dependsBelow w =
      (r.dependsBelow w || trace.any (fun a => decide (a < r.watermark) && decide (a < w))) := by
  induction trace generalizing r with
  | nil => simp
  | cons a rest ih =>
    have hwm : (r.note a).watermark = r.watermark := by
      unfold LegacyCellInputs.note
      split <;> rfl
    obtain ⟨hm, ho⟩ := ih (r.note a)
    exact ⟨hm.trans hwm, by simpa only [List.foldl_cons, List.any_cons, legacy_dependsBelow_note,
      hwm, Bool.or_assoc] using ho⟩

/-- The old prefix contract, with its original hypotheses, including on inconsistent records. -/
theorem legacy_answers_foldl (wm : Nat) (trace : List Nat) (r : LegacyCellInputs) (q : List Nat)
    (hwm : r.watermark = wm)
    (hq : ∀ w, r.dependsBelow w = q.any (fun a => decide (a < wm) && decide (a < w))) :
    let out := trace.foldl LegacyCellInputs.note r
    out.watermark = wm ∧ ∀ w, out.dependsBelow w =
      (q ++ trace).any (fun a => decide (a < wm) && decide (a < w)) :=
  ⟨(legacy_fold_observer r trace 0).1.trans hwm, fun w => by
    rw [(legacy_fold_observer r trace w).2, hwm, hq, List.any_append]⟩

/-! ## 5. Every other operation commutes with erasure, on every former record -/

theorem dependsFor_erase (r : LegacyCellInputs) (w : Nat) (owners : List Nat) :
    r.erase.dependsFor w owners = r.dependsFor w owners := rfl

theorem erase_admit (r : LegacyCellInputs) (address : Nat) (owners : List Nat) (reader : Option Nat) :
    (r.admit address owners reader).erase = r.erase.admit address owners reader := rfl

/-- The lookup by cell address finds the erasure of the former record at that address, or none in both. -/
theorem cellInputsAt?_erase (address : Nat) :
    ∀ (records : List (Nat × LegacyCellInputs)),
      cellInputsAt? address (eraseRecords records) = (legacyCellInputsAt? address records).map LegacyCellInputs.erase
  | [] => rfl
  | (cell, record) :: rest => by
    simp only [eraseRecords_cons, cellInputsAt?, legacyCellInputsAt?]
    split
    · rfl
    · exact cellInputsAt?_erase address rest

theorem noteCellInputsAtOne_erase (address activation : Nat) :
    ∀ (records : List (Nat × LegacyCellInputs)),
      noteCellInputsAtOne address activation (eraseRecords records) =
        eraseRecords (legacyNoteCellInputsAtOne address activation records)
  | [] => rfl
  | (cell, record) :: rest => by
    simp only [eraseRecords_cons, noteCellInputsAtOne, legacyNoteCellInputsAtOne]
    split
    · rw [eraseRecords_cons, erase_note]
    · rw [eraseRecords_cons, noteCellInputsAtOne_erase address activation rest]

theorem foldl_eraseRecords {β : Type} (f : List (Nat × CellInputs) → β → List (Nat × CellInputs))
    (g : List (Nat × LegacyCellInputs) → β → List (Nat × LegacyCellInputs))
    (h : ∀ records b, f (eraseRecords records) b = eraseRecords (g records b)) :
    ∀ (l : List β) (records : List (Nat × LegacyCellInputs)),
      l.foldl f (eraseRecords records) = eraseRecords (l.foldl g records)
  | [], _ => rfl
  | b :: l, records => by
    rw [List.foldl_cons, List.foldl_cons, h, foldl_eraseRecords f g h l]

/-- THE FORWARDED NOTE commutes with erasure: the same records are noted, in the same order, to the same depth. -/
theorem noteForwarded_erase : ∀ (fuel address activation : Nat) (records : List (Nat × LegacyCellInputs)),
    noteForwarded fuel address activation (eraseRecords records) =
      eraseRecords (legacyNoteForwarded fuel address activation records)
  | 0, _, _, _ => rfl
  | Nat.succ fuel, address, activation, records => by
    simp only [noteForwarded, legacyNoteForwarded, cellInputsAt?_erase]
    cases legacyCellInputsAt? address records with
    | none => rfl
    | some record =>
      by_cases hw : activation < record.watermark
      · simp only [Option.map_some, erase_watermark, erase_forwards, hw, ↓reduceIte]
        rw [noteCellInputsAtOne_erase]
        exact foldl_eraseRecords (fun noted forward => noteForwarded fuel forward activation noted)
          (fun noted forward => legacyNoteForwarded fuel forward activation noted)
          (fun noted forward => noteForwarded_erase fuel forward activation noted) _ _
      · simp only [Option.map_some, erase_watermark, hw, ↓reduceIte]

theorem noteCellInputsAt_erase (address activation : Nat) (records : List (Nat × LegacyCellInputs)) :
    noteCellInputsAt address activation (eraseRecords records) =
      eraseRecords (legacyNoteCellInputsAt address activation records) := by
  unfold noteCellInputsAt legacyNoteCellInputsAt
  rw [eraseRecords_length, noteForwarded_erase]

/-- THE LATE REFUSAL is decided alike: it reads the watermarks, readers and forwards, which erasure keeps. -/
theorem lateRefusedFrom_erase : ∀ (fuel address activation : Nat) (records : List (Nat × LegacyCellInputs)),
    lateRefusedFrom fuel address activation (eraseRecords records) =
      legacyLateRefusedFrom fuel address activation records
  | 0, _, _, _ => rfl
  | Nat.succ fuel, address, activation, records => by
    simp only [lateRefusedFrom, legacyLateRefusedFrom, cellInputsAt?_erase]
    cases legacyCellInputsAt? address records with
    | none => rfl
    | some record =>
      have ih : ∀ forward, lateRefusedFrom fuel forward activation (eraseRecords records) =
          legacyLateRefusedFrom fuel forward activation records :=
        fun forward => lateRefusedFrom_erase fuel forward activation records
      simp only [Option.map_some, erase_watermark, erase_readers, erase_forwards, ih]
      rfl

theorem lateRefused_erase (inputs : LegacyCellRecords) (address activation : Nat) :
    inputs.erase.lateRefused address activation = inputs.lateRefused address activation := by
  unfold CellRecords.lateRefused LegacyCellRecords.lateRefused LegacyCellRecords.erase
  simp only [eraseRecords_length, lateRefusedFrom_erase]

/-- The erasure of a record step's outcome: the same refusal, or the same value with the erased records. -/
def eraseStep {α : Type} (o : Except Error (α × LegacyCellRecords)) : Except Error (α × CellRecords) :=
  o.map (fun p => (p.1, p.2.erase))

@[simp] theorem eraseStep_error {α : Type} (e : Error) : eraseStep (.error e : Except Error (α × LegacyCellRecords)) = .error e := rfl
@[simp] theorem eraseStep_ok {α : Type} (v : α) (out : LegacyCellRecords) : eraseStep (.ok (v, out)) = .ok (v, out.erase) := rfl

/-- **THE NOTE CORRESPONDS**: refused with the same refusal exactly when the former note is, and otherwise
    the erasure of the former records noted. -/
theorem note_erase (inputs : LegacyCellRecords) (cell activation : Nat) (refusal : Error) :
    inputs.erase.note cell activation refusal = eraseStep (inputs.note cell activation refusal) := by
  unfold CellRecords.note LegacyCellRecords.note
  rw [lateRefused_erase]
  by_cases hl : inputs.lateRefused cell activation = true
  · rw [ite_eq_left hl, ite_eq_left hl]
    rfl
  · rw [ite_eq_right hl, ite_eq_right hl, eraseStep_ok]
    exact congrArg (fun records =>
        (Except.ok ((), ({ records := records, serving := inputs.serving } : CellRecords)) :
          Except Error (Unit × CellRecords)))
      (noteCellInputsAt_erase cell activation inputs.records)

/-- An admitted access's notes correspond likewise. -/
theorem noteReads_erase (inputs : LegacyCellRecords) (cell : Nat) (reads : List Nat) (refusal : Error) :
    inputs.erase.noteReads cell reads refusal = eraseStep (inputs.noteReads cell reads refusal) := by
  unfold CellRecords.noteReads LegacyCellRecords.noteReads
  have hl : inputs.erase.lateRefused cell = inputs.lateRefused cell := funext (lateRefused_erase inputs cell)
  rw [hl]
  by_cases hr : reads.any (inputs.lateRefused cell) = true
  · rw [ite_eq_left hr, ite_eq_left hr]
    rfl
  · rw [ite_eq_right hr, ite_eq_right hr, eraseStep_ok]
    exact congrArg (fun records =>
        (Except.ok ((), ({ records := records, serving := inputs.serving } : CellRecords)) :
          Except Error (Unit × CellRecords)))
      (foldl_eraseRecords (fun records id => noteCellInputsAt cell id records)
        (fun records id => legacyNoteCellInputsAt cell id records)
        (fun records id => noteCellInputsAt_erase cell id records) reads inputs.records)

theorem admitReaderAt_erase (address : Nat) (owners : List Nat) (reader : Option Nat) :
    ∀ (records : List (Nat × LegacyCellInputs)),
      admitReaderAt address owners reader (eraseRecords records) =
        eraseRecords (legacyAdmitReaderAt address owners reader records)
  | [] => rfl
  | (cell, record) :: rest => by
    simp only [eraseRecords_cons, admitReaderAt, legacyAdmitReaderAt]
    split
    · rw [eraseRecords_cons, erase_admit]
    · rw [eraseRecords_cons, admitReaderAt_erase address owners reader rest]

/-- **THE JUDGMENT CORRESPONDS**: a reuse is refused with the same refusal, before anything else, exactly
    when the former judgment refuses it, and otherwise admitted with the erasure of the former records. -/
theorem admit_erase (inputs : LegacyCellRecords) (cell detachedBefore : Nat) (owners : List Nat) (reader : Option Nat) :
    inputs.erase.admit cell detachedBefore owners reader =
      eraseStep (inputs.admit cell detachedBefore owners reader) := by
  unfold CellRecords.admit LegacyCellRecords.admit
  rw [LegacyCellRecords.erase_records, cellInputsAt?_erase]
  cases legacyCellInputsAt? cell inputs.records with
  | none => rfl
  | some record =>
    by_cases hd : record.dependsFor detachedBefore owners = true
    · simp only [Option.map_some, dependsFor_erase, erase_refusal, hd, ↓reduceIte]
      rfl
    · simp only [Option.map_some, dependsFor_erase, erase_refusal, erase_reads, hd, Bool.false_eq_true,
        ↓reduceIte]
      cases reader with
      | none =>
        exact congrArg (fun records =>
            (Except.ok ((), ({ records := records, serving := inputs.serving } : CellRecords)) :
              Except Error (Unit × CellRecords)))
          (admitReaderAt_erase cell (owners.filter (· < detachedBefore)) none inputs.records)
      | some own =>
        dsimp only
        rw [noteReads_erase]
        cases inputs.noteReads own record.reads record.refusal with
        | error e => rfl
        | ok res =>
          obtain ⟨u, noted⟩ := res
          exact congrArg (fun records =>
              (Except.ok ((), ({ records := records, serving := noted.serving } : CellRecords)) :
                Except Error (Unit × CellRecords)))
            (admitReaderAt_erase cell (owners.filter (· < detachedBefore)) (some own) noted.records)

/-- The opening of a record corresponds: the erasure of the former opened record is the current one. -/
theorem erase_opened (watermark : Nat) (refusal : Error) :
    (legacyOpened watermark refusal).erase = { watermark := watermark, refusal := refusal } := rfl

/-! ## 6. States and steps -/

/-- The former `EvalState`, over the former records. -/
structure LegacyEvalState where
  needs : Array NeedCell := #[]
  zeroArgPropertyCache : ZeroArgPropertyCache := []
  activeZeroArgProperties : List ZeroArgPropertyCacheKey := []
  nextBindingContext : Nat := 1
  lexicalActivations : Array ParameterActivation := #[]
  nextRuntimeDeclaration : Nat := 0
  aliasCells : List (String × Nat) := []
  tickCounter : Nat := 0
  cellInputs : LegacyCellRecords := {}

/-- ERASURE of a state: every field kept, the records erased. The former alias table is keyed by
    text; since ledger E-36 the current one is keyed by `AliasBindingCellKey`, so erasure translates it
    row by row (`AliasBindingCellKeyCorrespondence.cellsOf`: order, duplicates, malformed rows and
    addresses kept). -/
def LegacyEvalState.erase (s : LegacyEvalState) : EvalState :=
  { needs := s.needs, zeroArgPropertyCache := s.zeroArgPropertyCache,
    activeZeroArgProperties := s.activeZeroArgProperties, nextBindingContext := s.nextBindingContext,
    lexicalActivations := s.lexicalActivations, nextRuntimeDeclaration := s.nextRuntimeDeclaration,
    aliasCells := AliasBindingCellKeyCorrespondence.cellsOf s.aliasCells, tickCounter := s.tickCounter,
    cellInputs := s.cellInputs.erase }

/-- DERIVATION of a state: every field kept, the records derived, the alias table written back as text
    (`AliasBindingCellKeyCorrespondence.textsOf`, the inverse of `cellsOf`). -/
def withLeastState (s : EvalState) : LegacyEvalState :=
  { needs := s.needs, zeroArgPropertyCache := s.zeroArgPropertyCache,
    activeZeroArgProperties := s.activeZeroArgProperties, nextBindingContext := s.nextBindingContext,
    lexicalActivations := s.lexicalActivations, nextRuntimeDeclaration := s.nextRuntimeDeclaration,
    aliasCells := AliasBindingCellKeyCorrespondence.textsOf s.aliasCells, tickCounter := s.tickCounter,
    cellInputs := withLeastInputs s.cellInputs }

/-- Every record of the state is consistent. -/
def LegacyEvalState.Consistent (s : LegacyEvalState) : Prop :=
  s.cellInputs.Consistent

/-! ADDRESS VALIDITY. A former state has the heap, activations and cache of its erasure, the alias cells of its
erasure row by row at the same addresses (`erase_aliasCells`, `erase_aliasCells_text`), and its records sit at the
same cell addresses (`erase_cellAddresses`). -/

@[simp] theorem erase_needs (s : LegacyEvalState) : s.erase.needs = s.needs := rfl
@[simp] theorem erase_lexicalActivations (s : LegacyEvalState) : s.erase.lexicalActivations = s.lexicalActivations := rfl
@[simp] theorem erase_zeroArgPropertyCache (s : LegacyEvalState) : s.erase.zeroArgPropertyCache = s.zeroArgPropertyCache := rfl
@[simp] theorem erase_aliasCells (s : LegacyEvalState) :
    s.erase.aliasCells = AliasBindingCellKeyCorrespondence.cellsOf s.aliasCells := rfl
/-- The former statement of `erase_aliasCells`, read back as text: erasure keeps the alias table. -/
theorem erase_aliasCells_text (s : LegacyEvalState) :
    AliasBindingCellKeyCorrespondence.textsOf s.erase.aliasCells = s.aliasCells :=
  AliasBindingCellKeyCorrespondence.textsOf_cellsOf s.aliasCells
@[simp] theorem erase_cellInputs (s : LegacyEvalState) : s.erase.cellInputs = s.cellInputs.erase := rfl
@[simp] theorem erase_serving (s : LegacyEvalState) : s.erase.cellInputs.serving = s.cellInputs.serving := rfl

theorem erase_withLeastState (s : EvalState) : (withLeastState s).erase = s := by
  cases s
  simp only [withLeastState, LegacyEvalState.erase, erase_withLeastInputs,
    AliasBindingCellKeyCorrespondence.cellsOf_textsOf]

/-- Derivation after erasure changes the records only: the alias table reads back as its text rows. -/
theorem withLeastState_erase (s : LegacyEvalState) :
    withLeastState s.erase = { s with cellInputs := withLeastInputs s.cellInputs.erase } := by
  cases s
  simp only [withLeastState, LegacyEvalState.erase, AliasBindingCellKeyCorrespondence.textsOf_cellsOf]

theorem withLeastState_consistent (s : EvalState) : (withLeastState s).Consistent :=
  consistent_withLeastRecords _

/-- **THE CONSISTENT STATES ARE THE DERIVED ONES.** -/
theorem consistent_state_iff_derived (s : LegacyEvalState) : s.Consistent ↔ withLeastState s.erase = s := by
  constructor
  · intro h
    rw [withLeastState_erase]
    obtain ⟨n, z, az, nb, la, nr, ac, tc, ⟨recs, serv⟩⟩ := s
    exact congrArg (fun records => ({
        needs := n, zeroArgPropertyCache := z, activeZeroArgProperties := az, nextBindingContext := nb,
        lexicalActivations := la, nextRuntimeDeclaration := nr, aliasCells := ac, tickCounter := tc,
        cellInputs := { records := records, serving := serv } } : LegacyEvalState))
      (withLeastRecords_eraseRecords recs h)
  · intro h
    rw [← h]
    exact withLeastState_consistent _

/-- The empty state (a run's entry state, and the state `EvalM.incomplete` reports) erases to the empty
    state, and is consistent. -/
theorem erase_empty : ({} : LegacyEvalState).erase = EvalState.empty := rfl

theorem empty_consistent : ({} : LegacyEvalState).Consistent := by
  intro p hp
  cases hp

/-- The former `EvalState.lateRefusedFor`. -/
def LegacyEvalState.lateRefusedFor (s : LegacyEvalState) (ctx : EvalCtx) (activation : Nat) : Bool :=
  match ctx.inputRecord with
  | none => false
  | some cell => s.cellInputs.lateRefused cell activation

/-- The former `EvalState.noteInput`. -/
def LegacyEvalState.noteInput (s : LegacyEvalState) (ctx : EvalCtx) (activation : Nat) : LegacyEvalState :=
  match ctx.inputRecord with
  | none => s
  | some cell =>
      { s with cellInputs := { s.cellInputs with records := legacyNoteCellInputsAt cell activation s.cellInputs.records } }

theorem lateRefusedFor_erase (s : LegacyEvalState) (ctx : EvalCtx) (activation : Nat) :
    s.erase.lateRefusedFor ctx activation = s.lateRefusedFor ctx activation := by
  unfold EvalState.lateRefusedFor LegacyEvalState.lateRefusedFor
  cases ctx.inputRecord with
  | none => rfl
  | some cell => exact lateRefused_erase s.cellInputs cell activation

theorem noteInput_erase (s : LegacyEvalState) (ctx : EvalCtx) (activation : Nat) :
    (s.noteInput ctx activation).erase = s.erase.noteInput ctx activation := by
  unfold EvalState.noteInput LegacyEvalState.noteInput
  cases ctx.inputRecord with
  | none => rfl
  | some cell =>
    exact congrArg (fun records => ({ s.erase with cellInputs := { records := records, serving := s.cellInputs.serving } } : EvalState))
      (noteCellInputsAt_erase cell activation s.cellInputs.records).symm


/-- The former `EvalM`, over the former state; its instances are HEAD's, verbatim. -/
structure LegacyEvalM (α : Type) where
  runState : ExceptT Error (StateM LegacyEvalState) α

instance : Monad LegacyEvalM where
  pure a := ⟨pure a⟩
  bind m f := ⟨m.runState >>= fun a => (f a).runState⟩

instance : MonadStateOf LegacyEvalState LegacyEvalM where
  get := ⟨get⟩
  set s := ⟨set s⟩
  modifyGet f := ⟨modifyGet f⟩

instance : MonadExceptOf Error LegacyEvalM where
  throw err := ⟨throw err⟩
  -- R7: an incomplete outcome passes through every handler unobserved.
  tryCatch m handler := ⟨fun state =>
    match m.runState state with
    | (.error err, next) =>
        if (Except.error err : Except Error Unit).isIncomplete then (.error err, next)
        else (handler err).runState next
    | (.ok a, next) => (.ok a, next)⟩

/-- The former `evalAttempt`. -/
def legacyEvalAttempt {A : Type} (m : LegacyEvalM A) : LegacyEvalM (Except Error A) :=
  ⟨fun state =>
    let (result, nextState) := m.runState state
    -- R7: an incomplete outcome is not a failure the probe can capture; it propagates.
    if result.isIncomplete then (.error .fuelExhausted, nextState) else (.ok result, nextState)⟩

/-- The former `cellInputsStep`. -/
def legacyCellInputsStep {α : Type} (step : LegacyCellRecords → Except Error (α × LegacyCellRecords)) : LegacyEvalM α :=
  ⟨fun s =>
    match step s.cellInputs with
    | .error refusal => (.error refusal, s)
    | .ok (value, inputs) => (.ok value, { s with cellInputs := inputs })⟩

/-- The former `noteCellInput`. -/
def legacyNoteCellInput (ctx : EvalCtx) (activation : Nat) (refusal : Error) : LegacyEvalM Unit :=
  match ctx.inputRecord with
  | none => pure ()
  | some cell => legacyCellInputsStep (fun inputs => inputs.note cell activation refusal)

/-- The former `recordCellInputs`. -/
def legacyRecordCellInputs (address watermark : Nat) (refusal : Error) : LegacyEvalM Unit :=
  legacyCellInputsStep (fun inputs => .ok ((),
    { inputs with records := (address, { watermark := watermark, refusal := refusal }) :: inputs.records }))

/-- The former `judgeRetainedCellReuse`. -/
def legacyJudgeRetainedCellReuse (cell : Nat) (ctx : EvalCtx) : LegacyEvalM Unit :=
  legacyCellInputsStep (fun inputs => inputs.admit cell ctx.detachedBefore ctx.detachedOwners ctx.inputRecord)

/-- The former `servingDetached`. -/
def legacyServingDetached {α : Type} (owners : List Nat) (evaluation : LegacyEvalM α) : LegacyEvalM α :=
  get >>= fun entered =>
    -- Keep the membership decision in the field it controls. Evaluating an unrelated value or
    -- publishing its cache entry does not inspect the wired owners of a structural receiver.
    let served := owners.all entered.cellInputs.serving.contains
    legacyCellInputsStep (fun inputs => .ok ((), { inputs with serving :=
      if served then inputs.serving else owners ++ inputs.serving })) >>= fun _ =>
    legacyEvalAttempt evaluation >>= fun outcome =>
    legacyCellInputsStep (fun inputs => .ok ((), { inputs with serving :=
      if served then inputs.serving else entered.cellInputs.serving })) >>= fun _ =>
    match outcome with
    | .ok value => pure value
    | .error err => throw err

/-- The former `reuseRetainedCell`. -/
def legacyReuseRetainedCell {α : Type} (cell : Nat) (ctx : EvalCtx) (channel : LegacyEvalM α) : LegacyEvalM α :=
  legacyJudgeRetainedCellReuse cell ctx >>= fun _ =>
  legacyServingDetached ctx.servingOwners channel

/-- The former `noteMemberAccess`. -/
def legacyNoteMemberAccess (ctx : EvalCtx) (reads : List Nat) (refusal : Error) : LegacyEvalM Unit :=
  match ctx.inputRecord with
  | none => pure ()
  | some cell =>
      legacyCellInputsStep fun inputs => inputs.noteReads cell reads refusal

/-- The former `noteOpenAdmission`. -/
def legacyNoteOpenAdmission (ctx : EvalCtx) (admission : OpenAdmission) : LegacyEvalM Unit :=
  match ctx.inputRecord with
  | none => pure ()
  | some cell => legacyCellInputsStep fun inputs => inputs.noteReads cell admission.reads admission.refusal

/-- The former `noteOpenAccess`. -/
def legacyNoteOpenAccess (ctx : EvalCtx) (resolved : ResolvedProperty) : LegacyEvalM Unit :=
  match resolved.openAccess with
  | some access => do
      resolved.openAdmissions.forM (legacyNoteOpenAdmission ctx)
      legacyNoteMemberAccess ctx access.reads access.refusal
  | none => pure ()

/-- The former `noteLocalOnlyRead`. -/
def legacyNoteLocalOnlyRead (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) : LegacyEvalM Unit :=
  match nearestActivation? resolvedAlgorithm.parent with
  | some id => legacyNoteCellInput ctx id (Error.localOnlyProperty detachedReadDescription binding.name binding.exposure)
  | none => pure ()

/-! ### Running former computations -/

theorem LegacyEvalM.bind_runState {α β : Type} (m : LegacyEvalM α) (f : α → LegacyEvalM β) (s : LegacyEvalState) :
    (m >>= f).runState s =
      (match m.runState s with
       | (.ok a, next) => (f a).runState next
       | (.error e, next) => (.error e, next)) := by
  show (ExceptT.bind m.runState (fun a => (f a).runState)).run s = _
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, bind, StateT.bind]
  rcases m.runState s with ⟨r, next⟩
  cases r <;> rfl

theorem legacy_pure_runState {α : Type} (a : α) (s : LegacyEvalState) :
    (pure a : LegacyEvalM α).runState s = (.ok a, s) := rfl

theorem legacy_throw_runState {α : Type} (e : Error) (s : LegacyEvalState) :
    (throw e : LegacyEvalM α).runState s = (.error e, s) := rfl

theorem legacy_get_runState (s : LegacyEvalState) :
    (get : LegacyEvalM LegacyEvalState).runState s = (.ok s, s) := rfl

theorem legacyEvalAttempt_run {α : Type} (m : LegacyEvalM α) (s : LegacyEvalState) :
    (legacyEvalAttempt m).runState s =
      (if (m.runState s).1.isIncomplete then (.error .fuelExhausted, (m.runState s).2)
       else (.ok (m.runState s).1, (m.runState s).2)) := rfl

theorem current_evalAttempt_run {α : Type} (m : EvalM α) (s : EvalState) :
    (KatLang.evalAttempt m).runState s =
      (if (m.runState s).1.isIncomplete then (.error .fuelExhausted, (m.runState s).2)
       else (.ok (m.runState s).1, (m.runState s).2)) := rfl

theorem legacyCellInputsStep_run {α : Type} (step : LegacyCellRecords → Except Error (α × LegacyCellRecords))
    (s : LegacyEvalState) :
    (legacyCellInputsStep step).runState s =
      match step s.cellInputs with
      | .error refusal => (.error refusal, s)
      | .ok (value, inputs) => (.ok value, { s with cellInputs := inputs }) := rfl

/-! ### Correspondence -/

/-- The erasure of a former answer. -/
def eraseAnswer {α : Type} (r : Except Error α × LegacyEvalState) : Except Error α × EvalState :=
  (r.1, r.2.erase)

/-- **CORRESPONDENCE.** From every former state, the current computation run from its erasure has the
    former's outcome — the same value or the same error — and ends in the erasure of its final state. -/
def Corresponds {α : Type} (old : LegacyEvalM α) (new : EvalM α) : Prop :=
  ∀ s, new.runState s.erase = eraseAnswer (old.runState s)

theorem Corresponds.pure {α : Type} (a : α) : Corresponds (pure a : LegacyEvalM α) (pure a : EvalM α) :=
  fun _ => rfl

theorem Corresponds.throw {α : Type} (e : Error) : Corresponds (throw e : LegacyEvalM α) (throw e : EvalM α) :=
  fun _ => rfl

theorem Corresponds.bind {α β : Type} {m : LegacyEvalM α} {m' : EvalM α} {f : α → LegacyEvalM β}
    {f' : α → EvalM β} (hm : Corresponds m m') (hf : ∀ a, Corresponds (f a) (f' a)) :
    Corresponds (m >>= f) (m' >>= f') := by
  intro s
  rw [EvalM.bind_runState, LegacyEvalM.bind_runState, hm s]
  rcases m.runState s with ⟨o, t⟩
  cases o with
  | error e => rfl
  | ok a => exact hf a t

theorem Corresponds.evalAttempt {α : Type} {m : LegacyEvalM α} {m' : EvalM α} (hm : Corresponds m m') :
    Corresponds (legacyEvalAttempt m) (KatLang.evalAttempt m') := by
  intro s
  rw [current_evalAttempt_run, legacyEvalAttempt_run, hm s]
  rcases m.runState s with ⟨o, t⟩
  show (if o.isIncomplete then ((Except.error Error.fuelExhausted : Except Error (Except Error α)), t.erase)
      else (Except.ok o, t.erase)) =
    eraseAnswer (if o.isIncomplete then ((Except.error Error.fuelExhausted : Except Error (Except Error α)), t)
      else (Except.ok o, t))
  cases o.isIncomplete <;> rfl

theorem Corresponds.forM {β : Type} {f : β → LegacyEvalM Unit} {f' : β → EvalM Unit}
    (hf : ∀ b, Corresponds (f b) (f' b)) : ∀ (l : List β), Corresponds (l.forM f) (l.forM f')
  | [] => Corresponds.pure ()
  | b :: l => Corresponds.bind (hf b) (fun _ => Corresponds.forM hf l)

/-- A former computation that reads the state corresponds when each of its continuations does at the
    erasure of the state it read. -/
theorem Corresponds.get_bind {α : Type} {f : LegacyEvalState → LegacyEvalM α} {f' : EvalState → EvalM α}
    (h : ∀ s, Corresponds (f s) (f' s.erase)) : Corresponds (get >>= f) (get >>= f') := by
  intro s
  rw [EvalM.bind_runState, LegacyEvalM.bind_runState]
  exact h s s

/-- **A RECORD STEP CORRESPONDS** whenever its two steps do on every former record set: the same refusal in
    the state it started from, or the same value with the erased records. -/
theorem Corresponds.cellInputsStep {α : Type} {step : LegacyCellRecords → Except Error (α × LegacyCellRecords)}
    {step' : CellRecords → Except Error (α × CellRecords)} (h : ∀ inputs, step' inputs.erase = eraseStep (step inputs)) :
    Corresponds (legacyCellInputsStep step) (cellInputsStep step') := by
  intro s
  rw [cellInputsStep_run, legacyCellInputsStep_run, erase_cellInputs, h]
  cases step s.cellInputs with
  | error e => rfl
  | ok res => obtain ⟨v, out⟩ := res; rfl

theorem noteCellInput_corresponds (ctx : EvalCtx) (activation : Nat) (refusal : Error) :
    Corresponds (legacyNoteCellInput ctx activation refusal) (noteCellInput ctx activation refusal) := by
  unfold legacyNoteCellInput noteCellInput
  cases ctx.inputRecord with
  | none => exact Corresponds.pure ()
  | some cell =>
    exact Corresponds.cellInputsStep (step := fun inputs => inputs.note cell activation refusal)
      (step' := fun inputs => inputs.note cell activation refusal)
      (fun inputs => note_erase inputs cell activation refusal)

theorem noteLocalOnlyRead_corresponds (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) :
    Corresponds (legacyNoteLocalOnlyRead binding a ctx) (noteLocalOnlyRead binding a ctx) := by
  unfold legacyNoteLocalOnlyRead noteLocalOnlyRead
  cases nearestActivation? a.parent with
  | some id => exact noteCellInput_corresponds ctx id _
  | none => exact Corresponds.pure ()

theorem noteMemberAccess_corresponds (ctx : EvalCtx) (reads : List Nat) (refusal : Error) :
    Corresponds (legacyNoteMemberAccess ctx reads refusal) (noteMemberAccess ctx reads refusal) := by
  unfold legacyNoteMemberAccess noteMemberAccess
  cases ctx.inputRecord with
  | none => exact Corresponds.pure ()
  | some cell =>
    exact Corresponds.cellInputsStep (step := fun inputs => inputs.noteReads cell reads refusal)
      (step' := fun inputs => inputs.noteReads cell reads refusal)
      (fun inputs => noteReads_erase inputs cell reads refusal)

theorem noteOpenAdmission_corresponds (ctx : EvalCtx) (admission : OpenAdmission) :
    Corresponds (legacyNoteOpenAdmission ctx admission) (noteOpenAdmission ctx admission) := by
  unfold legacyNoteOpenAdmission noteOpenAdmission
  cases ctx.inputRecord with
  | none => exact Corresponds.pure ()
  | some cell =>
    exact Corresponds.cellInputsStep (step := fun inputs => inputs.noteReads cell admission.reads admission.refusal)
      (step' := fun inputs => inputs.noteReads cell admission.reads admission.refusal)
      (fun inputs => noteReads_erase inputs cell admission.reads admission.refusal)

/-- The consumed `open` selection's notes correspond: the target steps in order, then the member. -/
theorem noteOpenAccess_corresponds (ctx : EvalCtx) (resolved : ResolvedProperty) :
    Corresponds (legacyNoteOpenAccess ctx resolved) (noteOpenAccess ctx resolved) := by
  unfold legacyNoteOpenAccess noteOpenAccess
  cases resolved.openAccess with
  | some access =>
    exact Corresponds.bind (Corresponds.forM (noteOpenAdmission_corresponds ctx) resolved.openAdmissions)
      (fun _ => noteMemberAccess_corresponds ctx access.reads access.refusal)
  | none => exact Corresponds.pure ()

theorem recordCellInputs_corresponds (address watermark : Nat) (refusal : Error) :
    Corresponds (legacyRecordCellInputs address watermark refusal) (recordCellInputs address watermark refusal) :=
  Corresponds.cellInputsStep (fun _ => rfl)

theorem judgeRetainedCellReuse_corresponds (cell : Nat) (ctx : EvalCtx) :
    Corresponds (legacyJudgeRetainedCellReuse cell ctx) (judgeRetainedCellReuse cell ctx) :=
  Corresponds.cellInputsStep (fun inputs => admit_erase inputs cell _ _ _)

/-- **SERVING CORRESPONDS** for every pair of corresponding evaluations. -/
theorem servingDetached_corresponds {α : Type} (owners : List Nat) {m : LegacyEvalM α} {m' : EvalM α}
    (hm : Corresponds m m') : Corresponds (legacyServingDetached owners m) (servingDetached owners m') := by
  unfold legacyServingDetached servingDetached
  apply Corresponds.get_bind
  intro s
  simp only [erase_serving]
  refine Corresponds.bind (Corresponds.cellInputsStep (fun _ => rfl)) (fun _ => ?_)
  refine Corresponds.bind (Corresponds.evalAttempt hm) (fun outcome => ?_)
  refine Corresponds.bind (Corresponds.cellInputsStep (fun _ => rfl)) (fun _ => ?_)
  cases outcome with
  | ok v => exact Corresponds.pure v
  | error e => exact Corresponds.throw e

/-- **THE REUSE OF A RETAINED CELL CORRESPONDS** for every pair of corresponding channels. -/
theorem reuseRetainedCell_corresponds {α : Type} (cell : Nat) (ctx : EvalCtx) {m : LegacyEvalM α} {m' : EvalM α}
    (hm : Corresponds m m') : Corresponds (legacyReuseRetainedCell cell ctx m) (reuseRetainedCell cell ctx m') :=
  Corresponds.bind (judgeRetainedCellReuse_corresponds cell ctx) (fun _ => servingDetached_corresponds _ hm)

/-! ### Recursive request order: the reuse enters its channel exactly once

The record steps ask no recursive question. Serving and the reuse run their channel ONCE, from one entry state,
and make nothing of its answer but a fixed map; so the recursive requests of a reuse are its channel's, in the
channel's order — none when the judgment refuses — and the entry states and answer maps correspond. -/

/-- The state a served evaluation is entered in: the owners pushed, unless every one is already served. -/
def legacyServeEntry (owners : List Nat) (u : LegacyEvalState) : LegacyEvalState :=
  if owners.all u.cellInputs.serving.contains then u
  else { u with cellInputs := { u.cellInputs with serving := owners ++ u.cellInputs.serving } }

def serveEntry (owners : List Nat) (u : EvalState) : EvalState :=
  if owners.all u.cellInputs.serving.contains then u
  else { u with cellInputs := { u.cellInputs with serving := owners ++ u.cellInputs.serving } }

/-- What serving makes of the evaluation's answer: nothing when every owner was already served; otherwise the
    incomplete outcome propagates and every completed one leaves with the served owners restored. -/
def legacyServeExit {α : Type} (owners : List Nat) (u : LegacyEvalState) (r : Except Error α × LegacyEvalState) :
    Except Error α × LegacyEvalState :=
  if owners.all u.cellInputs.serving.contains then r
  else if r.1.isIncomplete then (.error .fuelExhausted, r.2)
  else (r.1, { r.2 with cellInputs := { r.2.cellInputs with serving := u.cellInputs.serving } })

def serveExit {α : Type} (owners : List Nat) (u : EvalState) (r : Except Error α × EvalState) :
    Except Error α × EvalState :=
  if owners.all u.cellInputs.serving.contains then r
  else if r.1.isIncomplete then (.error .fuelExhausted, r.2)
  else (r.1, { r.2 with cellInputs := { r.2.cellInputs with serving := u.cellInputs.serving } })

/-- The entry states correspond. -/
theorem serveEntry_erase (owners : List Nat) (u : LegacyEvalState) :
    (legacyServeEntry owners u).erase = serveEntry owners u.erase := by
  unfold legacyServeEntry serveEntry
  rw [erase_serving]
  cases owners.all u.cellInputs.serving.contains <;> rfl

/-- The answer maps commute with erasure. -/
theorem serveExit_erase {α : Type} (owners : List Nat) (u : LegacyEvalState) (r : Except Error α × LegacyEvalState) :
    serveExit owners u.erase (eraseAnswer r) = eraseAnswer (legacyServeExit owners u r) := by
  obtain ⟨o, t⟩ := r
  unfold legacyServeExit serveExit eraseAnswer
  rw [erase_serving]
  cases owners.all u.cellInputs.serving.contains
  · cases o.isIncomplete <;> rfl
  · rfl

/-- HEAD's `servingDetached_runState`, over the former representation, with HEAD's proof. -/
theorem legacyServingDetached_runState {α : Type} (owners : List Nat) (m : LegacyEvalM α) (s : LegacyEvalState) :
    (legacyServingDetached owners m).runState s =
      if owners.all s.cellInputs.serving.contains = true then m.runState s
      else
        match m.runState { s with cellInputs := { s.cellInputs with serving := owners ++ s.cellInputs.serving } } with
        | (outcome, t) =>
            if outcome.isIncomplete then (.error .fuelExhausted, t)
            else (outcome, { t with cellInputs := { t.cellInputs with serving := s.cellInputs.serving } }) := by
  unfold legacyServingDetached
  rw [LegacyEvalM.bind_runState]
  change (legacyCellInputsStep _ >>= _).runState s = _
  rw [LegacyEvalM.bind_runState, legacyCellInputsStep_run]
  cases hs : owners.all s.cellInputs.serving.contains <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [LegacyEvalM.bind_runState, legacyEvalAttempt_run]
    generalize hm : m.runState _ = run
    obtain ⟨outcome, t⟩ := run
    cases hi : outcome.isIncomplete with
    | true =>
      simp [Except.isIncomplete_eq_true hi, Except.isIncomplete]
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte]
      change (legacyCellInputsStep _ >>= _).runState t = _
      rw [LegacyEvalM.bind_runState, legacyCellInputsStep_run]
      dsimp only
      cases outcome <;> rfl

/-- Former serving runs its evaluation once, from the entry state, and maps the answer. -/
theorem legacyServingDetached_factors {α : Type} (owners : List Nat) (m : LegacyEvalM α) (u : LegacyEvalState) :
    (legacyServingDetached owners m).runState u = legacyServeExit owners u (m.runState (legacyServeEntry owners u)) := by
  rw [legacyServingDetached_runState]
  unfold legacyServeExit legacyServeEntry
  cases owners.all u.cellInputs.serving.contains <;> rfl

/-- Current serving runs its evaluation once, from the entry state, and maps the answer. -/
theorem servingDetached_factors {α : Type} (owners : List Nat) (m : EvalM α) (u : EvalState) :
    (servingDetached owners m).runState u = serveExit owners u (m.runState (serveEntry owners u)) := by
  rw [servingDetached_runState]
  unfold serveExit serveEntry
  cases owners.all u.cellInputs.serving.contains <;> rfl

/-- **THE REUSE ENTERS ITS CHANNEL EXACTLY ONCE, FROM CORRESPONDING STATES.** From every former state, for
    every channel in either representation — corresponding or not — the reuse either refuses with the same
    refusal in the state it started from, running no channel, or runs its channel once, from the serving entry
    state of the state its judgment left (`u`; the erasure of that entry state in the current representation),
    and returns the serving map of the channel's answer. The entry states correspond (`serveEntry_erase`) and so
    do the maps (`serveExit_erase`); the judgment asks no recursive question, so the reuse's recursive requests
    are its channel's, in the channel's order. -/
theorem reuseRetainedCell_enters_channel {α : Type} (cell : Nat) (ctx : EvalCtx) (s : LegacyEvalState) :
    (∃ e, (∀ m : LegacyEvalM α, (legacyReuseRetainedCell cell ctx m).runState s = (.error e, s)) ∧
        ∀ m' : EvalM α, (reuseRetainedCell cell ctx m').runState s.erase = (.error e, s.erase)) ∨
      ∃ u : LegacyEvalState,
        (∀ m : LegacyEvalM α, (legacyReuseRetainedCell cell ctx m).runState s =
          legacyServeExit ctx.servingOwners u (m.runState (legacyServeEntry ctx.servingOwners u))) ∧
        ∀ m' : EvalM α, (reuseRetainedCell cell ctx m').runState s.erase =
          serveExit ctx.servingOwners u.erase (m'.runState (legacyServeEntry ctx.servingOwners u).erase) := by
  have hj := judgeRetainedCellReuse_corresponds cell ctx s
  unfold legacyJudgeRetainedCellReuse at hj
  rw [legacyCellInputsStep_run] at hj
  cases hs : s.cellInputs.admit cell ctx.detachedBefore ctx.detachedOwners ctx.inputRecord with
  | error e =>
    rw [hs] at hj
    refine .inl ⟨e, fun m => ?_, fun m' => ?_⟩
    · unfold legacyReuseRetainedCell legacyJudgeRetainedCellReuse
      rw [LegacyEvalM.bind_runState, legacyCellInputsStep_run, hs]
    · unfold reuseRetainedCell
      rw [EvalM.bind_runState, hj]
      rfl
  | ok res =>
    obtain ⟨v, out⟩ := res
    rw [hs] at hj
    refine .inr ⟨{ s with cellInputs := out }, fun m => ?_, fun m' => ?_⟩
    · unfold legacyReuseRetainedCell legacyJudgeRetainedCellReuse
      rw [LegacyEvalM.bind_runState, legacyCellInputsStep_run, hs]
      exact legacyServingDetached_factors _ m _
    · unfold reuseRetainedCell
      rw [EvalM.bind_runState, hj, serveEntry_erase]
      exact servingDetached_factors _ m' _

/-! ### Consistency along steps, and the derived states -/

/-- A former computation KEEPS CONSISTENCY when every final state reached from a consistent state is
    consistent. -/
def KeepsConsistent {α : Type} (m : LegacyEvalM α) : Prop :=
  ∀ s, s.Consistent → (m.runState s).2.Consistent

theorem KeepsConsistent.pure {α : Type} (a : α) : KeepsConsistent (pure a : LegacyEvalM α) :=
  fun _ h => h

theorem KeepsConsistent.throw {α : Type} (e : Error) : KeepsConsistent (throw e : LegacyEvalM α) :=
  fun _ h => h

theorem KeepsConsistent.bind {α β : Type} {m : LegacyEvalM α} {f : α → LegacyEvalM β}
    (hm : KeepsConsistent m) (hf : ∀ a, KeepsConsistent (f a)) : KeepsConsistent (m >>= f) := by
  intro s h
  rw [LegacyEvalM.bind_runState]
  have h1 := hm s h
  rcases hr : m.runState s with ⟨o, t⟩
  rw [hr] at h1
  cases o with
  | error e => exact h1
  | ok a => exact hf a t h1

theorem KeepsConsistent.evalAttempt {α : Type} {m : LegacyEvalM α} (hm : KeepsConsistent m) :
    KeepsConsistent (legacyEvalAttempt m) := by
  intro s h
  have h1 := hm s h
  unfold legacyEvalAttempt
  show (match m.runState s with
    | (result, nextState) =>
      if result.isIncomplete then ((Except.error Error.fuelExhausted : Except Error (Except Error α)), nextState)
      else (Except.ok result, nextState)).2.Consistent
  rcases hr : m.runState s with ⟨o, t⟩
  rw [hr] at h1
  show (if o.isIncomplete then ((Except.error Error.fuelExhausted : Except Error (Except Error α)), t)
    else (Except.ok o, t)).2.Consistent
  cases o.isIncomplete <;> exact h1

theorem KeepsConsistent.forM {β : Type} {f : β → LegacyEvalM Unit} (hf : ∀ b, KeepsConsistent (f b)) :
    ∀ (l : List β), KeepsConsistent (l.forM f)
  | [] => KeepsConsistent.pure ()
  | b :: l => KeepsConsistent.bind (hf b) (fun _ => KeepsConsistent.forM hf l)

theorem KeepsConsistent.cellInputsStep {α : Type} {step : LegacyCellRecords → Except Error (α × LegacyCellRecords)}
    (h : ∀ inputs v out, inputs.Consistent → step inputs = .ok (v, out) → out.Consistent) :
    KeepsConsistent (legacyCellInputsStep step) := by
  intro s hs
  rw [legacyCellInputsStep_run]
  cases hr : step s.cellInputs with
  | error e => exact hs
  | ok res =>
    obtain ⟨v, out⟩ := res
    exact h s.cellInputs v out hs hr

theorem noteCellInput_keeps (ctx : EvalCtx) (activation : Nat) (refusal : Error) :
    KeepsConsistent (legacyNoteCellInput ctx activation refusal) := by
  unfold legacyNoteCellInput
  split
  · exact KeepsConsistent.pure ()
  · exact KeepsConsistent.cellInputsStep (fun inputs v out h hr => note_records_consistent inputs _ activation refusal h v out hr)

theorem noteLocalOnlyRead_keeps (binding : PropDef) (a : Algorithm) (ctx : EvalCtx) :
    KeepsConsistent (legacyNoteLocalOnlyRead binding a ctx) := by
  unfold legacyNoteLocalOnlyRead
  split
  · exact noteCellInput_keeps ctx _ _
  · exact KeepsConsistent.pure ()

theorem noteMemberAccess_keeps (ctx : EvalCtx) (reads : List Nat) (refusal : Error) :
    KeepsConsistent (legacyNoteMemberAccess ctx reads refusal) := by
  unfold legacyNoteMemberAccess
  split
  · exact KeepsConsistent.pure ()
  · exact KeepsConsistent.cellInputsStep (fun inputs v out h hr => noteReads_consistent inputs _ reads refusal h v out hr)

theorem noteOpenAdmission_keeps (ctx : EvalCtx) (admission : OpenAdmission) :
    KeepsConsistent (legacyNoteOpenAdmission ctx admission) := by
  unfold legacyNoteOpenAdmission
  split
  · exact KeepsConsistent.pure ()
  · exact KeepsConsistent.cellInputsStep
      (fun inputs v out h hr => noteReads_consistent inputs _ admission.reads admission.refusal h v out hr)

theorem noteOpenAccess_keeps (ctx : EvalCtx) (resolved : ResolvedProperty) :
    KeepsConsistent (legacyNoteOpenAccess ctx resolved) := by
  unfold legacyNoteOpenAccess
  split
  · exact KeepsConsistent.bind (KeepsConsistent.forM (noteOpenAdmission_keeps ctx) _)
      (fun _ => noteMemberAccess_keeps ctx _ _)
  · exact KeepsConsistent.pure ()

/-- Opening a record keeps consistency: the opened record has no read and no least read. -/
theorem recordCellInputs_keeps (address watermark : Nat) (refusal : Error) :
    KeepsConsistent (legacyRecordCellInputs address watermark refusal) := by
  apply KeepsConsistent.cellInputsStep
  intro inputs v out h hr
  cases hr
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact opened_consistent watermark refusal
  · exact h q hq

theorem judgeRetainedCellReuse_keeps (cell : Nat) (ctx : EvalCtx) :
    KeepsConsistent (legacyJudgeRetainedCellReuse cell ctx) :=
  KeepsConsistent.cellInputsStep (fun inputs v out h hr => admit_consistent inputs cell _ _ _ h v out hr)

theorem servingDetached_keeps {α : Type} (owners : List Nat) {m : LegacyEvalM α} (hm : KeepsConsistent m) :
    KeepsConsistent (legacyServingDetached owners m) := by
  intro s h
  unfold legacyServingDetached
  rw [LegacyEvalM.bind_runState, legacy_get_runState]
  refine (KeepsConsistent.bind (KeepsConsistent.cellInputsStep ?_) (fun _ =>
    KeepsConsistent.bind (KeepsConsistent.evalAttempt hm) (fun outcome =>
      KeepsConsistent.bind (KeepsConsistent.cellInputsStep ?_) (fun _ => ?_)))) s h
  · intro inputs v out hc hr
    cases hr
    exact hc
  · intro inputs v out hc hr
    cases hr
    exact hc
  · cases outcome with
    | ok v => exact KeepsConsistent.pure v
    | error e => exact KeepsConsistent.throw e

theorem reuseRetainedCell_keeps {α : Type} (cell : Nat) (ctx : EvalCtx) {m : LegacyEvalM α}
    (hm : KeepsConsistent m) : KeepsConsistent (legacyReuseRetainedCell cell ctx m) :=
  KeepsConsistent.bind (judgeRetainedCellReuse_keeps cell ctx) (fun _ => servingDetached_keeps _ hm)

/-- **FROM A DERIVED STATE, THE FORMER STEP IS THE CURRENT STEP, DERIVED.** A consistency-keeping former
    computation that corresponds to a current one, run from the derived state of any current state, has the
    current outcome and ends in the derived state of the current final state: on the states a run reaches,
    the former representation is the current one with its least read derived. -/
theorem Corresponds.derived {α : Type} {old : LegacyEvalM α} {new : EvalM α} (h : Corresponds old new)
    (hk : KeepsConsistent old) (t : EvalState) :
    old.runState (withLeastState t) = ((new.runState t).1, withLeastState (new.runState t).2) := by
  have hc := h (withLeastState t)
  rw [erase_withLeastState] at hc
  rw [hc]
  have hfin := (consistent_state_iff_derived _).mp (hk _ (withLeastState_consistent t))
  unfold eraseAnswer
  rcases hr : old.runState (withLeastState t) with ⟨o, u⟩
  rw [hr] at hfin
  exact Prod.ext rfl hfin.symm

/-- **CONTRACTS TRANSFER.** Every contract of a current computation — any relation of its entry state to its
    answer, over the current states — holds of every former computation corresponding to it, read through
    erasure. -/
theorem Corresponds.contract {α : Type} {old : LegacyEvalM α} {new : EvalM α} (h : Corresponds old new)
    (C : EvalState → Except Error α × EvalState → Prop) (hnew : ∀ t, C t (new.runState t)) (s : LegacyEvalState) :
    C s.erase (eraseAnswer (old.runState s)) := by
  rw [← h s]
  exact hnew s.erase

/-- **INVARIANTS TRANSFER.** A property of the current states that a current computation keeps is kept by every
    former computation corresponding to it, read through erasure. -/
theorem Corresponds.transfer {α : Type} {old : LegacyEvalM α} {new : EvalM α} (h : Corresponds old new)
    (P : EvalState → Prop) (hkeep : ∀ t, P t → P (new.runState t).2) (s : LegacyEvalState) (hs : P s.erase) :
    P (old.runState s).2.erase :=
  h.contract (fun t r => P t → P r.2) hkeep s hs

/-- **ADDRESS VALIDITY TRANSFERS.** The address-validity contract of a current computation
    (`AddressInvariant.SoundI`: valid heap, cells, activations, cache entries and alias cells, a growing heap and
    the result contract) holds of every former computation corresponding to it: from a former state whose
    erasure is valid, the former computation ends in a state whose erasure is valid. The invariant reads the
    heap, the activations, the cache and the addresses of the alias cells, which erasure keeps
    (`erase_needs`, …, `erase_aliasCells`). -/
theorem Corresponds.soundI {α : Type} {old : LegacyEvalM α} {new : EvalM α} (h : Corresponds old new)
    {P : Array NeedCell → Prop} {Q : α → Array NeedCell → Prop} (hs : AddressInvariant.SoundI P new Q)
    (hp : AddressInvariant.HMono P) (s : LegacyEvalState) (vs : AddressInvariant.Inv s.erase) (ps : P s.needs) :
    AddressInvariant.Inv (old.runState s).2.erase ∧ s.needs.size ≤ (old.runState s).2.needs.size ∧
      ∀ x, (old.runState s).1 = .ok x → Q x (old.runState s).2.needs :=
  h.contract (fun t r => AddressInvariant.Inv t → P t.needs →
      AddressInvariant.Inv r.2 ∧ t.needs.size ≤ r.2.needs.size ∧ ∀ x, r.1 = .ok x → Q x r.2.needs)
    (fun t => hs hp t) s vs ps

/-- The reuse of a retained cell keeps address validity in the former representation whenever its channel's
    current counterpart does: the current reuse does (`AddressInvariant.judgeRetainedCellReuse_spec`,
    `AddressInvariant.SoundI.servingDetached`), and the contract transfers. -/
theorem reuseRetainedCell_soundI {α : Type} (cell : Nat) (ctx : EvalCtx) {m : LegacyEvalM α} {m' : EvalM α}
    (hm : Corresponds m m') {P : Array NeedCell → Prop} {Q : α → Array NeedCell → Prop}
    (hs : AddressInvariant.SoundI P m' Q) (hp : AddressInvariant.HMono P)
    (s : LegacyEvalState) (vs : AddressInvariant.Inv s.erase) (ps : P s.needs) :
    AddressInvariant.Inv ((legacyReuseRetainedCell cell ctx m).runState s).2.erase ∧
      s.needs.size ≤ ((legacyReuseRetainedCell cell ctx m).runState s).2.needs.size ∧
      ∀ x, ((legacyReuseRetainedCell cell ctx m).runState s).1 = .ok x →
        Q x ((legacyReuseRetainedCell cell ctx m).runState s).2.needs :=
  (reuseRetainedCell_corresponds cell ctx hm).soundI
    (AddressInvariant.SoundI.bind AddressInvariant.judgeRetainedCellReuse_spec (fun _ _ _ _ t => t)
      (fun _ => AddressInvariant.SoundI.servingDetached _
        (AddressInvariant.SoundI.weaken hs (fun _ hh => hh.1) hp (fun _ _ q => q))))
    hp s vs ps

/-! ## 7. Observations, translated -/

/-- A former observation of the states translated to the current states: the former observation of the
    derived state. -/
def translateObservation {β : Type} (observe : LegacyEvalState → β) : EvalState → β :=
  fun t => observe (withLeastState t)

/-- On a consistent former state the translated observation is the former one. -/
theorem translateObservation_agrees {β : Type} (observe : LegacyEvalState → β) (s : LegacyEvalState)
    (h : s.Consistent) : translateObservation observe s.erase = observe s := by
  unfold translateObservation
  rw [(consistent_state_iff_derived s).mp h]

/-- A breakpoint predicate of the former states (a stop of `BreakpointReplay.openBreakAt`), translated. -/
def translateStop (stop : EvalCall → LegacyEvalState → Bool) : EvalCall → EvalState → Bool :=
  fun call t => stop call (withLeastState t)

/-- **TRANSLATED BREAKPOINTS AGREE.** At every call entry whose former state is consistent — every state a run
    reaches — the translated predicate stops exactly where the former one does. -/
theorem translateStop_agrees (stop : EvalCall → LegacyEvalState → Bool) (call : EvalCall) (s : LegacyEvalState)
    (h : s.Consistent) : translateStop stop call s.erase = stop call s :=
  translateObservation_agrees (stop call) s h

/-- The record found at a cell address among consistent records is consistent. -/
theorem cellInputsAt?_consistent (address : Nat) :
    ∀ (records : List (Nat × LegacyCellInputs)), AllConsistent records → ∀ r,
      legacyCellInputsAt? address records = some r → r.Consistent
  | [], _, r, hr => by cases hr
  | (cell, record) :: rest, hall, r, hr => by
    unfold legacyCellInputsAt? at hr
    split at hr
    · cases hr
      exact hall _ List.mem_cons_self
    · exact cellInputsAt?_consistent address rest hall.tail r hr

/-- The former watermark observer of the record at a cell address, as a state observation, is the current
    observer of the erased state's record there, on every consistent state. -/
theorem dependsBelowAt_translates (address w : Nat) (s : LegacyEvalState) (h : s.Consistent) :
    ((legacyCellInputsAt? address s.cellInputs.records).map (·.dependsBelow w)) =
      ((cellInputsAt? address s.erase.cellInputs.records).map (·.dependsBelow w)) := by
  rw [erase_cellInputs, LegacyCellRecords.erase_records, cellInputsAt?_erase, Option.map_map]
  cases hr : legacyCellInputsAt? address s.cellInputs.records with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Function.comp]
    rw [dependsBelow_agree r (cellInputsAt?_consistent address _ h r hr)]

end KatLang.CellInputsErasure
