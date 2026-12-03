import KatLangArityLaws.CellInputsErasure

open KatLang KatLang.CellInputsErasure

/-!
# Guards for the input record without its least read (ledger E-31)

Concrete runs of the ACTUAL record operations (`CellInputs`, `CellRecords`, the R-1 steps of `EvalM`) beside
the frozen former ones (`CellInputsErasure`): fresh and repeated notes, watermark boundaries, the judgment over
particular detached owners, forwarding, late refusal, the admission of a reader and the reuse of a retained cell,
each compared through erasure with the former representation; and the synthetic inconsistent former records on
which the former observer and the one asked of the reads disagree. These complement, never replace, the
universal theorems of `CellInputsErasure.lean` and `RetainedCellReuse.lean`.
-/

namespace KatLang.CellInputsErasureGuards

/-! ## Views: what a record holds, in comparable form -/

abbrev RecordView := Nat × List Nat × List Nat × List Nat
abbrev InputsView := List (Nat × RecordView) × List Nat

def view (r : CellInputs) : RecordView :=
  (r.watermark, r.readers, r.forwards, r.reads)

def viewRecords (records : List (Nat × CellInputs)) : List (Nat × RecordView) :=
  records.map (fun p => (p.1, view p.2))

def viewInputs (inputs : CellRecords) : InputsView := (viewRecords inputs.records, inputs.serving)

/-- A record step's outcome: the refusal's text, or the records it leaves. -/
def viewStep (o : Except Error (Unit × CellRecords)) : String ⊕ InputsView :=
  match o with
  | .error e => .inl (reprStr e)
  | .ok (_, inputs) => .inr (viewInputs inputs)

def legacyViewStep (o : Except Error (Unit × LegacyCellRecords)) : String ⊕ InputsView :=
  viewStep (eraseStep o)

def refusal : Error := .localOnlyProperty "detached" "x" .exported

def opened (wm : Nat) : CellInputs := { watermark := wm, refusal := refusal }
def legacyOpenedAt (wm : Nat) : LegacyCellInputs := legacyOpened wm refusal

/-! ## Fresh and repeated notes -/

#guard ((opened 5).note 3).reads == [3]
-- a repeated read is not recorded again, and the first-read order is kept
#guard ((((opened 5).note 3).note 1).note 3).reads == [3, 1]
#guard (((((opened 5).note 3).note 1).note 3).note 1).reads == [3, 1]
-- the former record kept the least read beside the same reads
#guard ((((legacyOpenedAt 5).note 3).note 1).note 3).least == some 1
#guard ((((legacyOpenedAt 5).note 3).note 1).note 3).reads == [3, 1]
-- a note keeps everything else
#guard view ((({ opened 5 with readers := [7], forwards := [9] } : CellInputs).note 2)) == (5, [7], [9], [2])

/-! ## Watermark boundaries -/

-- an activation below the watermark is an input; the watermark itself and above are not
#guard ((opened 5).note 4).reads == [4]
#guard ((opened 5).note 5).reads == []
#guard ((opened 5).note 6).reads == []
#guard ((opened 0).note 0).reads == []
#guard ((legacyOpenedAt 5).note 5).least == none
-- the observer: a read `a` lies below `w` exactly when `a < w`
#guard ((opened 5).note 3).dependsBelow 4 == true
#guard ((opened 5).note 3).dependsBelow 3 == false
#guard (((opened 5).note 3).note 1).dependsBelow 2 == true
#guard (((opened 5).note 3).note 1).dependsBelow 1 == false
-- nothing is detached at the default watermark
#guard (((opened 5).note 3).note 0).dependsBelow 0 == false
#guard ((((opened 5).note 3).note 0).refusalFor 0).isNone
#guard ((((opened 5).note 3).note 0).refusalFor 1).isSome

/-! ## The former observer and the one asked of the reads, over traces

For every trace below, every watermark of the record and every observer watermark up to two above it: the former
record is consistent, erases to the current one, and both observers answer alike — as the trace law says. -/

def traces : List (List Nat) :=
  [[], [0], [4], [5], [3, 1, 3], [1, 3, 1], [6, 2, 6, 0], [2, 2, 2], [7, 4, 1, 4, 7], [0, 5, 0, 5]]

def agreesOn (wm : Nat) (trace : List Nat) : Bool :=
  let old := legacyTraceRecord wm refusal trace
  let new := RetainedCellReuse.traceRecord wm refusal trace
  old.least == old.reads.min? && view old.erase == view new &&
    (List.range (wm + 3)).all (fun w =>
      old.dependsBelow w == new.dependsBelow w &&
      new.dependsBelow w == trace.any (fun a => decide (a < wm) && decide (a < w)) &&
      (old.refusalFor w).isSome == (new.refusalFor w).isSome)

#guard traces.all (fun trace => (List.range 8).all (fun wm => agreesOn wm trace))

/-! ## Off the consistent domain, the observers disagree -/

def leastWithoutReads : LegacyCellInputs := { watermark := 1, refusal := refusal, least := some 0 }
def readsWithoutLeast : LegacyCellInputs := { watermark := 4, refusal := refusal, reads := [3] }
def leastAboveReads : LegacyCellInputs := { watermark := 9, refusal := refusal, least := some 5, reads := [2, 5] }

#guard leastWithoutReads.dependsBelow 1 == true && leastWithoutReads.erase.dependsBelow 1 == false
#guard readsWithoutLeast.dependsBelow 4 == false && readsWithoutLeast.erase.dependsBelow 4 == true
#guard leastAboveReads.dependsBelow 3 == false && leastAboveReads.erase.dependsBelow 3 == true
-- the judgment never read the least read: it agrees on these records too
#guard leastAboveReads.dependsFor 3 [2] == leastAboveReads.erase.dependsFor 3 [2]

/-! ## The judgment over particular detached owners -/

def readThreeOne : CellInputs := ((opened 5).note 3).note 1

-- refused only to a reader that detaches one of the reads
#guard readThreeOne.dependsFor 4 [3] == true
#guard readThreeOne.dependsFor 4 [2] == false
#guard readThreeOne.dependsFor 4 [] == false
#guard readThreeOne.dependsFor 2 [3] == false
#guard readThreeOne.dependsFor 2 [1] == true
#guard readThreeOne.dependsFor 2 [3, 1] == true
-- the watermark observer is coarser: it reports a dependency the owners do not detach
#guard readThreeOne.dependsBelow 4 == true && readThreeOne.dependsFor 4 [2] == false
-- and the judgment implies it
#guard [0, 1, 2, 3, 4, 5].all (fun w => [[], [1], [3], [2], [1, 3]].all (fun owners =>
  !readThreeOne.dependsFor w owners || readThreeOne.dependsBelow w))

/-! ## Forwarding -/

def legacyForwarding : List (Nat × LegacyCellInputs) :=
  [(10, { legacyOpenedAt 5 with forwards := [11] }), (11, legacyOpenedAt 4), (12, legacyOpenedAt 9)]

def forwarding : List (Nat × CellInputs) := eraseRecords legacyForwarding

def readsAt (address : Nat) (records : List (Nat × CellInputs)) : Option (List Nat) :=
  (cellInputsAt? address records).map (·.reads)

-- a read noted at a cell is noted at every reader it forwards to, each under its own watermark
#guard readsAt 10 (noteCellInputsAt 10 3 forwarding) == some [3]
#guard readsAt 11 (noteCellInputsAt 10 3 forwarding) == some [3]
#guard readsAt 11 (noteCellInputsAt 10 4 forwarding) == some []
#guard readsAt 10 (noteCellInputsAt 10 4 forwarding) == some [4]
#guard readsAt 12 (noteCellInputsAt 10 3 forwarding) == some []
-- a read above the cell's own watermark is not forwarded
#guard readsAt 11 (noteCellInputsAt 10 5 forwarding) == some []
-- an unknown cell notes nothing
#guard viewRecords (noteCellInputsAt 99 1 forwarding) == viewRecords forwarding
-- the former records note alike, and keep the least read beside them
#guard viewRecords (eraseRecords (legacyNoteCellInputsAt 10 3 legacyForwarding)) ==
  viewRecords (noteCellInputsAt 10 3 forwarding)
#guard ((legacyCellInputsAt? 11 (legacyNoteCellInputsAt 10 3 legacyForwarding)).map (·.least)) == some (some 3)

-- a forwarding cycle terminates, each record noted once
def legacyCycle : List (Nat × LegacyCellInputs) :=
  [(20, { legacyOpenedAt 5 with forwards := [21] }), (21, { legacyOpenedAt 5 with forwards := [20] })]

#guard readsAt 20 (noteCellInputsAt 20 2 (eraseRecords legacyCycle)) == some [2]
#guard readsAt 21 (noteCellInputsAt 20 2 (eraseRecords legacyCycle)) == some [2]
#guard viewRecords (eraseRecords (legacyNoteCellInputsAt 20 2 legacyCycle)) ==
  viewRecords (noteCellInputsAt 20 2 (eraseRecords legacyCycle))

/-! ## Late refusal -/

def legacyServed (serving : List Nat) : LegacyCellRecords :=
  { records := [(30, { legacyOpenedAt 6 with readers := [2], forwards := [31] }),
      (31, { legacyOpenedAt 6 with readers := [4] }), (32, legacyOpenedAt 6)],
    serving := serving }

-- a SERVED activation that a reader of the cell (or of a reader it forwards to) detaches is refused late
#guard (legacyServed [2]).erase.lateRefused 30 2 == true
#guard (legacyServed [4]).erase.lateRefused 30 4 == true
#guard (legacyServed [4]).erase.lateRefused 31 4 == true
-- not served, not a reader, at or above the watermark, or not forwarded to: not refused
#guard (legacyServed []).erase.lateRefused 30 2 == false
#guard (legacyServed [3]).erase.lateRefused 30 3 == false
#guard (legacyServed [2]).erase.lateRefused 31 2 == false
#guard (legacyServed [2]).erase.lateRefused 32 2 == false
-- a refused note leaves the records unchanged; an admitted one notes the read
#guard viewStep ((legacyServed [2]).erase.note 30 2 refusal) == .inl (reprStr refusal)
#guard viewStep ((legacyServed []).erase.note 30 2 refusal) ==
  .inr (viewInputs { (legacyServed []).erase with
    records := noteCellInputsAt 30 2 (legacyServed []).erase.records })
-- the former note decides alike, on every cell and activation tried
#guard [[], [2], [4], [2, 4]].all (fun serving => [30, 31, 32, 33].all (fun cell => [0, 2, 4, 6].all (fun a =>
  viewStep ((legacyServed serving).erase.note cell a refusal) == legacyViewStep ((legacyServed serving).note cell a refusal) &&
  viewStep ((legacyServed serving).erase.noteReads cell [a, 1, a] refusal) ==
    legacyViewStep ((legacyServed serving).noteReads cell [a, 1, a] refusal))))

/-! ## The admission of a reader -/

def legacyJudged : LegacyCellRecords :=
  { records := [(40, ((legacyOpenedAt 6).note 3).note 1), (41, legacyOpenedAt 9), (42, legacyOpenedAt 2)] }

-- refused when the reader detaches one of the reads, before anything is noted
#guard viewStep (legacyJudged.erase.admit 40 4 [3] none) == .inl (reprStr refusal)
#guard viewStep (legacyJudged.erase.admit 40 4 [3] (some 41)) == .inl (reprStr refusal)
-- admitted otherwise: the detached owners below the watermark become readers, the reads become the reader's
#guard viewStep (legacyJudged.erase.admit 40 4 [2, 5] (some 41)) ==
  .inr ([(40, (6, [2], [41], [3, 1])), (41, (9, [], [], [3, 1])), (42, (2, [], [], []))], [])
-- a reader under a lower watermark takes only the reads below it
#guard viewStep (legacyJudged.erase.admit 40 4 [2] (some 42)) ==
  .inr ([(40, (6, [2], [42], [3, 1])), (41, (9, [], [], [])), (42, (2, [], [], [1]))], [])
-- an unknown cell admits every reuse and changes nothing
#guard viewStep (legacyJudged.erase.admit 49 4 [3] (some 41)) == .inr (viewInputs legacyJudged.erase)
-- the former judgment decides alike
#guard [40, 41, 42, 49].all (fun cell => [0, 2, 4, 6].all (fun w => [[], [1], [3], [2, 5]].all (fun owners =>
  [none, some 40, some 41, some 42].all (fun reader =>
    viewStep (legacyJudged.erase.admit cell w owners reader) == legacyViewStep (legacyJudged.admit cell w owners reader)))))

/-! ## The steps of a run -/

def legacyRunState (inputs : LegacyCellRecords) : LegacyEvalState := { cellInputs := inputs }

def viewAnswer {α : Type} (r : Except Error α × EvalState) : (String ⊕ α) × InputsView :=
  (match r.1 with | .ok v => .inr v | .error e => .inl (reprStr e), viewInputs r.2.cellInputs)

def readerCtx (detachedBefore : Nat) (owners : List Nat) (inputRecord : Option Nat) : EvalCtx :=
  { callStack := [], detachedBefore := detachedBefore, detachedOwners := owners, inputRecord := inputRecord }

/-- A channel that reports the owners being served while it runs. -/
def servingNow : EvalM (List Nat) := do
  let s ← get
  pure s.cellInputs.serving

-- a reuse refused by its judgment never runs its channel, and leaves the state as it was
#guard viewAnswer ((reuseRetainedCell 40 (readerCtx 4 [3] none) (throw Error.divByZero : EvalM Nat)).runState
    (legacyRunState legacyJudged).erase) ==
  viewAnswer ((Except.error refusal : Except Error Nat), (legacyRunState legacyJudged).erase)
-- an admitted reuse runs its channel, served, and restores the served owners
#guard viewAnswer ((reuseRetainedCell 40 (readerCtx 4 [2] none) (pure 7 : EvalM Nat)).runState
    (legacyRunState legacyJudged).erase) ==
  (.inr 7, ([(40, (6, [2], [], [3, 1])), (41, (9, [], [], [])), (42, (2, [], [], []))], []))
#guard viewAnswer ((reuseRetainedCell 40 (readerCtx 4 [2] none) servingNow).runState
    (legacyRunState legacyJudged).erase) ==
  (.inr [2], ([(40, (6, [2], [], [3, 1])), (41, (9, [], [], [])), (42, (2, [], [], []))], []))
-- a failing channel fails the reuse with its own error, the served owners restored
#guard viewAnswer ((reuseRetainedCell 40 (readerCtx 4 [2] none) (throw Error.divByZero : EvalM Nat)).runState
    (legacyRunState legacyJudged).erase) ==
  (.inl (reprStr Error.divByZero), ([(40, (6, [2], [], [3, 1])), (41, (9, [], [], [])), (42, (2, [], [], []))], []))
-- the former reuse runs alike, through erasure, for refused and admitted reuses and readers alike
#guard [40, 41, 49].all (fun cell => [0, 2, 4].all (fun w => [[], [1], [3], [2]].all (fun owners =>
  [none, some 41, some 42].all (fun reader =>
    viewAnswer ((reuseRetainedCell cell (readerCtx w owners reader) (pure 7 : EvalM Nat)).runState
        (legacyRunState legacyJudged).erase) ==
      viewAnswer (eraseAnswer ((legacyReuseRetainedCell cell (readerCtx w owners reader) (pure 7 : LegacyEvalM Nat)).runState
        (legacyRunState legacyJudged)))))))
-- the note of an input read: refused late, noted, or not an input — alike in both representations
#guard [[], [1], [2], [4]].all (fun serving => [none, some 30, some 31, some 32, some 39].all (fun reader =>
  [1, 2, 4, 6].all (fun a =>
    viewAnswer ((noteCellInput (readerCtx 0 [] reader) a refusal).runState (legacyRunState (legacyServed serving)).erase) ==
      viewAnswer (eraseAnswer ((legacyNoteCellInput (readerCtx 0 [] reader) a refusal).runState
        (legacyRunState (legacyServed serving)))))))
-- the late refusal of a served, detached input
#guard viewAnswer ((noteCellInput (readerCtx 0 [] (some 30)) 2 refusal).runState (legacyRunState (legacyServed [2])).erase) ==
  viewAnswer ((Except.error refusal : Except Error Unit), (legacyRunState (legacyServed [2])).erase)

end KatLang.CellInputsErasureGuards
