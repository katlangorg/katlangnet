import Proofs.M4.SourceRootMeter
import Proofs.M4.WiringWalk
import Proofs.M4.InactiveBegin

/-! No caller module table. The unavailable-module scan can mark
the source provisional. It leaves cancellation to the meter set up
from the actual graph and the caller's policy. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {m : budget.Meter} {reason : Option preflight.Rejection}

theorem configuration (h : acquire t d profile ops policy none = .ok l) :
    l.deferred.policy = policy ∧ l.modules.cancelled = false ∧ l.modules.enabled = false ∧
    «structure».solve.Layers.new l.prelude = .ok l.deferred.layers := by
  rw [acquire] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_,_⟩,walk,h⟩ := returned h
  simp only [modules.acquire.load,modules.source.Modules.new,bind_ok] at walk
  obtain ⟨⟨_,_⟩,_,walk⟩ := returned walk
  cases Result.ok_injective walk
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,make,h⟩ := returned h
  rw [materialization.Deferred.new] at make
  obtain ⟨_,layers,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  cases Result.ok_injective h
  exact ⟨rfl,rfl,rfl,layers⟩

/-- Only the scope builder sees a possibly withheld root. The
analysis keeps the syntax root and the preflight outcome. -/
def entry (l : Loaded) (m : budget.Meter) (reason : Option preflight.Rejection) :=
  if reason.isSome then none else if m.failure.isSome then none else l.root

theorem withheld_entry (empty : l.root = none ∨ reason ≠ none ∨ m.failure ≠ none) :
    entry l m reason = none := by
  rcases empty with root|bad|stopped
  · simp [entry,root]
  · simp [entry,bad]
  simp [entry,stopped]

theorem active_entry {i} : entry l m reason = some i ↔
    l.root = some i ∧ reason = none ∧ m.failure = none := by
  cases reason <;> cases failure : m.failure <;> simp [entry,failure]

structure Prepared (l : Loaded) (policy : budget.Policy)
    (m : budget.Meter) (reason : Option preflight.Rejection) : Prop where
  config : l.deferred.policy = policy
  quiet : l.modules.cancelled = false
  start : RootClock l.program policy false m
  stop : m.failure = some .Cancelled ↔ policy.cancel_at = some 0#usize
  measured : preflight.source l.program l.root l.modules.enabled = .ok reason
  outer : ∃ base math, Ownership.Outer l.program l.prelude base math

theorem prepare (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : acquire t d profile ops policy none = .ok l) :
    ∃ m reason, Prepared l policy m reason := by
  obtain ⟨config,quiet,_⟩ := configuration run
  obtain ⟨clock,start,_,stop⟩ := source_meter l.program policy
  obtain ⟨why,walk,_⟩ := source_walk read fit run
  have source := no_table_image read fit run
  exact ⟨clock,why,config,quiet,start,stop,walk,
    source.outer read ParserRoom.Meter.parser_storage fit⟩

end RustM4.Configured.Absent
