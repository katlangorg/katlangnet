import Proofs.M4.StructuralSource
import Proofs.M4.AcquiredWalk

/-! Initial metering and loader cancellation precede the scope
builder. A cancellation that arrives from the loader leaves the
first failure in place. Structural preflight still runs. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {l : Loaded} {policy : budget.Policy}

def loadFailure (l : Loaded) (p : budget.Policy) : Option budget.Stop :=
  rootStop l.program p l.modules.cancelled

theorem load_clear : loadFailure l policy = none ↔
    initialFailure l.program policy = none ∧ l.modules.cancelled = false := by
  simp only [loadFailure,initialFailure,root_clear,true_and]
  tauto

def Entered (l : Loaded) (p : budget.Policy) :=
  initialFailure l.program p = none ∧ l.modules.cancelled = false ∧
    preflight.source l.program l.root l.modules.enabled = .ok none

inductive RefusedAtEntry (l : Loaded) (p : budget.Policy) (z : Analysis) : Prop
  | stop {reason failure} (early : loadFailure l p = some failure)
      (check : preflight.source l.program l.root l.modules.enabled = .ok reason)
      (halt : Halted l reason failure z) : RefusedAtEntry l p z
  | structureCheck {reason} (active : loadFailure l p = none)
      (check : preflight.source l.program l.root l.modules.enabled = .ok (some reason))
      (result : Rejected l reason z) : RefusedAtEntry l p z

theorem after_load {t cap profile ops d inputs}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (edges : Edges l.program) :
    Entered l policy ∨ ∃ z, complete l = .ok z ∧ RefusedAtEntry l policy z := by
  have cat := Idle.acquired_catalogue image
  have opens (a) (hit : a ∈ l.program.bodies.val) := (edges.entries a hit).1
  have outer := image.outer read ParserRoom.Meter.parser_storage fit
  obtain ⟨reason,measured,_⟩ := first_walk read image edges
  have config := (Idle.settings run).1
  cases failure : loadFailure l policy with
  | some stop =>
    obtain ⟨m,start⟩ := RootClock.total l.program policy l.modules.cancelled
    have halt := start.result.1.trans failure
    rw [←config] at start
    have init := Absent.withheld start measured outer (.inr (.inr (by simp [halt])))
    obtain ⟨z,finish,proof⟩ := stopped_at_entry cat init outer halt opens
    exact .inr ⟨z,finish,.stop failure measured proof⟩
  | none =>
    obtain ⟨clear,quiet⟩ := load_clear.mp failure
    cases reason with
    | none => exact .inl ⟨clear,quiet,measured⟩
    | some why =>
      obtain ⟨clock,start,_,cancel⟩ := source_meter l.program policy
      have ready : Prepared l policy clock (some why) :=
        ⟨config,quiet,start,cancel,measured,outer⟩
      obtain ⟨z,finish,proof⟩ :=
        rejected_at_entry run cat opens ready ((source_initial_stop start).trans clear)
      exact .inr ⟨z,finish,.structureCheck failure measured proof⟩

end RustM4.Configured
