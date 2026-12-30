import Proofs.M4.StructuralSource
import Proofs.M4.AcquiredWalk

/-! Initial metering and loader cancellation precede the scope
builder. A cancellation that arrives from the loader leaves the
first failure in place. Structural preflight still runs. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {l : Loaded} {policy : budget.Policy}

def loadFailure (l : Loaded) (p : budget.Policy) : Option budget.Stop :=
  match initialFailure l.program p with
  | none => if l.modules.cancelled then some .Cancelled else none
  | some stop => some stop

theorem load_clear : loadFailure l policy = none ↔
    initialFailure l.program policy = none ∧ l.modules.cancelled = false := by
  cases h : initialFailure l.program policy <;> cases b : l.modules.cancelled <;>
    simp [loadFailure,h,b]

private theorem stopped {fresh : budget.Meter}
    (start : budget.Meter.new l.program policy = .ok fresh) :
    ∃ m, (if l.modules.cancelled then budget.Meter.stop fresh .Cancelled
          else Result.ok fresh) = .ok m ∧ m.failure = loadFailure l policy := by
  have eq : fresh.failure = initialFailure l.program policy := initial_stop start
  cases b : l.modules.cancelled <;> cases h : fresh.failure <;>
    simp [loadFailure,←eq,h,b,budget.Meter.stop,core.option.Option.is_none]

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
  obtain ⟨clock,start,_,cancel⟩ := meter l.program policy
  obtain ⟨reason,measured,_⟩ := first_walk read image edges
  have config := (Idle.settings run).1
  cases failure : loadFailure l policy with
  | some stop =>
    obtain ⟨m,changed,eq⟩ := stopped (l := l) start
    have halt := eq.trans failure
    rw [←config] at start
    have init := Absent.withheld start changed measured outer (.inr (.inr (by simp [halt])))
    obtain ⟨z,finish,proof⟩ := stopped_at_entry cat init outer halt opens
    exact .inr ⟨z,finish,.stop failure measured proof⟩
  | none =>
    obtain ⟨clear,quiet⟩ := load_clear.mp failure
    cases reason with
    | none => exact .inl ⟨clear,quiet,measured⟩
    | some why =>
      have ready : Prepared l policy clock (some why) :=
        ⟨config,quiet,start,cancel,measured,outer⟩
      obtain ⟨z,finish,proof⟩ :=
        rejected_at_entry run cat opens ready ((initial_stop start).trans clear)
      exact .inr ⟨z,finish,.structureCheck failure measured proof⟩

end RustM4.Configured
