import Proofs.M4.AbsentScopes
import Proofs.M4.ScopeBudget

/-! No caller module table. The submitted graph provides the
member space and argument widths. One total for pending work
covers all prefixes, including a repeated child cursor. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {m : budget.Meter} {reason : Option preflight.Rejection}

open Ownership (CaptureRoom StackSpace)

def HeadRoom (l : Loaded) (i : graph.Instance) : Prop :=
  ∀ a base math, l.program.bodies.val[i.val]? = some a →
    Ownership.Outer l.program l.prelude base math →
    ∀ s, Ownership.Initial s l.program l.prelude base math → ∀ t e ts,
      Ownership.Prefix l.program l.prelude s (Ownership.firstTask l.prelude i a) t (.Enter e :: ts) →
      ∀ level, t.levels.val[e.body.val]? = some level → level.ingress = none →
        CaptureRoom l.program t e

theorem allocation (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : acquire t d profile ops policy none = .ok l)
    (space : StackSpace l.program) {i} (heads : HeadRoom l i) : RoomAt l i := by
  intro a base math get data
  have stage := available read fit run
  have links := Wiring.route stage (Wiring.connected read fit run) (Wiring.lists read fit run)
  exact Ownership.allocation_bound data links (Wiring.distribution read fit run)
    space stage.readable.terms (heads a base math get data)

theorem required_space (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (run : acquire t d profile ops policy none = .ok l)
    (space : StackSpace l.program) (heads : ∀ i, l.root = some i → HeadRoom l i) :
    AllowsTraversal l :=
  (scope_bound read fit run).mpr fun i root => allocation read fit run space (heads i root)

end RustM4.Configured.Absent
