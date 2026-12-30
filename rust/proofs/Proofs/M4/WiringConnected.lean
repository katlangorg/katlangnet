import Proofs.M4.WiringLoaded
import Proofs.M4.PatternSlotReached

/-! All declaration addresses on the no-table source path.
Neither a clean parse nor a hypothesis on a completed graph
is required for body, parent, arm and property addresses. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

open ParserRoom SourceImage
open Host.Storage (Addressed)

variable {d : raw.Document} {p : prelude.Prelude} {l : Loaded}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

theorem connected {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Sound l.program :=
  acquired read fit run (PatternSlots.parsed read).groups

theorem lists {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Nested l.program :=
  (registered read fit run (PatternSlots.parsed read).groups).2

theorem eager {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    LocalBodies l.program :=
  (eager_graph read fit run (PatternSlots.parsed read).groups).2.1

theorem distribution {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Ownership.Distributed l.program :=
  (eager_graph read fit run (PatternSlots.parsed read).groups).2.2

theorem checked {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l)
    (fields : Contents l.program) : Addressed l.program l.program.bodies.val.length :=
  (available read fit run).checked ((connected read fit run).declarations fields)

end RustM4.Configured.Absent.Wiring
