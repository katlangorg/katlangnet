import Relations.M4.PlainLedger

namespace RustM4.HostRules

open katlang_kernel Structural ParentGraph

/-- Only reachable parts determine which validation steps occur.
Unreached declarations and parents still contribute to the graph
size used to initialize the meter. -/
def DataRoot (g : graph.Graph) (p : Part) : Prop :=
  ∀ d, Admit.Walk.Table g d → p ∈ d.nodes →
    ∀ q, Reached d p q → simple q

end RustM4.HostRules
