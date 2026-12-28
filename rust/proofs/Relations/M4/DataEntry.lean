import Relations.M4.Submission
import Relations.M4.PlainLedger

namespace RustM4.Host.Input

/-- Requests that can construct an expression graph without any
algorithm or parent. Invalid handles are allowed. -/
def DataRequest : Request → Prop
  | .word _ | .expression .. | .rows _ | .patterns _ => True
  | .builtin _ | .level _ | .named .. | .algorithm _ => False

end RustM4.Host.Input

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

/-- Count a storage payment on insertion of a shared part.
A later hit has a work charge and reuses the same storage. -/
def FitsBill (g : graph.Graph) (bs : List Bool) : Prop :=
  nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728 ∧
  bs.length ≤ min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384) ∧
  3 * bs.count true ≤ 16777216

def FitsData (g : graph.Graph) (p : Part) : Prop :=
  ∃ d bs, Admit.Walk.Table g d ∧ p ∈ d.nodes ∧
    Charges d p [] [.enter p] bs ∧ FitsBill g bs

open ParentGraph
open scoped Classical

/-- Count distinct reachable handles and their stored outgoing positions.
An edge into an already visited part still costs an inspection and entry.
Only the first visit to a shared part pays for the key. Neither cost
depends on the number of paths through its descendants. -/
def FitsGraph (g : graph.Graph) (p : Part) : Prop :=
  ∃ d xs, Admit.Walk.Table g d ∧ p ∈ d.nodes ∧ Tour d [] [p] xs ∧
    nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728 ∧
    xs.length + 2 * (xs.flatMap (destinations d)).length + 2 ≤
      min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384) ∧
    3 * xs.countP (fun q => decide (Multiple d p q)) ≤ 16777216

end RustM4.HostRules
